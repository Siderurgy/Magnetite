//! Canonical, deterministic, versioned binary interchange format for `MiniIR v2`.
//!
//! Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, zero panics, and backend-independent
//! (Invariant 1), extracted with Charon + Aeneas into `Magnetite.Extracted.MagnetiteV2Core`
//! and proved round-trip in Lean 4 (`Magnetite.Proofs.V2CodecRoundTrip` /
//! `Magnetite.Proofs.V2CodecRefinement`).
//!
//! ## Wire Layout (all multi-byte integers are unsigned little-endian)
//! 1. 19-byte ASCII magic: `"MAGNETITE-MINIIR-V2"`
//! 2. `version: u32` — must equal `MINI_IR_V2_VERSION` (`2`)
//! 3. `feature_flags: u32` — bitmask; unknown bits outside `MINI_IR_V2_KNOWN_FEATURE_FLAGS`
//!    fail closed at decode time (`None`). Bit 0 (`MINI_IR_V2_FEATURE_TRAP`) declares the
//!    `Trap` terminator as a supported construct; `validate_v2_module` rejects a module that
//!    uses `Trap` without it, so every entry point (`eval_v2_module`, the verified compile
//!    pipeline, both gates) fails closed on trap-bearing input the module did not opt into.
//!    The remaining bits stay reserved for future IR extensions.
//! 4. `mem_size: u32`, `entry_func: u32`
//! 5. `functions: len(u32) ++ [FunctionV2]`
//!    - `name: len(u32) ++ [u8]`
//!    - `value_types: len(u32) ++ [IntTy(u8)]`
//!    - `param_count: u32`, `ret_ty: IntTy(u8)`
//!    - `blocks: len(u32) ++ [BlockV2]`
//!      - `params: len(u32) ++ [u32]`
//!      - `instrs: len(u32) ++ [InstrV2]` (`0x01`..=`0x07`)
//!      - `term: TermV2` (`0x10`..=`0x13`)
//! 6. No trailing bytes (`cursor == bytes.len()`).

use alloc::vec::Vec;

use crate::{
    BinOpV2, BlockV2, CastOp, FunctionV2, InstrV2, IntTy, MemWidth, ModuleV2, TermV2,
    MINI_IR_V2_VERSION,
};

/// Feature-flag bit enabling the [`TermV2::Trap`] terminator (explicit abort-on-failure).
pub const MINI_IR_V2_FEATURE_TRAP: u32 = 1;

/// Bitmask of `ModuleV2::feature_flags` bits currently accepted by MiniIR v2.
///
/// Future IR extensions (such as stack allocas or `Mul`/`Div`/`Rem` instructions) allocate
/// further bit positions here so older backends fail closed on unknown flags.
pub const MINI_IR_V2_KNOWN_FEATURE_FLAGS: u32 = MINI_IR_V2_FEATURE_TRAP;

/// Length in bytes of the canonical MiniIR v2 wire header magic (`"MAGNETITE-MINIIR-V2"`).
pub const MINI_IR_V2_MAGIC_LEN: usize = 19;

fn encode_int_ty(ty: IntTy) -> u8 {
    match ty {
        IntTy::U8 => 0,
        IntTy::I8 => 1,
        IntTy::U16 => 2,
        IntTy::I16 => 3,
        IntTy::U32 => 4,
        IntTy::I32 => 5,
        IntTy::U64 => 6,
        IntTy::I64 => 7,
    }
}

fn decode_int_ty(tag: u8) -> Option<IntTy> {
    match tag {
        0 => Some(IntTy::U8),
        1 => Some(IntTy::I8),
        2 => Some(IntTy::U16),
        3 => Some(IntTy::I16),
        4 => Some(IntTy::U32),
        5 => Some(IntTy::I32),
        6 => Some(IntTy::U64),
        7 => Some(IntTy::I64),
        _ => None,
    }
}

fn encode_binop_v2(op: BinOpV2) -> u8 {
    match op {
        BinOpV2::Add => 0,
        BinOpV2::Sub => 1,
        BinOpV2::And => 2,
        BinOpV2::Or => 3,
        BinOpV2::Xor => 4,
        BinOpV2::Shl => 5,
        BinOpV2::ShrU => 6,
        BinOpV2::ShrS => 7,
        BinOpV2::Eq => 8,
        BinOpV2::Ne => 9,
        BinOpV2::LtU => 10,
        BinOpV2::LeU => 11,
        BinOpV2::GtU => 12,
        BinOpV2::GeU => 13,
        BinOpV2::LtS => 14,
        BinOpV2::LeS => 15,
        BinOpV2::GtS => 16,
        BinOpV2::GeS => 17,
    }
}

fn decode_binop_v2(tag: u8) -> Option<BinOpV2> {
    match tag {
        0 => Some(BinOpV2::Add),
        1 => Some(BinOpV2::Sub),
        2 => Some(BinOpV2::And),
        3 => Some(BinOpV2::Or),
        4 => Some(BinOpV2::Xor),
        5 => Some(BinOpV2::Shl),
        6 => Some(BinOpV2::ShrU),
        7 => Some(BinOpV2::ShrS),
        8 => Some(BinOpV2::Eq),
        9 => Some(BinOpV2::Ne),
        10 => Some(BinOpV2::LtU),
        11 => Some(BinOpV2::LeU),
        12 => Some(BinOpV2::GtU),
        13 => Some(BinOpV2::GeU),
        14 => Some(BinOpV2::LtS),
        15 => Some(BinOpV2::LeS),
        16 => Some(BinOpV2::GtS),
        17 => Some(BinOpV2::GeS),
        _ => None,
    }
}

fn encode_cast_op(op: CastOp) -> u8 {
    match op {
        CastOp::ZExt => 0,
        CastOp::SExt => 1,
        CastOp::Trunc => 2,
        CastOp::Bitcast => 3,
    }
}

fn decode_cast_op(tag: u8) -> Option<CastOp> {
    match tag {
        0 => Some(CastOp::ZExt),
        1 => Some(CastOp::SExt),
        2 => Some(CastOp::Trunc),
        3 => Some(CastOp::Bitcast),
        _ => None,
    }
}

fn encode_mem_width(w: MemWidth) -> u8 {
    match w {
        MemWidth::Byte => 0,
        MemWidth::Half => 1,
        MemWidth::Word => 2,
        MemWidth::DWord => 3,
    }
}

fn decode_mem_width(tag: u8) -> Option<MemWidth> {
    match tag {
        0 => Some(MemWidth::Byte),
        1 => Some(MemWidth::Half),
        2 => Some(MemWidth::Word),
        3 => Some(MemWidth::DWord),
        _ => None,
    }
}

fn write_magic(out: &mut Vec<u8>) {
    // "MAGNETITE-MINIIR-V2"
    out.push(0x4D);
    out.push(0x41);
    out.push(0x47);
    out.push(0x4E);
    out.push(0x45);
    out.push(0x54);
    out.push(0x49);
    out.push(0x54);
    out.push(0x45);
    out.push(0x2D);
    out.push(0x4D);
    out.push(0x49);
    out.push(0x4E);
    out.push(0x49);
    out.push(0x49);
    out.push(0x52);
    out.push(0x2D);
    out.push(0x56);
    out.push(0x32);
}

fn magic_byte(i: usize) -> u8 {
    match i {
        0 => 0x4D,  // 'M'
        1 => 0x41,  // 'A'
        2 => 0x47,  // 'G'
        3 => 0x4E,  // 'N'
        4 => 0x45,  // 'E'
        5 => 0x54,  // 'T'
        6 => 0x49,  // 'I'
        7 => 0x54,  // 'T'
        8 => 0x45,  // 'E'
        9 => 0x2D,  // '-'
        10 => 0x4D, // 'M'
        11 => 0x49, // 'I'
        12 => 0x4E, // 'N'
        13 => 0x49, // 'I'
        14 => 0x49, // 'I'
        15 => 0x52, // 'R'
        16 => 0x2D, // '-'
        17 => 0x56, // 'V'
        _ => 0x32,  // '2'
    }
}

fn check_magic_at(bytes: &[u8], i: usize) -> bool {
    if i >= MINI_IR_V2_MAGIC_LEN {
        true
    } else if bytes[i] != magic_byte(i) {
        false
    } else {
        check_magic_at(bytes, i + 1)
    }
}

fn check_magic(bytes: &[u8]) -> bool {
    bytes.len() >= MINI_IR_V2_MAGIC_LEN && check_magic_at(bytes, 0)
}

fn write_u32_le(out: &mut Vec<u8>, v: u32) {
    out.push((v & 0xFF) as u8);
    out.push(((v >> 8) & 0xFF) as u8);
    out.push(((v >> 16) & 0xFF) as u8);
    out.push(((v >> 24) & 0xFF) as u8);
}

fn write_u64_le(out: &mut Vec<u8>, v: u64) {
    let lo = (v & 0xFFFF_FFFF) as u32;
    let hi = (v >> 32) as u32;
    write_u32_le(out, lo);
    write_u32_le(out, hi);
}

fn write_bytes_at(out: &mut Vec<u8>, src: &[u8], mut i: usize) {
    while i < src.len() {
        out.push(src[i]);
        i += 1;
    }
}

fn write_u32_slice_at(out: &mut Vec<u8>, src: &[u32], mut i: usize) {
    while i < src.len() {
        write_u32_le(out, src[i]);
        i += 1;
    }
}

fn write_int_ty_slice_at(out: &mut Vec<u8>, src: &[IntTy], mut i: usize) {
    while i < src.len() {
        out.push(encode_int_ty(src[i]));
        i += 1;
    }
}

fn write_instr_v2(out: &mut Vec<u8>, ins: &InstrV2) {
    match ins {
        InstrV2::Const { dst, ty, val } => {
            out.push(0x01);
            write_u32_le(out, *dst);
            out.push(encode_int_ty(*ty));
            write_u64_le(out, *val);
        }
        InstrV2::Copy { dst, src } => {
            out.push(0x02);
            write_u32_le(out, *dst);
            write_u32_le(out, *src);
        }
        InstrV2::Binary {
            dst,
            op,
            op_ty,
            lhs,
            rhs,
        } => {
            out.push(0x03);
            write_u32_le(out, *dst);
            out.push(encode_binop_v2(*op));
            out.push(encode_int_ty(*op_ty));
            write_u32_le(out, *lhs);
            write_u32_le(out, *rhs);
        }
        InstrV2::Cast {
            dst,
            op,
            src_ty,
            dst_ty,
            src,
        } => {
            out.push(0x04);
            write_u32_le(out, *dst);
            out.push(encode_cast_op(*op));
            out.push(encode_int_ty(*src_ty));
            out.push(encode_int_ty(*dst_ty));
            write_u32_le(out, *src);
        }
        InstrV2::Load {
            dst,
            width,
            signed,
            dst_ty,
            addr,
        } => {
            out.push(0x05);
            write_u32_le(out, *dst);
            out.push(encode_mem_width(*width));
            out.push(if *signed { 1 } else { 0 });
            out.push(encode_int_ty(*dst_ty));
            write_u32_le(out, *addr);
        }
        InstrV2::Store { width, addr, val } => {
            out.push(0x06);
            out.push(encode_mem_width(*width));
            write_u32_le(out, *addr);
            write_u32_le(out, *val);
        }
        InstrV2::Call { dst, callee, args } => {
            out.push(0x07);
            write_u32_le(out, *dst);
            write_u32_le(out, *callee);
            write_u32_le(out, args.len() as u32);
            write_u32_slice_at(out, args, 0);
        }
    }
}

fn write_instrs_at(out: &mut Vec<u8>, instrs: &[InstrV2], mut i: usize) {
    while i < instrs.len() {
        write_instr_v2(out, &instrs[i]);
        i += 1;
    }
}

fn write_term_v2(out: &mut Vec<u8>, term: &TermV2) {
    match term {
        TermV2::Jump { target, args } => {
            out.push(0x10);
            write_u32_le(out, *target);
            write_u32_le(out, args.len() as u32);
            write_u32_slice_at(out, args, 0);
        }
        TermV2::BrIf {
            cond,
            then_target,
            then_args,
            else_target,
            else_args,
        } => {
            out.push(0x11);
            write_u32_le(out, *cond);
            write_u32_le(out, *then_target);
            write_u32_le(out, then_args.len() as u32);
            write_u32_slice_at(out, then_args, 0);
            write_u32_le(out, *else_target);
            write_u32_le(out, else_args.len() as u32);
            write_u32_slice_at(out, else_args, 0);
        }
        TermV2::Return { val } => {
            out.push(0x12);
            write_u32_le(out, *val);
        }
        // The tag alone denotes the abort: a trap carries no payload.
        TermV2::Trap => out.push(0x13),
    }
}

fn write_block_v2(out: &mut Vec<u8>, b: &BlockV2) {
    write_u32_le(out, b.params.len() as u32);
    write_u32_slice_at(out, &b.params, 0);
    write_u32_le(out, b.instrs.len() as u32);
    write_instrs_at(out, &b.instrs, 0);
    write_term_v2(out, &b.term);
}

fn write_blocks_at(out: &mut Vec<u8>, blocks: &[BlockV2], mut i: usize) {
    while i < blocks.len() {
        write_block_v2(out, &blocks[i]);
        i += 1;
    }
}

fn write_function_v2(out: &mut Vec<u8>, f: &FunctionV2) {
    write_u32_le(out, f.name.len() as u32);
    write_bytes_at(out, &f.name, 0);
    write_u32_le(out, f.value_types.len() as u32);
    write_int_ty_slice_at(out, &f.value_types, 0);
    write_u32_le(out, f.param_count);
    out.push(encode_int_ty(f.ret_ty));
    write_u32_le(out, f.blocks.len() as u32);
    write_blocks_at(out, &f.blocks, 0);
}

fn write_functions_at(out: &mut Vec<u8>, funcs: &[FunctionV2], mut i: usize) {
    while i < funcs.len() {
        write_function_v2(out, &funcs[i]);
        i += 1;
    }
}

/// Encode a `ModuleV2` into the canonical, deterministic MiniIR v2 binary interchange format.
pub fn encode_module_v2(module: &ModuleV2) -> Vec<u8> {
    let mut out = Vec::new();
    write_magic(&mut out);
    write_u32_le(&mut out, module.version);
    write_u32_le(&mut out, module.feature_flags);
    write_u32_le(&mut out, module.mem_size);
    write_u32_le(&mut out, module.entry_func);
    write_u32_le(&mut out, module.functions.len() as u32);
    write_functions_at(&mut out, &module.functions, 0);
    out
}

fn read_u8(bytes: &[u8], pos: usize) -> Option<(u8, usize)> {
    if pos >= bytes.len() {
        None
    } else {
        Some((bytes[pos], pos + 1))
    }
}

fn read_bool(bytes: &[u8], pos: usize) -> Option<(bool, usize)> {
    match read_u8(bytes, pos) {
        Some((0, p)) => Some((false, p)),
        Some((1, p)) => Some((true, p)),
        _ => None,
    }
}

fn read_int_ty(bytes: &[u8], pos: usize) -> Option<(IntTy, usize)> {
    match read_u8(bytes, pos) {
        Some((tag, p)) => match decode_int_ty(tag) {
            Some(ty) => Some((ty, p)),
            None => None,
        },
        None => None,
    }
}

fn read_binop_v2(bytes: &[u8], pos: usize) -> Option<(BinOpV2, usize)> {
    match read_u8(bytes, pos) {
        Some((tag, p)) => match decode_binop_v2(tag) {
            Some(op) => Some((op, p)),
            None => None,
        },
        None => None,
    }
}

fn read_cast_op(bytes: &[u8], pos: usize) -> Option<(CastOp, usize)> {
    match read_u8(bytes, pos) {
        Some((tag, p)) => match decode_cast_op(tag) {
            Some(op) => Some((op, p)),
            None => None,
        },
        None => None,
    }
}

fn read_mem_width(bytes: &[u8], pos: usize) -> Option<(MemWidth, usize)> {
    match read_u8(bytes, pos) {
        Some((tag, p)) => match decode_mem_width(tag) {
            Some(w) => Some((w, p)),
            None => None,
        },
        None => None,
    }
}

fn read_u32_le(bytes: &[u8], pos: usize) -> Option<(u32, usize)> {
    if pos > bytes.len() || bytes.len() - pos < 4 {
        None
    } else {
        let b0 = bytes[pos] as u32;
        let b1 = bytes[pos + 1] as u32;
        let b2 = bytes[pos + 2] as u32;
        let b3 = bytes[pos + 3] as u32;
        let v = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
        Some((v, pos + 4))
    }
}

fn read_u64_le(bytes: &[u8], pos: usize) -> Option<(u64, usize)> {
    match read_u32_le(bytes, pos) {
        None => None,
        Some((lo, p1)) => match read_u32_le(bytes, p1) {
            None => None,
            Some((hi, p2)) => {
                let v = (lo as u64) | ((hi as u64) << 32);
                Some((v, p2))
            }
        },
    }
}

fn read_bytes_n(
    bytes: &[u8],
    mut pos: usize,
    mut rem: u32,
    mut out: Vec<u8>,
) -> Option<(Vec<u8>, usize)> {
    while rem > 0 {
        match read_u8(bytes, pos) {
            None => return None,
            Some((b, p1)) => {
                out.push(b);
                pos = p1;
                rem -= 1;
            }
        }
    }
    Some((out, pos))
}

fn read_u32_vec_n(
    bytes: &[u8],
    mut pos: usize,
    mut rem: u32,
    mut out: Vec<u32>,
) -> Option<(Vec<u32>, usize)> {
    while rem > 0 {
        match read_u32_le(bytes, pos) {
            None => return None,
            Some((v, p1)) => {
                out.push(v);
                pos = p1;
                rem -= 1;
            }
        }
    }
    Some((out, pos))
}

fn read_u32_vec(bytes: &[u8], pos: usize) -> Option<(Vec<u32>, usize)> {
    match read_u32_le(bytes, pos) {
        None => None,
        Some((n, p1)) => read_u32_vec_n(bytes, p1, n, Vec::new()),
    }
}

fn read_int_ty_vec_n(
    bytes: &[u8],
    mut pos: usize,
    mut rem: u32,
    mut out: Vec<IntTy>,
) -> Option<(Vec<IntTy>, usize)> {
    while rem > 0 {
        match read_int_ty(bytes, pos) {
            None => return None,
            Some((ty, p1)) => {
                out.push(ty);
                pos = p1;
                rem -= 1;
            }
        }
    }
    Some((out, pos))
}

fn read_instr_v2(bytes: &[u8], pos: usize) -> Option<(InstrV2, usize)> {
    let (tag, p0) = match read_u8(bytes, pos) {
        Some(v) => v,
        None => return None,
    };
    match tag {
        0x01 => {
            let (dst, p1) = match read_u32_le(bytes, p0) {
                Some(v) => v,
                None => return None,
            };
            let (ty, p2) = match read_int_ty(bytes, p1) {
                Some(v) => v,
                None => return None,
            };
            let (val, p3) = match read_u64_le(bytes, p2) {
                Some(v) => v,
                None => return None,
            };
            Some((InstrV2::Const { dst, ty, val }, p3))
        }
        0x02 => {
            let (dst, p1) = match read_u32_le(bytes, p0) {
                Some(v) => v,
                None => return None,
            };
            let (src, p2) = match read_u32_le(bytes, p1) {
                Some(v) => v,
                None => return None,
            };
            Some((InstrV2::Copy { dst, src }, p2))
        }
        0x03 => {
            let (dst, p1) = match read_u32_le(bytes, p0) {
                Some(v) => v,
                None => return None,
            };
            let (op, p2) = match read_binop_v2(bytes, p1) {
                Some(v) => v,
                None => return None,
            };
            let (op_ty, p3) = match read_int_ty(bytes, p2) {
                Some(v) => v,
                None => return None,
            };
            let (lhs, p4) = match read_u32_le(bytes, p3) {
                Some(v) => v,
                None => return None,
            };
            let (rhs, p5) = match read_u32_le(bytes, p4) {
                Some(v) => v,
                None => return None,
            };
            Some((
                InstrV2::Binary {
                    dst,
                    op,
                    op_ty,
                    lhs,
                    rhs,
                },
                p5,
            ))
        }
        0x04 => {
            let (dst, p1) = match read_u32_le(bytes, p0) {
                Some(v) => v,
                None => return None,
            };
            let (op, p2) = match read_cast_op(bytes, p1) {
                Some(v) => v,
                None => return None,
            };
            let (src_ty, p3) = match read_int_ty(bytes, p2) {
                Some(v) => v,
                None => return None,
            };
            let (dst_ty, p4) = match read_int_ty(bytes, p3) {
                Some(v) => v,
                None => return None,
            };
            let (src, p5) = match read_u32_le(bytes, p4) {
                Some(v) => v,
                None => return None,
            };
            Some((
                InstrV2::Cast {
                    dst,
                    op,
                    src_ty,
                    dst_ty,
                    src,
                },
                p5,
            ))
        }
        0x05 => {
            let (dst, p1) = match read_u32_le(bytes, p0) {
                Some(v) => v,
                None => return None,
            };
            let (width, p2) = match read_mem_width(bytes, p1) {
                Some(v) => v,
                None => return None,
            };
            let (signed, p3) = match read_bool(bytes, p2) {
                Some(v) => v,
                None => return None,
            };
            let (dst_ty, p4) = match read_int_ty(bytes, p3) {
                Some(v) => v,
                None => return None,
            };
            let (addr, p5) = match read_u32_le(bytes, p4) {
                Some(v) => v,
                None => return None,
            };
            Some((
                InstrV2::Load {
                    dst,
                    width,
                    signed,
                    dst_ty,
                    addr,
                },
                p5,
            ))
        }
        0x06 => {
            let (width, p1) = match read_mem_width(bytes, p0) {
                Some(v) => v,
                None => return None,
            };
            let (addr, p2) = match read_u32_le(bytes, p1) {
                Some(v) => v,
                None => return None,
            };
            let (val, p3) = match read_u32_le(bytes, p2) {
                Some(v) => v,
                None => return None,
            };
            Some((InstrV2::Store { width, addr, val }, p3))
        }
        0x07 => {
            let (dst, p1) = match read_u32_le(bytes, p0) {
                Some(v) => v,
                None => return None,
            };
            let (callee, p2) = match read_u32_le(bytes, p1) {
                Some(v) => v,
                None => return None,
            };
            let (args, p3) = match read_u32_vec(bytes, p2) {
                Some(v) => v,
                None => return None,
            };
            Some((InstrV2::Call { dst, callee, args }, p3))
        }
        _ => None,
    }
}

fn read_instrs_n(
    bytes: &[u8],
    mut pos: usize,
    mut rem: u32,
    mut out: Vec<InstrV2>,
) -> Option<(Vec<InstrV2>, usize)> {
    while rem > 0 {
        match read_instr_v2(bytes, pos) {
            None => return None,
            Some((ins, p1)) => {
                out.push(ins);
                pos = p1;
                rem -= 1;
            }
        }
    }
    Some((out, pos))
}

fn read_term_v2(bytes: &[u8], pos: usize) -> Option<(TermV2, usize)> {
    let (tag, p0) = match read_u8(bytes, pos) {
        Some(v) => v,
        None => return None,
    };
    match tag {
        0x10 => {
            let (target, p1) = match read_u32_le(bytes, p0) {
                Some(v) => v,
                None => return None,
            };
            let (args, p2) = match read_u32_vec(bytes, p1) {
                Some(v) => v,
                None => return None,
            };
            Some((TermV2::Jump { target, args }, p2))
        }
        0x11 => {
            let (cond, p1) = match read_u32_le(bytes, p0) {
                Some(v) => v,
                None => return None,
            };
            let (then_target, p2) = match read_u32_le(bytes, p1) {
                Some(v) => v,
                None => return None,
            };
            let (then_args, p3) = match read_u32_vec(bytes, p2) {
                Some(v) => v,
                None => return None,
            };
            let (else_target, p4) = match read_u32_le(bytes, p3) {
                Some(v) => v,
                None => return None,
            };
            let (else_args, p5) = match read_u32_vec(bytes, p4) {
                Some(v) => v,
                None => return None,
            };
            Some((
                TermV2::BrIf {
                    cond,
                    then_target,
                    then_args,
                    else_target,
                    else_args,
                },
                p5,
            ))
        }
        0x12 => {
            let (val, p1) = match read_u32_le(bytes, p0) {
                Some(v) => v,
                None => return None,
            };
            Some((TermV2::Return { val }, p1))
        }
        // Structurally valid; `validate_v2_module` enforces the trap feature flag.
        0x13 => Some((TermV2::Trap, p0)),
        _ => None,
    }
}

fn read_block_v2(bytes: &[u8], pos: usize) -> Option<(BlockV2, usize)> {
    let (params, p1) = match read_u32_vec(bytes, pos) {
        Some(v) => v,
        None => return None,
    };
    let (instr_count, p2) = match read_u32_le(bytes, p1) {
        Some(v) => v,
        None => return None,
    };
    let (instrs, p3) = match read_instrs_n(bytes, p2, instr_count, Vec::new()) {
        Some(v) => v,
        None => return None,
    };
    let (term, p4) = match read_term_v2(bytes, p3) {
        Some(v) => v,
        None => return None,
    };
    Some((
        BlockV2 {
            params,
            instrs,
            term,
        },
        p4,
    ))
}

fn read_blocks_n(
    bytes: &[u8],
    mut pos: usize,
    mut rem: u32,
    mut out: Vec<BlockV2>,
) -> Option<(Vec<BlockV2>, usize)> {
    while rem > 0 {
        match read_block_v2(bytes, pos) {
            None => return None,
            Some((b, p1)) => {
                out.push(b);
                pos = p1;
                rem -= 1;
            }
        }
    }
    Some((out, pos))
}

fn read_function_v2(bytes: &[u8], pos: usize) -> Option<(FunctionV2, usize)> {
    let (name_len, p1) = match read_u32_le(bytes, pos) {
        Some(v) => v,
        None => return None,
    };
    let (name, p2) = match read_bytes_n(bytes, p1, name_len, Vec::new()) {
        Some(v) => v,
        None => return None,
    };
    let (vt_len, p3) = match read_u32_le(bytes, p2) {
        Some(v) => v,
        None => return None,
    };
    let (value_types, p4) = match read_int_ty_vec_n(bytes, p3, vt_len, Vec::new()) {
        Some(v) => v,
        None => return None,
    };
    let (param_count, p5) = match read_u32_le(bytes, p4) {
        Some(v) => v,
        None => return None,
    };
    let (ret_ty, p6) = match read_int_ty(bytes, p5) {
        Some(v) => v,
        None => return None,
    };
    let (block_count, p7) = match read_u32_le(bytes, p6) {
        Some(v) => v,
        None => return None,
    };
    let (blocks, p8) = match read_blocks_n(bytes, p7, block_count, Vec::new()) {
        Some(v) => v,
        None => return None,
    };
    Some((
        FunctionV2 {
            name,
            value_types,
            param_count,
            ret_ty,
            blocks,
        },
        p8,
    ))
}

fn read_functions_n(
    bytes: &[u8],
    mut pos: usize,
    mut rem: u32,
    mut out: Vec<FunctionV2>,
) -> Option<(Vec<FunctionV2>, usize)> {
    while rem > 0 {
        match read_function_v2(bytes, pos) {
            None => return None,
            Some((f, p1)) => {
                out.push(f);
                pos = p1;
                rem -= 1;
            }
        }
    }
    Some((out, pos))
}

/// Fail-closed decoder for the canonical MiniIR v2 binary interchange format.
///
/// Rejects (`None`):
/// - Bad magic header or truncated input;
/// - Any `version != MINI_IR_V2_VERSION`;
/// - Any unknown `feature_flags` bit outside `MINI_IR_V2_KNOWN_FEATURE_FLAGS`;
/// - Any invalid enum tag (`IntTy`, `BinOpV2`, `CastOp`, `MemWidth`, `bool`, `InstrV2`, `TermV2`);
/// - Any trailing bytes after the last function.
pub fn decode_module_v2(bytes: &[u8]) -> Option<ModuleV2> {
    if !check_magic(bytes) {
        return None;
    }
    let (version, p1) = match read_u32_le(bytes, MINI_IR_V2_MAGIC_LEN) {
        Some(v) => v,
        None => return None,
    };
    if version != MINI_IR_V2_VERSION {
        return None;
    }
    let (feature_flags, p2) = match read_u32_le(bytes, p1) {
        Some(v) => v,
        None => return None,
    };
    if (feature_flags & !MINI_IR_V2_KNOWN_FEATURE_FLAGS) != 0 {
        return None;
    }
    let (mem_size, p3) = match read_u32_le(bytes, p2) {
        Some(v) => v,
        None => return None,
    };
    let (entry_func, p4) = match read_u32_le(bytes, p3) {
        Some(v) => v,
        None => return None,
    };
    let (fn_count, p5) = match read_u32_le(bytes, p4) {
        Some(v) => v,
        None => return None,
    };
    let (functions, p6) = match read_functions_n(bytes, p5, fn_count, Vec::new()) {
        Some(v) => v,
        None => return None,
    };
    if p6 != bytes.len() {
        return None;
    }
    Some(ModuleV2 {
        version,
        feature_flags,
        mem_size,
        entry_func,
        functions,
    })
}
