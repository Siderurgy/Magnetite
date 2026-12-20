use alloc::vec;
use alloc::vec::Vec;
use magnetite_ir_v2::{
    mask_val, validate_v2_module, BinOpV2, BlockV2, CastOp, FunctionV2, InstrV2, IntTy, MemWidth,
    ModuleV2, TermV2,
};

use crate::wasm_bin::{
    decode_wasm_v2_module, expand_local_groups, WasmV2BlockType, WasmV2CodeBody, WasmV2ExportDesc,
    WasmV2FuncType, WasmV2Instr, WasmV2MemArg, WasmV2MemLimits, WasmV2Module, WasmV2ValType,
};

const NO_VAL: u32 = u32::MAX;

/// Untrusted per-function local allocation plan checked by Gate 2 (`validate_wasm_v2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WasmV2FuncPlan {
    /// Local index assigned to each SSA value ID (`0..f.value_types.len()`).
    pub val_locals: Vec<u32>,
    /// Local index of the block-dispatcher program counter (`i32`, must be the last local).
    pub pc_local: u32,
}

/// Complete untrusted WebAssembly Core 1.0 codegen plan checked by Gate 2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WasmV2Plan {
    pub funcs: Vec<WasmV2FuncPlan>,
}

/// Map a `MiniIR v2` scalar integer type to its WebAssembly Core 1.0 carrier type.
pub fn wasm_val_type(ty: IntTy) -> WasmV2ValType {
    if ty.is_64() {
        WasmV2ValType::I64
    } else {
        WasmV2ValType::I32
    }
}

/// Exact page count for a non-zero `mem_size: u32` (64 KiB pages, overflow-safe).
pub fn wasm_mem_pages(mem_size: u32) -> u32 {
    if mem_size == 0 {
        0
    } else {
        ((mem_size - 1) / 65536) + 1
    }
}

/// Natural `log2(alignment)` for a `MemWidth`.
pub fn mem_width_align_log2(width: MemWidth) -> u32 {
    match width {
        MemWidth::Byte => 0,
        MemWidth::Half => 1,
        MemWidth::Word => 2,
        MemWidth::DWord => 3,
    }
}

fn memarg_matches(m: WasmV2MemArg, width: MemWidth) -> bool {
    m.align == mem_width_align_log2(width) && m.offset == 0
}

fn expect_instr<'a>(body: &'a [WasmV2Instr], pos: usize) -> Option<(&'a WasmV2Instr, usize)> {
    if pos >= body.len() {
        None
    } else {
        Some((&body[pos], pos + 1))
    }
}

fn expect_local_get(body: &[WasmV2Instr], pos: usize, expected: u32) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::LocalGet(idx), np)) if *idx == expected => Some(np),
        _ => None,
    }
}

fn expect_local_set(body: &[WasmV2Instr], pos: usize, expected: u32) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::LocalSet(idx), np)) if *idx == expected => Some(np),
        _ => None,
    }
}

fn expect_i32_const(body: &[WasmV2Instr], pos: usize, expected: u32) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::I32Const(v), np)) if *v == expected => Some(np),
        _ => None,
    }
}

fn expect_i64_const(body: &[WasmV2Instr], pos: usize, expected: u64) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::I64Const(v), np)) if *v == expected => Some(np),
        _ => None,
    }
}

fn expect_i64_ne(body: &[WasmV2Instr], pos: usize) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::I64Ne, np)) => Some(np),
        _ => None,
    }
}

fn expect_if_empty(body: &[WasmV2Instr], pos: usize) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::If(WasmV2BlockType::Empty), np)) => Some(np),
        _ => None,
    }
}

fn expect_else(body: &[WasmV2Instr], pos: usize) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::Else, np)) => Some(np),
        _ => None,
    }
}

fn expect_end(body: &[WasmV2Instr], pos: usize) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::End, np)) => Some(np),
        _ => None,
    }
}

fn expect_return(body: &[WasmV2Instr], pos: usize) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::Return, np)) => Some(np),
        _ => None,
    }
}

fn expect_unreachable(body: &[WasmV2Instr], pos: usize) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::Unreachable, np)) => Some(np),
        _ => None,
    }
}

fn expect_loop_empty(body: &[WasmV2Instr], pos: usize) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::Loop(WasmV2BlockType::Empty), np)) => Some(np),
        _ => None,
    }
}

fn expect_br_depth(body: &[WasmV2Instr], pos: usize, expected_depth: u32) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::Br(d), np)) if *d == expected_depth => Some(np),
        _ => None,
    }
}

fn expect_br_table_dispatch(body: &[WasmV2Instr], pos: usize, num_blocks: usize) -> Option<usize> {
    if num_blocks == 0 {
        return None;
    }
    match expect_instr(body, pos) {
        Some((
            WasmV2Instr::BrTable {
                labels,
                default_label,
            },
            np,
        )) if labels.len() == num_blocks
            && *default_label == (num_blocks - 1) as u32
            && check_br_table_labels_at(labels, 0) =>
        {
            Some(np)
        }
        _ => None,
    }
}

fn expect_br_if_cond(body: &[WasmV2Instr], pos: usize, is_64: bool, c_loc: u32) -> Option<usize> {
    let p1 = match expect_local_get(body, pos, c_loc) {
        Some(p) => p,
        None => return None,
    };
    if is_64 {
        let p2 = match expect_i64_const(body, p1, 0) {
            Some(p) => p,
            None => return None,
        };
        expect_i64_ne(body, p2)
    } else {
        Some(p1)
    }
}

fn expect_i32_and(body: &[WasmV2Instr], pos: usize) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::I32And, np)) => Some(np),
        _ => None,
    }
}

fn expect_i32_shl(body: &[WasmV2Instr], pos: usize) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::I32Shl, np)) => Some(np),
        _ => None,
    }
}

fn expect_i32_shr_u(body: &[WasmV2Instr], pos: usize) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::I32ShrU, np)) => Some(np),
        _ => None,
    }
}

fn expect_i32_shr_s(body: &[WasmV2Instr], pos: usize) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::I32ShrS, np)) => Some(np),
        _ => None,
    }
}

fn expect_i32_wrap_i64(body: &[WasmV2Instr], pos: usize) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::I32WrapI64, np)) => Some(np),
        _ => None,
    }
}

fn expect_i64_extend_i32_u(body: &[WasmV2Instr], pos: usize) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::I64ExtendI32U, np)) => Some(np),
        _ => None,
    }
}

fn expect_i64_extend_i32_s(body: &[WasmV2Instr], pos: usize) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::I64ExtendI32S, np)) => Some(np),
        _ => None,
    }
}

fn expect_call(body: &[WasmV2Instr], pos: usize, callee: u32) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((WasmV2Instr::Call(c), np)) if *c == callee => Some(np),
        _ => None,
    }
}

fn expect_i32_mask(body: &[WasmV2Instr], pos: usize, mask: u32) -> Option<usize> {
    let p1 = match expect_i32_const(body, pos, mask) {
        Some(p) => p,
        None => return None,
    };
    expect_i32_and(body, p1)
}

fn expect_i32_sext_from_bits(body: &[WasmV2Instr], pos: usize, width_bits: u32) -> Option<usize> {
    if width_bits == 32 {
        Some(pos)
    } else if width_bits == 16 || width_bits == 8 {
        let sh: u32 = if width_bits == 16 { 16 } else { 24 };
        let p1 = match expect_i32_const(body, pos, sh) {
            Some(p) => p,
            None => return None,
        };
        let p2 = match expect_i32_shl(body, p1) {
            Some(p) => p,
            None => return None,
        };
        let p3 = match expect_i32_const(body, p2, sh) {
            Some(p) => p,
            None => return None,
        };
        expect_i32_shr_s(body, p3)
    } else {
        None
    }
}

fn binop_tag(op: BinOpV2) -> u8 {
    match op {
        BinOpV2::Add => 1,
        BinOpV2::Sub => 2,
        BinOpV2::And => 3,
        BinOpV2::Or => 4,
        BinOpV2::Xor => 5,
        BinOpV2::Shl => 6,
        BinOpV2::ShrU => 7,
        BinOpV2::ShrS => 8,
        BinOpV2::Eq => 9,
        BinOpV2::Ne => 10,
        BinOpV2::LtU => 11,
        BinOpV2::LeU => 12,
        BinOpV2::GtU => 13,
        BinOpV2::GeU => 14,
        BinOpV2::LtS => 15,
        BinOpV2::LeS => 16,
        BinOpV2::GtS => 17,
        BinOpV2::GeS => 18,
    }
}

fn i32_binop_instr_tag(instr: &WasmV2Instr) -> u8 {
    match instr {
        WasmV2Instr::I32Add => 1,
        WasmV2Instr::I32Sub => 2,
        WasmV2Instr::I32And => 3,
        WasmV2Instr::I32Or => 4,
        WasmV2Instr::I32Xor => 5,
        WasmV2Instr::I32Shl => 6,
        WasmV2Instr::I32ShrU => 7,
        WasmV2Instr::I32ShrS => 8,
        WasmV2Instr::I32Eq => 9,
        WasmV2Instr::I32Ne => 10,
        WasmV2Instr::I32LtU => 11,
        WasmV2Instr::I32LeU => 12,
        WasmV2Instr::I32GtU => 13,
        WasmV2Instr::I32GeU => 14,
        WasmV2Instr::I32LtS => 15,
        WasmV2Instr::I32LeS => 16,
        WasmV2Instr::I32GtS => 17,
        WasmV2Instr::I32GeS => 18,
        _ => 0,
    }
}

fn i64_binop_instr_tag(instr: &WasmV2Instr) -> u8 {
    match instr {
        WasmV2Instr::I64Add => 1,
        WasmV2Instr::I64Sub => 2,
        WasmV2Instr::I64And => 3,
        WasmV2Instr::I64Or => 4,
        WasmV2Instr::I64Xor => 5,
        WasmV2Instr::I64Shl => 6,
        WasmV2Instr::I64ShrU => 7,
        WasmV2Instr::I64ShrS => 8,
        WasmV2Instr::I64Eq => 9,
        WasmV2Instr::I64Ne => 10,
        WasmV2Instr::I64LtU => 11,
        WasmV2Instr::I64LeU => 12,
        WasmV2Instr::I64GtU => 13,
        WasmV2Instr::I64GeU => 14,
        WasmV2Instr::I64LtS => 15,
        WasmV2Instr::I64LeS => 16,
        WasmV2Instr::I64GtS => 17,
        WasmV2Instr::I64GeS => 18,
        _ => 0,
    }
}

fn matches_i32_binop(instr: &WasmV2Instr, op: BinOpV2) -> bool {
    i32_binop_instr_tag(instr) == binop_tag(op)
}

fn matches_i64_binop(instr: &WasmV2Instr, op: BinOpV2) -> bool {
    i64_binop_instr_tag(instr) == binop_tag(op)
}

fn expect_i32_binop(body: &[WasmV2Instr], pos: usize, op: BinOpV2) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((ins, np)) if matches_i32_binop(ins, op) => Some(np),
        _ => None,
    }
}

fn expect_i64_binop(body: &[WasmV2Instr], pos: usize, op: BinOpV2) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((ins, np)) if matches_i64_binop(ins, op) => Some(np),
        _ => None,
    }
}

fn mem_width_tag(width: MemWidth) -> u8 {
    match width {
        MemWidth::Byte => 1,
        MemWidth::Half => 2,
        MemWidth::Word => 3,
        MemWidth::DWord => 4,
    }
}

fn load_instr_info(instr: &WasmV2Instr) -> Option<(u8, bool, bool, bool, WasmV2MemArg)> {
    match instr {
        WasmV2Instr::I64Load8U(m) => Some((1, false, true, false, *m)),
        WasmV2Instr::I64Load8S(m) => Some((1, true, true, false, *m)),
        WasmV2Instr::I64Load16U(m) => Some((2, false, true, false, *m)),
        WasmV2Instr::I64Load16S(m) => Some((2, true, true, false, *m)),
        WasmV2Instr::I64Load32U(m) => Some((3, false, true, false, *m)),
        WasmV2Instr::I64Load32S(m) => Some((3, true, true, false, *m)),
        WasmV2Instr::I64Load(m) => Some((4, false, true, true, *m)),
        WasmV2Instr::I32Load8U(m) => Some((1, false, false, false, *m)),
        WasmV2Instr::I32Load8S(m) => Some((1, true, false, false, *m)),
        WasmV2Instr::I32Load16U(m) => Some((2, false, false, false, *m)),
        WasmV2Instr::I32Load16S(m) => Some((2, true, false, false, *m)),
        WasmV2Instr::I32Load(m) => Some((3, false, false, true, *m)),
        _ => None,
    }
}

fn store_instr_info(instr: &WasmV2Instr) -> Option<(u8, bool, WasmV2MemArg)> {
    match instr {
        WasmV2Instr::I64Store8(m) => Some((1, true, *m)),
        WasmV2Instr::I64Store16(m) => Some((2, true, *m)),
        WasmV2Instr::I64Store32(m) => Some((3, true, *m)),
        WasmV2Instr::I64Store(m) => Some((4, true, *m)),
        WasmV2Instr::I32Store8(m) => Some((1, false, *m)),
        WasmV2Instr::I32Store16(m) => Some((2, false, *m)),
        WasmV2Instr::I32Store(m) => Some((3, false, *m)),
        _ => None,
    }
}

fn matches_load_instr(
    instr: &WasmV2Instr,
    width: MemWidth,
    signed: bool,
    dst_is_64: bool,
) -> bool {
    match load_instr_info(instr) {
        Some((iw, isig, i64d, any_sign, m)) => {
            iw == mem_width_tag(width)
                && (any_sign || isig == signed)
                && i64d == dst_is_64
                && memarg_matches(m, width)
        }
        None => false,
    }
}

fn matches_store_instr(instr: &WasmV2Instr, width: MemWidth, val_is_64: bool) -> bool {
    match store_instr_info(instr) {
        Some((iw, i64v, m)) => {
            iw == mem_width_tag(width) && i64v == val_is_64 && memarg_matches(m, width)
        }
        None => false,
    }
}

fn expect_load_instr(
    body: &[WasmV2Instr],
    pos: usize,
    width: MemWidth,
    signed: bool,
    dst_is_64: bool,
) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((w_ins, np)) if matches_load_instr(w_ins, width, signed, dst_is_64) => Some(np),
        _ => None,
    }
}

fn expect_store_instr(
    body: &[WasmV2Instr],
    pos: usize,
    width: MemWidth,
    val_is_64: bool,
) -> Option<usize> {
    match expect_instr(body, pos) {
        Some((w_ins, np)) if matches_store_instr(w_ins, width, val_is_64) => Some(np),
        _ => None,
    }
}

fn val_loc(fp: &WasmV2FuncPlan, ssa_id: u32) -> Option<u32> {
    let idx = ssa_id as usize;
    if idx >= fp.val_locals.len() {
        None
    } else {
        Some(fp.val_locals[idx])
    }
}

fn check_holding(local_holding: &[u32], fp: &WasmV2FuncPlan, ssa_id: u32) -> Option<u32> {
    let loc = match val_loc(fp, ssa_id) {
        Some(x) => x,
        None => return None,
    };
    let lu = loc as usize;
    if lu >= local_holding.len() || local_holding[lu] != ssa_id {
        None
    } else {
        Some(loc)
    }
}

fn set_holding(mut local_holding: Vec<u32>, loc: u32, ssa_id: u32) -> Option<Vec<u32>> {
    let lu = loc as usize;
    if lu >= local_holding.len() {
        None
    } else {
        local_holding[lu] = ssa_id;
        Some(local_holding)
    }
}

fn check_narrow_binary_ops(
    body: &[WasmV2Instr],
    pos: usize,
    l_loc: u32,
    r_loc: u32,
    op: BinOpV2,
    op_ty: IntTy,
) -> Option<usize> {
    let width_bits = op_ty.bit_width();
    let mask = op_ty.mask() as u32;
    let shift_mask = op_ty.shift_mask();
    match op {
        BinOpV2::Add | BinOpV2::Sub => {
            let p1 = match expect_local_get(body, pos, l_loc) {
                Some(p) => p,
                None => return None,
            };
            let p2 = match expect_local_get(body, p1, r_loc) {
                Some(p) => p,
                None => return None,
            };
            let p3 = match expect_i32_binop(body, p2, op) {
                Some(p) => p,
                None => return None,
            };
            expect_i32_mask(body, p3, mask)
        }
        BinOpV2::And
        | BinOpV2::Or
        | BinOpV2::Xor
        | BinOpV2::Eq
        | BinOpV2::Ne
        | BinOpV2::LtU
        | BinOpV2::LeU
        | BinOpV2::GtU
        | BinOpV2::GeU => {
            let p1 = match expect_local_get(body, pos, l_loc) {
                Some(p) => p,
                None => return None,
            };
            let p2 = match expect_local_get(body, p1, r_loc) {
                Some(p) => p,
                None => return None,
            };
            expect_i32_binop(body, p2, op)
        }
        BinOpV2::Shl => {
            let p1 = match expect_local_get(body, pos, l_loc) {
                Some(p) => p,
                None => return None,
            };
            let p2 = match expect_local_get(body, p1, r_loc) {
                Some(p) => p,
                None => return None,
            };
            let p3 = match expect_i32_mask(body, p2, shift_mask) {
                Some(p) => p,
                None => return None,
            };
            let p4 = match expect_i32_shl(body, p3) {
                Some(p) => p,
                None => return None,
            };
            expect_i32_mask(body, p4, mask)
        }
        BinOpV2::ShrU => {
            let p1 = match expect_local_get(body, pos, l_loc) {
                Some(p) => p,
                None => return None,
            };
            let p2 = match expect_local_get(body, p1, r_loc) {
                Some(p) => p,
                None => return None,
            };
            let p3 = match expect_i32_mask(body, p2, shift_mask) {
                Some(p) => p,
                None => return None,
            };
            expect_i32_shr_u(body, p3)
        }
        BinOpV2::ShrS => {
            let p1 = match expect_local_get(body, pos, l_loc) {
                Some(p) => p,
                None => return None,
            };
            let p2 = match expect_i32_sext_from_bits(body, p1, width_bits) {
                Some(p) => p,
                None => return None,
            };
            let p3 = match expect_local_get(body, p2, r_loc) {
                Some(p) => p,
                None => return None,
            };
            let p4 = match expect_i32_mask(body, p3, shift_mask) {
                Some(p) => p,
                None => return None,
            };
            let p5 = match expect_i32_shr_s(body, p4) {
                Some(p) => p,
                None => return None,
            };
            expect_i32_mask(body, p5, mask)
        }
        BinOpV2::LtS | BinOpV2::LeS | BinOpV2::GtS | BinOpV2::GeS => {
            let p1 = match expect_local_get(body, pos, l_loc) {
                Some(p) => p,
                None => return None,
            };
            let p2 = match expect_i32_sext_from_bits(body, p1, width_bits) {
                Some(p) => p,
                None => return None,
            };
            let p3 = match expect_local_get(body, p2, r_loc) {
                Some(p) => p,
                None => return None,
            };
            let p4 = match expect_i32_sext_from_bits(body, p3, width_bits) {
                Some(p) => p,
                None => return None,
            };
            expect_i32_binop(body, p4, op)
        }
    }
}

fn check_binary_ops(
    body: &[WasmV2Instr],
    pos: usize,
    l_loc: u32,
    r_loc: u32,
    op: BinOpV2,
    op_ty: IntTy,
) -> Option<usize> {
    if op_ty.is_64() {
        let p1 = match expect_local_get(body, pos, l_loc) {
            Some(p) => p,
            None => return None,
        };
        let p2 = match expect_local_get(body, p1, r_loc) {
            Some(p) => p,
            None => return None,
        };
        expect_i64_binop(body, p2, op)
    } else if op_ty.bit_width() == 32 {
        let p1 = match expect_local_get(body, pos, l_loc) {
            Some(p) => p,
            None => return None,
        };
        let p2 = match expect_local_get(body, p1, r_loc) {
            Some(p) => p,
            None => return None,
        };
        expect_i32_binop(body, p2, op)
    } else {
        check_narrow_binary_ops(body, pos, l_loc, r_loc, op, op_ty)
    }
}

fn check_cast_ops(
    body: &[WasmV2Instr],
    pos: usize,
    s_loc: u32,
    op: CastOp,
    src_ty: IntTy,
    dst_ty: IntTy,
) -> Option<usize> {
    let p1 = match expect_local_get(body, pos, s_loc) {
        Some(p) => p,
        None => return None,
    };
    let sw = src_ty.bit_width();
    let dw = dst_ty.bit_width();
    match op {
        CastOp::Bitcast => {
            if sw != dw {
                None
            } else {
                Some(p1)
            }
        }
        CastOp::Trunc => {
            if sw <= dw {
                return None;
            }
            let p2 = if sw == 64 {
                match expect_i32_wrap_i64(body, p1) {
                    Some(p) => p,
                    None => return None,
                }
            } else {
                p1
            };
            if dw < 32 {
                expect_i32_mask(body, p2, dst_ty.mask() as u32)
            } else {
                Some(p2)
            }
        }
        CastOp::ZExt => {
            if sw >= dw {
                None
            } else if dw == 64 {
                expect_i64_extend_i32_u(body, p1)
            } else {
                Some(p1)
            }
        }
        CastOp::SExt => {
            if sw >= dw {
                return None;
            }
            let p2 = if sw < 32 {
                match expect_i32_sext_from_bits(body, p1, sw) {
                    Some(p) => p,
                    None => return None,
                }
            } else {
                p1
            };
            if dw == 64 {
                expect_i64_extend_i32_s(body, p2)
            } else if dw < 32 {
                expect_i32_mask(body, p2, dst_ty.mask() as u32)
            } else {
                Some(p2)
            }
        }
    }
}

fn check_call_args_get(
    body: &[WasmV2Instr],
    pos: usize,
    fp: &WasmV2FuncPlan,
    local_holding: &[u32],
    args: &[u32],
    ai: usize,
) -> Option<usize> {
    if ai >= args.len() {
        Some(pos)
    } else {
        let a_loc = match check_holding(local_holding, fp, args[ai]) {
            Some(x) => x,
            None => return None,
        };
        let next_pos = match expect_local_get(body, pos, a_loc) {
            Some(p) => p,
            None => return None,
        };
        check_call_args_get(body, next_pos, fp, local_holding, args, ai + 1)
    }
}

fn check_one_ir_instr(
    opt: &ModuleV2,
    f: &FunctionV2,
    fp: &WasmV2FuncPlan,
    local_holding: Vec<u32>,
    body: &[WasmV2Instr],
    pos: usize,
    ins: &InstrV2,
) -> Option<(usize, Vec<u32>)> {
    match ins {
        InstrV2::Const { dst, ty, val } => {
            let d_loc = match val_loc(fp, *dst) {
                Some(x) => x,
                None => return None,
            };
            let masked = mask_val(*ty, *val);
            let p1 = if ty.is_64() {
                match expect_i64_const(body, pos, masked) {
                    Some(p) => p,
                    None => return None,
                }
            } else {
                match expect_i32_const(body, pos, masked as u32) {
                    Some(p) => p,
                    None => return None,
                }
            };
            let p2 = match expect_local_set(body, p1, d_loc) {
                Some(p) => p,
                None => return None,
            };
            match set_holding(local_holding, d_loc, *dst) {
                Some(h) => Some((p2, h)),
                None => None,
            }
        }
        InstrV2::Copy { dst, src } => {
            let s_loc = match check_holding(&local_holding, fp, *src) {
                Some(x) => x,
                None => return None,
            };
            let d_loc = match val_loc(fp, *dst) {
                Some(x) => x,
                None => return None,
            };
            let p1 = match expect_local_get(body, pos, s_loc) {
                Some(p) => p,
                None => return None,
            };
            let p2 = match expect_local_set(body, p1, d_loc) {
                Some(p) => p,
                None => return None,
            };
            match set_holding(local_holding, d_loc, *dst) {
                Some(h) => Some((p2, h)),
                None => None,
            }
        }
        InstrV2::Binary {
            dst,
            op,
            op_ty,
            lhs,
            rhs,
        } => {
            let l_loc = match check_holding(&local_holding, fp, *lhs) {
                Some(x) => x,
                None => return None,
            };
            let r_loc = match check_holding(&local_holding, fp, *rhs) {
                Some(x) => x,
                None => return None,
            };
            let d_loc = match val_loc(fp, *dst) {
                Some(x) => x,
                None => return None,
            };
            let p1 = match check_binary_ops(body, pos, l_loc, r_loc, *op, *op_ty) {
                Some(p) => p,
                None => return None,
            };
            let p2 = match expect_local_set(body, p1, d_loc) {
                Some(p) => p,
                None => return None,
            };
            match set_holding(local_holding, d_loc, *dst) {
                Some(h) => Some((p2, h)),
                None => None,
            }
        }
        InstrV2::Cast {
            dst,
            op,
            src_ty,
            dst_ty,
            src,
        } => {
            let s_loc = match check_holding(&local_holding, fp, *src) {
                Some(x) => x,
                None => return None,
            };
            let d_loc = match val_loc(fp, *dst) {
                Some(x) => x,
                None => return None,
            };
            let p1 = match check_cast_ops(body, pos, s_loc, *op, *src_ty, *dst_ty) {
                Some(p) => p,
                None => return None,
            };
            let p2 = match expect_local_set(body, p1, d_loc) {
                Some(p) => p,
                None => return None,
            };
            match set_holding(local_holding, d_loc, *dst) {
                Some(h) => Some((p2, h)),
                None => None,
            }
        }
        InstrV2::Load {
            dst,
            width,
            signed,
            dst_ty,
            addr,
        } => {
            if opt.mem_size == 0 {
                return None;
            }
            let a_loc = match check_holding(&local_holding, fp, *addr) {
                Some(x) => x,
                None => return None,
            };
            let d_loc = match val_loc(fp, *dst) {
                Some(x) => x,
                None => return None,
            };
            let p1 = match expect_local_get(body, pos, a_loc) {
                Some(p) => p,
                None => return None,
            };
            let p2 = match expect_load_instr(body, p1, *width, *signed, dst_ty.is_64()) {
                Some(p) => p,
                None => return None,
            };
            let p3 = if *signed && !dst_ty.is_64() && dst_ty.bit_width() < 32 {
                match expect_i32_mask(body, p2, dst_ty.mask() as u32) {
                    Some(p) => p,
                    None => return None,
                }
            } else {
                p2
            };
            let p4 = match expect_local_set(body, p3, d_loc) {
                Some(p) => p,
                None => return None,
            };
            match set_holding(local_holding, d_loc, *dst) {
                Some(h) => Some((p4, h)),
                None => None,
            }
        }
        InstrV2::Store { width, addr, val } => {
            if opt.mem_size == 0 {
                return None;
            }
            let a_loc = match check_holding(&local_holding, fp, *addr) {
                Some(x) => x,
                None => return None,
            };
            let v_loc = match check_holding(&local_holding, fp, *val) {
                Some(x) => x,
                None => return None,
            };
            let v_idx = *val as usize;
            if v_idx >= f.value_types.len() {
                return None;
            }
            let p1 = match expect_local_get(body, pos, a_loc) {
                Some(p) => p,
                None => return None,
            };
            let p2 = match expect_local_get(body, p1, v_loc) {
                Some(p) => p,
                None => return None,
            };
            match expect_store_instr(body, p2, *width, f.value_types[v_idx].is_64()) {
                Some(p3) => Some((p3, local_holding)),
                None => None,
            }
        }
        InstrV2::Call { dst, callee, args } => {
            let d_loc = match val_loc(fp, *dst) {
                Some(x) => x,
                None => return None,
            };
            let p1 = match check_call_args_get(body, pos, fp, &local_holding, args, 0) {
                Some(p) => p,
                None => return None,
            };
            let p2 = match expect_call(body, p1, *callee) {
                Some(p) => p,
                None => return None,
            };
            let p3 = match expect_local_set(body, p2, d_loc) {
                Some(p) => p,
                None => return None,
            };
            match set_holding(local_holding, d_loc, *dst) {
                Some(h) => Some((p3, h)),
                None => None,
            }
        }
    }
}

fn check_block_instrs_at(
    opt: &ModuleV2,
    f: &FunctionV2,
    fp: &WasmV2FuncPlan,
    instrs: &[InstrV2],
    ii: usize,
    local_holding: Vec<u32>,
    body: &[WasmV2Instr],
    pos: usize,
) -> Option<(usize, Vec<u32>)> {
    if ii >= instrs.len() {
        Some((pos, local_holding))
    } else {
        match check_one_ir_instr(opt, f, fp, local_holding, body, pos, &instrs[ii]) {
            Some((next_pos, next_hold)) => {
                check_block_instrs_at(opt, f, fp, instrs, ii + 1, next_hold, body, next_pos)
            }
            None => None,
        }
    }
}

fn loc_not_in_rest(fp: &WasmV2FuncPlan, params: &[u32], li: u32, j: usize) -> bool {
    if j >= params.len() {
        true
    } else {
        match val_loc(fp, params[j]) {
            Some(lj) if li != lj => loc_not_in_rest(fp, params, li, j + 1),
            _ => false,
        }
    }
}

fn block_params_distinct_locals_at(fp: &WasmV2FuncPlan, params: &[u32], i: usize) -> bool {
    if i >= params.len() {
        true
    } else {
        match val_loc(fp, params[i]) {
            Some(li) => {
                loc_not_in_rest(fp, params, li, i + 1)
                    && block_params_distinct_locals_at(fp, params, i + 1)
            }
            None => false,
        }
    }
}

fn check_edge_sets_rev(
    body: &[WasmV2Instr],
    pos: usize,
    fp: &WasmV2FuncPlan,
    params: &[u32],
    rem: usize,
) -> Option<usize> {
    if rem == 0 {
        Some(pos)
    } else {
        let idx = rem - 1;
        let p_loc = match val_loc(fp, params[idx]) {
            Some(x) => x,
            None => return None,
        };
        let next_pos = match expect_local_set(body, pos, p_loc) {
            Some(p) => p,
            None => return None,
        };
        check_edge_sets_rev(body, next_pos, fp, params, idx)
    }
}

fn check_edge_transfer(
    f: &FunctionV2,
    fp: &WasmV2FuncPlan,
    local_holding: &[u32],
    body: &[WasmV2Instr],
    pos: usize,
    target: u32,
    args: &[u32],
    expected_br_depth: u32,
) -> Option<usize> {
    let tidx = target as usize;
    if tidx >= f.blocks.len() {
        return None;
    }
    let t_params = &f.blocks[tidx].params;
    if args.len() != t_params.len() {
        return None;
    }
    if !block_params_distinct_locals_at(fp, t_params, 0) {
        return None;
    }
    let p1 = match check_call_args_get(body, pos, fp, local_holding, args, 0) {
        Some(p) => p,
        None => return None,
    };
    let p2 = match check_edge_sets_rev(body, p1, fp, t_params, t_params.len()) {
        Some(p) => p,
        None => return None,
    };
    let p3 = match expect_i32_const(body, p2, target) {
        Some(p) => p,
        None => return None,
    };
    let p4 = match expect_local_set(body, p3, fp.pc_local) {
        Some(p) => p,
        None => return None,
    };
    expect_br_depth(body, p4, expected_br_depth)
}

fn init_block_holding_at(
    fp: &WasmV2FuncPlan,
    params: &[u32],
    pi: usize,
    mut holding: Vec<u32>,
) -> Option<Vec<u32>> {
    if pi >= params.len() {
        Some(holding)
    } else {
        let p = params[pi];
        let loc = match val_loc(fp, p) {
            Some(x) => x,
            None => return None,
        };
        let lu = loc as usize;
        if lu >= holding.len() || holding[lu] != NO_VAL {
            None
        } else {
            holding[lu] = p;
            init_block_holding_at(fp, params, pi + 1, holding)
        }
    }
}

fn check_block(
    opt: &ModuleV2,
    f: &FunctionV2,
    fp: &WasmV2FuncPlan,
    body: &[WasmV2Instr],
    pos: usize,
    blk_idx: usize,
    blk: &BlockV2,
    num_blocks: usize,
) -> Option<usize> {
    if blk_idx >= num_blocks {
        return None;
    }
    let holding0 = match init_block_holding_at(
        fp,
        &blk.params,
        0,
        vec![NO_VAL; fp.pc_local as usize],
    ) {
        Some(h) => h,
        None => return None,
    };
    let (p1, holding1) =
        match check_block_instrs_at(opt, f, fp, &blk.instrs, 0, holding0, body, pos) {
            Some(x) => x,
            None => return None,
        };
    match &blk.term {
        TermV2::Jump { target, args } => {
            let depth = (num_blocks - 1 - blk_idx) as u32;
            check_edge_transfer(f, fp, &holding1, body, p1, *target, args, depth)
        }
        TermV2::BrIf {
            cond,
            then_target,
            then_args,
            else_target,
            else_args,
        } => {
            let c_idx = *cond as usize;
            if c_idx >= f.value_types.len() {
                return None;
            }
            let c_loc = match check_holding(&holding1, fp, *cond) {
                Some(x) => x,
                None => return None,
            };
            let depth = (num_blocks - blk_idx) as u32;
            let p2 = match expect_br_if_cond(body, p1, f.value_types[c_idx].is_64(), c_loc) {
                Some(p) => p,
                None => return None,
            };
            let p3 = match expect_if_empty(body, p2) {
                Some(p) => p,
                None => return None,
            };
            let p4 =
                match check_edge_transfer(f, fp, &holding1, body, p3, *then_target, then_args, depth)
                {
                    Some(p) => p,
                    None => return None,
                };
            let p5 = match expect_else(body, p4) {
                Some(p) => p,
                None => return None,
            };
            let p6 =
                match check_edge_transfer(f, fp, &holding1, body, p5, *else_target, else_args, depth)
                {
                    Some(p) => p,
                    None => return None,
                };
            expect_end(body, p6)
        }
        TermV2::Return { val } => {
            let v_loc = match check_holding(&holding1, fp, *val) {
                Some(x) => x,
                None => return None,
            };
            let p2 = match expect_local_get(body, p1, v_loc) {
                Some(p) => p,
                None => return None,
            };
            expect_return(body, p2)
        }
        TermV2::Trap => expect_unreachable(body, p1),
    }
}

fn check_blocks_at(
    opt: &ModuleV2,
    f: &FunctionV2,
    fp: &WasmV2FuncPlan,
    body: &[WasmV2Instr],
    pos: usize,
    bk: usize,
    num_blocks: usize,
) -> Option<usize> {
    if bk >= num_blocks {
        Some(pos)
    } else {
        let p1 = match expect_end(body, pos) {
            Some(p) => p,
            None => return None,
        };
        let p2 = match check_block(opt, f, fp, body, p1, bk, &f.blocks[bk], num_blocks) {
            Some(p) => p,
            None => return None,
        };
        check_blocks_at(opt, f, fp, body, p2, bk + 1, num_blocks)
    }
}

fn func_local_type(
    f: &FunctionV2,
    extra_locals: &[WasmV2ValType],
    loc: u32,
) -> Option<WasmV2ValType> {
    let lu = loc as usize;
    let pc = f.param_count as usize;
    if lu < pc {
        if f.blocks.is_empty() || lu >= f.blocks[0].params.len() {
            return None;
        }
        let pid = f.blocks[0].params[lu] as usize;
        if pid >= f.value_types.len() {
            None
        } else {
            Some(wasm_val_type(f.value_types[pid]))
        }
    } else {
        let ei = lu - pc;
        if ei >= extra_locals.len() {
            None
        } else {
            Some(extra_locals[ei])
        }
    }
}

fn local_has_type(
    f: &FunctionV2,
    extra_locals: &[WasmV2ValType],
    loc: u32,
    expected: WasmV2ValType,
) -> bool {
    match func_local_type(f, extra_locals, loc) {
        Some(vt) => vt == expected,
        None => false,
    }
}

fn check_func_type_params_at(
    f: &FunctionV2,
    ft: &WasmV2FuncType,
    i: usize,
    pc: usize,
) -> bool {
    if i >= pc {
        true
    } else {
        let pid = f.blocks[0].params[i] as usize;
        if pid >= f.value_types.len() || ft.params[i] != wasm_val_type(f.value_types[pid]) {
            false
        } else {
            check_func_type_params_at(f, ft, i + 1, pc)
        }
    }
}

fn check_func_type(f: &FunctionV2, ft: &WasmV2FuncType) -> bool {
    let pc = f.param_count as usize;
    if f.blocks.is_empty() || f.blocks[0].params.len() != pc || ft.params.len() != pc {
        false
    } else {
        check_func_type_params_at(f, ft, 0, pc)
            && ft.results.len() == 1
            && ft.results[0] == wasm_val_type(f.ret_ty)
    }
}

fn check_val_locals_at(
    f: &FunctionV2,
    fp: &WasmV2FuncPlan,
    extra_locals: &[WasmV2ValType],
    v: usize,
) -> bool {
    if v >= f.value_types.len() {
        true
    } else {
        let loc = fp.val_locals[v];
        if loc >= fp.pc_local {
            false
        } else if !local_has_type(f, extra_locals, loc, wasm_val_type(f.value_types[v])) {
            false
        } else {
            check_val_locals_at(f, fp, extra_locals, v + 1)
        }
    }
}

fn check_entry_param_locs_at(f: &FunctionV2, fp: &WasmV2FuncPlan, pi: usize, pc: usize) -> bool {
    if pi >= pc {
        true
    } else {
        let pid = f.blocks[0].params[pi] as usize;
        if pid >= fp.val_locals.len() || fp.val_locals[pid] != (pi as u32) {
            false
        } else {
            check_entry_param_locs_at(f, fp, pi + 1, pc)
        }
    }
}

fn check_entry_param_masks_at(
    f: &FunctionV2,
    body: &[WasmV2Instr],
    pos: usize,
    k: usize,
    pc: usize,
) -> Option<usize> {
    if k >= pc {
        Some(pos)
    } else {
        let pid = f.blocks[0].params[k] as usize;
        if pid >= f.value_types.len() {
            return None;
        }
        let p_ty = f.value_types[pid];
        let next_pos = if !p_ty.is_64() && p_ty.bit_width() < 32 {
            let loc = k as u32;
            let p1 = match expect_local_get(body, pos, loc) {
                Some(p) => p,
                None => return None,
            };
            let p2 = match expect_i32_mask(body, p1, p_ty.mask() as u32) {
                Some(p) => p,
                None => return None,
            };
            match expect_local_set(body, p2, loc) {
                Some(p) => p,
                None => return None,
            }
        } else {
            pos
        };
        check_entry_param_masks_at(f, body, next_pos, k + 1, pc)
    }
}

fn check_open_blocks_at(body: &[WasmV2Instr], pos: usize, rem: usize) -> Option<usize> {
    if rem == 0 {
        Some(pos)
    } else {
        match expect_instr(body, pos) {
            Some((WasmV2Instr::Block(WasmV2BlockType::Empty), p1)) => {
                check_open_blocks_at(body, p1, rem - 1)
            }
            _ => None,
        }
    }
}

fn check_br_table_labels_at(labels: &[u32], li: usize) -> bool {
    if li >= labels.len() {
        true
    } else if labels[li] != (li as u32) {
        false
    } else {
        check_br_table_labels_at(labels, li + 1)
    }
}

fn check_function_bool(
    opt: &ModuleV2,
    f: &FunctionV2,
    fp: &WasmV2FuncPlan,
    cb: &WasmV2CodeBody,
) -> bool {
    let num_blocks = f.blocks.len();
    if num_blocks == 0
        || num_blocks >= (NO_VAL as usize)
        || f.value_types.len() >= (NO_VAL as usize)
    {
        return false;
    }
    let extra_locals = match expand_local_groups(&cb.local_groups) {
        Some(v) => v,
        None => return false,
    };
    let pc = f.param_count as usize;
    if extra_locals.is_empty() {
        return false;
    }
    let total_locals = match pc.checked_add(extra_locals.len()) {
        Some(t) => t,
        None => return false,
    };
    if total_locals > (u32::MAX as usize) || fp.pc_local != (total_locals - 1) as u32 {
        return false;
    }
    if !local_has_type(f, &extra_locals, fp.pc_local, WasmV2ValType::I32) {
        return false;
    }
    if fp.val_locals.len() != f.value_types.len() {
        return false;
    }
    if !check_val_locals_at(f, fp, &extra_locals, 0) {
        return false;
    }
    if !check_entry_param_locs_at(f, fp, 0, pc) {
        return false;
    }

    let body = &cb.body;
    // 1. Canonical entry parameter masks for narrow integer types (`u8/i8/u16/i16`).
    let p1 = match check_entry_param_masks_at(f, body, 0, 0, pc) {
        Some(p) => p,
        None => return false,
    };
    // 2. Structured CFG dispatcher header.
    let p2 = match expect_loop_empty(body, p1) {
        Some(p) => p,
        None => return false,
    };
    let p3 = match check_open_blocks_at(body, p2, num_blocks) {
        Some(p) => p,
        None => return false,
    };
    let p4 = match expect_local_get(body, p3, fp.pc_local) {
        Some(p) => p,
        None => return false,
    };
    let p5 = match expect_br_table_dispatch(body, p4, num_blocks) {
        Some(p) => p,
        None => return false,
    };
    // 3. Individual block bodies.
    let p6 = match check_blocks_at(opt, f, fp, body, p5, 0, num_blocks) {
        Some(p) => p,
        None => return false,
    };
    // 4. Dispatcher footer: unreachable; end (loop); unreachable; end (func).
    let p7 = match expect_unreachable(body, p6) {
        Some(p) => p,
        None => return false,
    };
    let p8 = match expect_end(body, p7) {
        Some(p) => p,
        None => return false,
    };
    let p9 = match expect_unreachable(body, p8) {
        Some(p) => p,
        None => return false,
    };
    let p10 = match expect_end(body, p9) {
        Some(p) => p,
        None => return false,
    };
    p10 == body.len()
}

fn check_func_sigs_at(opt: &ModuleV2, wm: &WasmV2Module, i: usize, n: usize) -> bool {
    if i >= n {
        true
    } else if wm.funcs[i] != (i as u32) || !check_func_type(&opt.functions[i], &wm.types[i]) {
        false
    } else {
        check_func_sigs_at(opt, wm, i + 1, n)
    }
}

fn is_main_name(name: &[u8]) -> bool {
    name.len() == 4
        && name[0] == b'm'
        && name[1] == b'a'
        && name[2] == b'i'
        && name[3] == b'n'
}

fn is_memory_name(name: &[u8]) -> bool {
    name.len() == 6
        && name[0] == b'm'
        && name[1] == b'e'
        && name[2] == b'm'
        && name[3] == b'o'
        && name[4] == b'r'
        && name[5] == b'y'
}

fn mem_limits_eq(a: WasmV2MemLimits, min: u32, max: u32) -> bool {
    a.min == min
        && match a.max {
            Some(m) => m == max,
            None => false,
        }
}

fn check_module_structure(opt: &ModuleV2, wm: &WasmV2Module) -> bool {
    let n = opt.functions.len();
    if n == 0 || (opt.entry_func as usize) >= n {
        return false;
    }
    if wm.types.len() != n || wm.funcs.len() != n || wm.codes.len() != n {
        return false;
    }
    if !check_func_sigs_at(opt, wm, 0, n) {
        return false;
    }
    if opt.mem_size == 0 {
        if !wm.memories.is_empty() || wm.exports.len() != 1 {
            return false;
        }
        is_main_name(&wm.exports[0].name)
            && wm.exports[0].desc == WasmV2ExportDesc::Func(opt.entry_func)
    } else {
        let pages = wasm_mem_pages(opt.mem_size);
        if wm.memories.len() != 1 || !mem_limits_eq(wm.memories[0], pages, pages) {
            return false;
        }
        if wm.exports.len() != 2 {
            return false;
        }
        is_main_name(&wm.exports[0].name)
            && wm.exports[0].desc == WasmV2ExportDesc::Func(opt.entry_func)
            && is_memory_name(&wm.exports[1].name)
            && wm.exports[1].desc == WasmV2ExportDesc::Mem(0)
    }
}

fn check_functions_at(
    opt: &ModuleV2,
    plan: &WasmV2Plan,
    wm: &WasmV2Module,
    fi: usize,
    n: usize,
) -> bool {
    if fi >= n {
        true
    } else if check_function_bool(opt, &opt.functions[fi], &plan.funcs[fi], &wm.codes[fi]) {
        check_functions_at(opt, plan, wm, fi + 1, n)
    } else {
        false
    }
}

/// Gate 2 (WebAssembly Core 1.0 MVP): strictly decode `wasm_bytes` and validate that they
/// implement `opt` faithfully under `plan` using the canonical structured CFG dispatcher.
///
/// Fail-closed: returns `false` on any decoding error, forbidden section, opcode/mask/depth
/// mismatch, aliasing live locals, or trailing bytes.
pub fn validate_wasm_v2(opt: &ModuleV2, plan: &WasmV2Plan, wasm_bytes: &[u8]) -> bool {
    if !validate_v2_module(opt) {
        return false;
    }
    let wm = match decode_wasm_v2_module(wasm_bytes) {
        Some(m) => m,
        None => return false,
    };
    if !check_module_structure(opt, &wm) {
        return false;
    }
    let n = opt.functions.len();
    if plan.funcs.len() != n {
        return false;
    }
    check_functions_at(opt, plan, &wm, 0, n)
}
