use alloc::vec;
use alloc::vec::Vec;
use magnetite_ir_v2::{
    mask_val, validate_v2_module, BinOpV2, BlockV2, CastOp, FunctionV2, InstrV2, IntTy, MemWidth,
    ModuleV2, TermV2,
};

use crate::aarch64_isa::{
    as_b_imm26, as_cbz_or_cbnz, decode_a64_bytes, encode_a64_instr, is_callee_saved_reg_a64,
    is_caller_saved_reg_a64, sext19, sext26, A64Instr, COND_EQ, COND_GE, COND_GT, COND_HI, COND_HS,
    COND_LE, COND_LO, COND_LS, COND_LT, COND_NE, REG_FP, REG_LR, REG_SP, REG_X0, REG_X1, REG_X18,
    REG_X28, REG_ZR,
};

/// Storage location for a single `MiniIR v2` SSA value on AArch64.
/// Every scalar width (`u8`..`u64`, `i8`..`i64`) occupies one 64-bit GP register or one 8-byte spill slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AArch64ValLoc {
    Reg64(u8),
    Spill64(u32),
}

/// Untrusted per-block layout and parameter-location certificate checked by Gate 2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AArch64BlockPlan {
    /// Start instruction index (byte offset = `4 * start_idx`).
    pub start_idx: u32,
    /// Exclusive end instruction index.
    pub end_idx: u32,
    /// For `BrIf` blocks: index of the `cbz`/`cbnz` instruction.
    pub br_idx: u32,
    /// For `BrIf` blocks: start index of the second edge stub (target of `cbz`/`cbnz`).
    pub else_stub_idx: u32,
    /// Assigned storage location for each parameter of this block.
    pub param_locs: Vec<AArch64ValLoc>,
}

/// Untrusted per-function ABI & frame plan checked by Gate 2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AArch64FuncPlan {
    pub entry_idx: u32,
    pub frame_bytes: u32,
    pub spill_slots: u32,
    /// Callee-saved registers from `x19..=x28` saved/restored by prologue/epilogue (`x29`/`x30` always saved/restored).
    /// When `mem_size > 0`, must contain `REG_X28`.
    pub saved_regs: Vec<u8>,
    pub blocks: Vec<AArch64BlockPlan>,
}

/// Complete untrusted AArch64 codegen plan checked by Gate 2 against final `.text` bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AArch64Plan {
    pub funcs: Vec<AArch64FuncPlan>,
}

/// AArch64 ALU / sign-extension / comparison operators in the symbolic algebra.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum A64AluOp {
    Add64,
    Sub64,
    And64,
    Or64,
    Xor64,
    Shl64,
    ShrU64,
    ShrS64,
    Add32,
    Sub32,
    And32,
    Or32,
    Xor32,
    Shl32,
    ShrU32,
    ShrS32,
    AddExtUxtw,
    Sxtb32,
    Sxth32,
    Sxtb64,
    Sxth64,
    Sxtw64,
    Eq32,
    Ne32,
    LtU32,
    LeU32,
    GtU32,
    GeU32,
    LtS32,
    LeS32,
    GtS32,
    GeS32,
    Eq64,
    Ne64,
    LtU64,
    LeU64,
    GtU64,
    GeU64,
    LtS64,
    LeS64,
    GtS64,
    GeS64,
}

/// Canonical 64-bit symbolic expression over block params, effect results, and `MemBase`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sym64 {
    Const(u64),
    Param(u32),
    Eff(u32),
    MemBase,
    Op { op: A64AluOp, lhs: u32, rhs: u32 },
}

/// Machine-level observable side effect inside a basic block on AArch64.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum A64MachEffect {
    Load64 {
        width: MemWidth,
        signed: bool,
        dst_64: bool,
        addr: u32,
    },
    Store64 {
        width: MemWidth,
        addr: u32,
        val: u32,
    },
    Call {
        callee: u32,
        args: Vec<u32>,
    },
}

/// Flat interning arena for 64-bit symbolic expressions.
pub struct Sym64Arena {
    pub nodes: Vec<Sym64>,
}

const NO_SYM: u32 = 0xFFFF_FFFF;

fn bool_eq(a: bool, b: bool) -> bool {
    if a {
        b
    } else {
        !b
    }
}

fn opt_u32_eq(opt: Option<u32>, expected: u32) -> bool {
    match opt {
        Some(v) => v == expected,
        None => false,
    }
}

fn slice_u32_eq(a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut ok = true;
    let mut i: usize = 0;
    while ok && i < a.len() {
        if a[i] != b[i] {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn mach_effect_eq(a: &A64MachEffect, b: &A64MachEffect) -> bool {
    match (a, b) {
        (
            A64MachEffect::Load64 {
                width: w1,
                signed: s1,
                dst_64: d1,
                addr: a1,
            },
            A64MachEffect::Load64 {
                width: w2,
                signed: s2,
                dst_64: d2,
                addr: a2,
            },
        ) => *w1 == *w2 && bool_eq(*s1, *s2) && bool_eq(*d1, *d2) && *a1 == *a2,
        (
            A64MachEffect::Store64 {
                width: w1,
                addr: a1,
                val: v1,
            },
            A64MachEffect::Store64 {
                width: w2,
                addr: a2,
                val: v2,
            },
        ) => *w1 == *w2 && *a1 == *a2 && *v1 == *v2,
        (
            A64MachEffect::Call {
                callee: c1,
                args: a1,
            },
            A64MachEffect::Call {
                callee: c2,
                args: a2,
            },
        ) => *c1 == *c2 && slice_u32_eq(a1, a2),
        _ => false,
    }
}

fn mach_effects_eq(a: &[A64MachEffect], b: &[A64MachEffect]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut ok = true;
    let mut i: usize = 0;
    while ok && i < a.len() {
        if !mach_effect_eq(&a[i], &b[i]) {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn sra32(a: u32, sh_raw: u32) -> u32 {
    let sh = sh_raw & 31;
    if sh == 0 {
        a
    } else if (a & 0x8000_0000) != 0 {
        (a >> sh) | (!0u32 << (32 - sh))
    } else {
        a >> sh
    }
}

fn sra64(a: u64, sh_raw: u64) -> u64 {
    let sh = (sh_raw as u32) & 63;
    if sh == 0 {
        a
    } else if (a & 0x8000_0000_0000_0000) != 0 {
        (a >> sh) | (!0u64 << (64 - sh))
    } else {
        a >> sh
    }
}

fn sext8_to_32(a: u32) -> u32 {
    let m = a & 0xFF;
    if (m & 0x80) != 0 {
        m | 0xFFFF_FF00
    } else {
        m
    }
}

fn sext16_to_32(a: u32) -> u32 {
    let m = a & 0xFFFF;
    if (m & 0x8000) != 0 {
        m | 0xFFFF_0000
    } else {
        m
    }
}

fn sext8_to_64(a: u64) -> u64 {
    let m = a & 0xFF;
    if (m & 0x80) != 0 {
        m | 0xFFFF_FFFF_FFFF_FF00
    } else {
        m
    }
}

fn sext16_to_64(a: u64) -> u64 {
    let m = a & 0xFFFF;
    if (m & 0x8000) != 0 {
        m | 0xFFFF_FFFF_FFFF_0000
    } else {
        m
    }
}

fn sext32_to_64(a: u32) -> u64 {
    let m = a as u64;
    if (a & 0x8000_0000) != 0 {
        m | 0xFFFF_FFFF_0000_0000
    } else {
        m
    }
}

fn cmp_bool(b: bool) -> u64 {
    if b {
        1
    } else {
        0
    }
}

/// Evaluate an AArch64 symbolic ALU operator with exact hardware bit-width semantics.
pub fn eval_a64_alu(op: A64AluOp, a: u64, b: u64) -> u64 {
    let a32 = a as u32;
    let b32 = b as u32;
    let sh32 = b32 & 31;
    let sh64 = (b as u32) & 63;
    match op {
        A64AluOp::Add64 => a.wrapping_add(b),
        A64AluOp::Sub64 => a.wrapping_sub(b),
        A64AluOp::And64 => a & b,
        A64AluOp::Or64 => a | b,
        A64AluOp::Xor64 => a ^ b,
        A64AluOp::Shl64 => a << sh64,
        A64AluOp::ShrU64 => a >> sh64,
        A64AluOp::ShrS64 => sra64(a, b),
        A64AluOp::Add32 => a32.wrapping_add(b32) as u64,
        A64AluOp::Sub32 => a32.wrapping_sub(b32) as u64,
        A64AluOp::And32 => (a32 & b32) as u64,
        A64AluOp::Or32 => (a32 | b32) as u64,
        A64AluOp::Xor32 => (a32 ^ b32) as u64,
        A64AluOp::Shl32 => (a32 << sh32) as u64,
        A64AluOp::ShrU32 => (a32 >> sh32) as u64,
        A64AluOp::ShrS32 => sra32(a32, b32) as u64,
        A64AluOp::AddExtUxtw => a.wrapping_add(b32 as u64),
        A64AluOp::Sxtb32 => sext8_to_32(a32) as u64,
        A64AluOp::Sxth32 => sext16_to_32(a32) as u64,
        A64AluOp::Sxtb64 => sext8_to_64(a),
        A64AluOp::Sxth64 => sext16_to_64(a),
        A64AluOp::Sxtw64 => sext32_to_64(a32),
        A64AluOp::Eq32 => cmp_bool(a32 == b32),
        A64AluOp::Ne32 => cmp_bool(a32 != b32),
        A64AluOp::LtU32 => cmp_bool(a32 < b32),
        A64AluOp::LeU32 => cmp_bool(a32 <= b32),
        A64AluOp::GtU32 => cmp_bool(a32 > b32),
        A64AluOp::GeU32 => cmp_bool(a32 >= b32),
        A64AluOp::LtS32 => cmp_bool((a32 ^ 0x8000_0000) < (b32 ^ 0x8000_0000)),
        A64AluOp::LeS32 => cmp_bool((a32 ^ 0x8000_0000) <= (b32 ^ 0x8000_0000)),
        A64AluOp::GtS32 => cmp_bool((a32 ^ 0x8000_0000) > (b32 ^ 0x8000_0000)),
        A64AluOp::GeS32 => cmp_bool((a32 ^ 0x8000_0000) >= (b32 ^ 0x8000_0000)),
        A64AluOp::Eq64 => cmp_bool(a == b),
        A64AluOp::Ne64 => cmp_bool(a != b),
        A64AluOp::LtU64 => cmp_bool(a < b),
        A64AluOp::LeU64 => cmp_bool(a <= b),
        A64AluOp::GtU64 => cmp_bool(a > b),
        A64AluOp::GeU64 => cmp_bool(a >= b),
        A64AluOp::LtS64 => cmp_bool((a ^ 0x8000_0000_0000_0000) < (b ^ 0x8000_0000_0000_0000)),
        A64AluOp::LeS64 => cmp_bool((a ^ 0x8000_0000_0000_0000) <= (b ^ 0x8000_0000_0000_0000)),
        A64AluOp::GtS64 => cmp_bool((a ^ 0x8000_0000_0000_0000) > (b ^ 0x8000_0000_0000_0000)),
        A64AluOp::GeS64 => cmp_bool((a ^ 0x8000_0000_0000_0000) >= (b ^ 0x8000_0000_0000_0000)),
    }
}

fn find_sym64(nodes: &[Sym64], target: Sym64) -> Option<u32> {
    let mut found: Option<u32> = None;
    let mut i: usize = 0;
    while found.is_none() && i < nodes.len() {
        if nodes[i] == target {
            found = Some(i as u32);
        }
        i += 1;
    }
    found
}

pub fn intern64(arena: &mut Sym64Arena, node: Sym64) -> u32 {
    match find_sym64(&arena.nodes, node) {
        Some(idx) => idx,
        None => {
            let idx = arena.nodes.len() as u32;
            arena.nodes.push(node);
            idx
        }
    }
}

fn get_sym64(nodes: &[Sym64], id: u32) -> Option<Sym64> {
    let i = id as usize;
    if i < nodes.len() {
        Some(nodes[i])
    } else {
        None
    }
}

fn is_const_sym64(n: Option<Sym64>) -> Option<u64> {
    match n {
        Some(Sym64::Const(v)) => Some(v),
        _ => None,
    }
}

fn c64(arena: &mut Sym64Arena, v: u64) -> u32 {
    intern64(arena, Sym64::Const(v))
}

/// Canonical 64-bit symbolic constructor.
///
/// Only performs identities that hold unconditionally for ALL `u64` inputs (in particular,
/// never strips `Or32(0, x)` because `x` may have non-zero upper 32 bits during `Trunc`).
pub fn mk_op64(arena: &mut Sym64Arena, op: A64AluOp, lhs: u32, rhs: u32) -> u32 {
    let ln = get_sym64(&arena.nodes, lhs);
    let rn = get_sym64(&arena.nodes, rhs);
    if let (Some(a), Some(b)) = (is_const_sym64(ln), is_const_sym64(rn)) {
        return c64(arena, eval_a64_alu(op, a, b));
    }
    match op {
        A64AluOp::Or64 => {
            if let Some(0) = is_const_sym64(ln) {
                return rhs;
            }
            if let Some(0) = is_const_sym64(rn) {
                return lhs;
            }
            if lhs == rhs {
                return lhs;
            }
        }
        A64AluOp::And64 => {
            if let Some(u64::MAX) = is_const_sym64(ln) {
                return rhs;
            }
            if let Some(u64::MAX) = is_const_sym64(rn) {
                return lhs;
            }
            if let Some(0) = is_const_sym64(ln) {
                return c64(arena, 0);
            }
            if let Some(0) = is_const_sym64(rn) {
                return c64(arena, 0);
            }
            if lhs == rhs {
                return lhs;
            }
        }
        A64AluOp::Xor64 => {
            if let Some(0) = is_const_sym64(ln) {
                return rhs;
            }
            if let Some(0) = is_const_sym64(rn) {
                return lhs;
            }
            if lhs == rhs {
                return c64(arena, 0);
            }
        }
        A64AluOp::Add64 => {
            if let Some(0) = is_const_sym64(ln) {
                return rhs;
            }
            if let Some(0) = is_const_sym64(rn) {
                return lhs;
            }
        }
        A64AluOp::Sub64 => {
            if let Some(0) = is_const_sym64(rn) {
                return lhs;
            }
            if lhs == rhs {
                return c64(arena, 0);
            }
        }
        _ => {}
    }
    intern64(arena, Sym64::Op { op, lhs, rhs })
}

fn mask_sym64(arena: &mut Sym64Arena, ty: IntTy, x: u32) -> u32 {
    match ty {
        IntTy::U8 | IntTy::I8 => {
            let m = c64(arena, 0xFF);
            mk_op64(arena, A64AluOp::And32, x, m)
        }
        IntTy::U16 | IntTy::I16 => {
            let m = c64(arena, 0xFFFF);
            mk_op64(arena, A64AluOp::And32, x, m)
        }
        _ => x,
    }
}

fn sext_sym64(arena: &mut Sym64Arena, ty: IntTy, x: u32) -> u32 {
    let zero = c64(arena, 0);
    match ty {
        IntTy::U8 | IntTy::I8 => mk_op64(arena, A64AluOp::Sxtb32, x, zero),
        IntTy::U16 | IntTy::I16 => mk_op64(arena, A64AluOp::Sxth32, x, zero),
        _ => x,
    }
}

fn shift_mask_sym64(arena: &mut Sym64Arena, ty: IntTy, b: u32) -> u32 {
    match ty {
        IntTy::U8 | IntTy::I8 => {
            let m = c64(arena, 7);
            mk_op64(arena, A64AluOp::And32, b, m)
        }
        IntTy::U16 | IntTy::I16 => {
            let m = c64(arena, 15);
            mk_op64(arena, A64AluOp::And32, b, m)
        }
        _ => b,
    }
}

/// Lower any `MiniIR v2` binary op (at any of the 8 integer types) into a single `Sym64` ID.
pub fn lower_binop_sym_a64(
    arena: &mut Sym64Arena,
    op: BinOpV2,
    op_ty: IntTy,
    a: u32,
    b: u32,
) -> u32 {
    if op_ty.is_64() {
        return match op {
            BinOpV2::Add => mk_op64(arena, A64AluOp::Add64, a, b),
            BinOpV2::Sub => mk_op64(arena, A64AluOp::Sub64, a, b),
            BinOpV2::And => mk_op64(arena, A64AluOp::And64, a, b),
            BinOpV2::Or => mk_op64(arena, A64AluOp::Or64, a, b),
            BinOpV2::Xor => mk_op64(arena, A64AluOp::Xor64, a, b),
            BinOpV2::Shl => mk_op64(arena, A64AluOp::Shl64, a, b),
            BinOpV2::ShrU => mk_op64(arena, A64AluOp::ShrU64, a, b),
            BinOpV2::ShrS => mk_op64(arena, A64AluOp::ShrS64, a, b),
            BinOpV2::Eq => mk_op64(arena, A64AluOp::Eq64, a, b),
            BinOpV2::Ne => mk_op64(arena, A64AluOp::Ne64, a, b),
            BinOpV2::LtU => mk_op64(arena, A64AluOp::LtU64, a, b),
            BinOpV2::LeU => mk_op64(arena, A64AluOp::LeU64, a, b),
            BinOpV2::GtU => mk_op64(arena, A64AluOp::GtU64, a, b),
            BinOpV2::GeU => mk_op64(arena, A64AluOp::GeU64, a, b),
            BinOpV2::LtS => mk_op64(arena, A64AluOp::LtS64, a, b),
            BinOpV2::LeS => mk_op64(arena, A64AluOp::LeS64, a, b),
            BinOpV2::GtS => mk_op64(arena, A64AluOp::GtS64, a, b),
            BinOpV2::GeS => mk_op64(arena, A64AluOp::GeS64, a, b),
        };
    }
    match op {
        BinOpV2::Add => {
            let s = mk_op64(arena, A64AluOp::Add32, a, b);
            mask_sym64(arena, op_ty, s)
        }
        BinOpV2::Sub => {
            let s = mk_op64(arena, A64AluOp::Sub32, a, b);
            mask_sym64(arena, op_ty, s)
        }
        BinOpV2::And => mk_op64(arena, A64AluOp::And32, a, b),
        BinOpV2::Or => mk_op64(arena, A64AluOp::Or32, a, b),
        BinOpV2::Xor => mk_op64(arena, A64AluOp::Xor32, a, b),
        BinOpV2::Shl => {
            let sh = shift_mask_sym64(arena, op_ty, b);
            let s = mk_op64(arena, A64AluOp::Shl32, a, sh);
            mask_sym64(arena, op_ty, s)
        }
        BinOpV2::ShrU => {
            let sh = shift_mask_sym64(arena, op_ty, b);
            mk_op64(arena, A64AluOp::ShrU32, a, sh)
        }
        BinOpV2::ShrS => {
            let sa = sext_sym64(arena, op_ty, a);
            let sh = shift_mask_sym64(arena, op_ty, b);
            let s = mk_op64(arena, A64AluOp::ShrS32, sa, sh);
            mask_sym64(arena, op_ty, s)
        }
        BinOpV2::Eq => mk_op64(arena, A64AluOp::Eq32, a, b),
        BinOpV2::Ne => mk_op64(arena, A64AluOp::Ne32, a, b),
        BinOpV2::LtU => mk_op64(arena, A64AluOp::LtU32, a, b),
        BinOpV2::LeU => mk_op64(arena, A64AluOp::LeU32, a, b),
        BinOpV2::GtU => mk_op64(arena, A64AluOp::GtU32, a, b),
        BinOpV2::GeU => mk_op64(arena, A64AluOp::GeU32, a, b),
        BinOpV2::LtS => {
            let sa = sext_sym64(arena, op_ty, a);
            let sb = sext_sym64(arena, op_ty, b);
            mk_op64(arena, A64AluOp::LtS32, sa, sb)
        }
        BinOpV2::LeS => {
            let sa = sext_sym64(arena, op_ty, a);
            let sb = sext_sym64(arena, op_ty, b);
            mk_op64(arena, A64AluOp::LeS32, sa, sb)
        }
        BinOpV2::GtS => {
            let sa = sext_sym64(arena, op_ty, a);
            let sb = sext_sym64(arena, op_ty, b);
            mk_op64(arena, A64AluOp::GtS32, sa, sb)
        }
        BinOpV2::GeS => {
            let sa = sext_sym64(arena, op_ty, a);
            let sb = sext_sym64(arena, op_ty, b);
            mk_op64(arena, A64AluOp::GeS32, sa, sb)
        }
    }
}

/// Lower any `MiniIR v2` cast into a single `Sym64` ID.
pub fn lower_cast_sym_a64(
    arena: &mut Sym64Arena,
    op: CastOp,
    src_ty: IntTy,
    dst_ty: IntTy,
    s: u32,
) -> u32 {
    let zero = c64(arena, 0);
    match op {
        CastOp::ZExt | CastOp::Bitcast => s,
        CastOp::SExt => {
            if dst_ty.is_64() {
                match src_ty {
                    IntTy::U8 | IntTy::I8 => mk_op64(arena, A64AluOp::Sxtb64, s, zero),
                    IntTy::U16 | IntTy::I16 => mk_op64(arena, A64AluOp::Sxth64, s, zero),
                    IntTy::U32 | IntTy::I32 => mk_op64(arena, A64AluOp::Sxtw64, s, zero),
                    _ => s,
                }
            } else {
                let s32 = sext_sym64(arena, src_ty, s);
                mask_sym64(arena, dst_ty, s32)
            }
        }
        CastOp::Trunc => match dst_ty {
            IntTy::U8 | IntTy::I8 => {
                let m = c64(arena, 0xFF);
                mk_op64(arena, A64AluOp::And32, s, m)
            }
            IntTy::U16 | IntTy::I16 => {
                let m = c64(arena, 0xFFFF);
                mk_op64(arena, A64AluOp::And32, s, m)
            }
            IntTy::U32 | IntTy::I32 => mk_op64(arena, A64AluOp::Or32, zero, s),
            _ => s,
        },
    }
}

struct IrBlockSym {
    effects: Vec<A64MachEffect>,
    ret_sym: u32,
    edge1_syms: Vec<u32>,
    edge2_syms: Vec<u32>,
    cond_sym: u32,
}

fn ir_lower_load_a64(
    arena: &mut Sym64Arena,
    width: MemWidth,
    signed: bool,
    dst_ty: IntTy,
    addr_sym: u32,
    effects: &mut Vec<A64MachEffect>,
) -> u32 {
    let k = effects.len() as u32;
    match width {
        MemWidth::Byte => {
            if signed && dst_ty.bit_width() > 8 {
                effects.push(A64MachEffect::Load64 {
                    width: MemWidth::Byte,
                    signed: true,
                    dst_64: dst_ty.is_64(),
                    addr: addr_sym,
                });
                let raw = intern64(arena, Sym64::Eff(k));
                if dst_ty.bit_width() == 16 {
                    mask_sym64(arena, dst_ty, raw)
                } else {
                    raw
                }
            } else {
                effects.push(A64MachEffect::Load64 {
                    width: MemWidth::Byte,
                    signed: false,
                    dst_64: false,
                    addr: addr_sym,
                });
                intern64(arena, Sym64::Eff(k))
            }
        }
        MemWidth::Half => {
            if signed && dst_ty.bit_width() > 16 {
                effects.push(A64MachEffect::Load64 {
                    width: MemWidth::Half,
                    signed: true,
                    dst_64: dst_ty.is_64(),
                    addr: addr_sym,
                });
                intern64(arena, Sym64::Eff(k))
            } else {
                effects.push(A64MachEffect::Load64 {
                    width: MemWidth::Half,
                    signed: false,
                    dst_64: false,
                    addr: addr_sym,
                });
                intern64(arena, Sym64::Eff(k))
            }
        }
        MemWidth::Word => {
            let sign_ext64 = signed && dst_ty.is_64();
            effects.push(A64MachEffect::Load64 {
                width: MemWidth::Word,
                signed: sign_ext64,
                dst_64: sign_ext64,
                addr: addr_sym,
            });
            intern64(arena, Sym64::Eff(k))
        }
        MemWidth::DWord => {
            effects.push(A64MachEffect::Load64 {
                width: MemWidth::DWord,
                signed: false,
                dst_64: true,
                addr: addr_sym,
            });
            intern64(arena, Sym64::Eff(k))
        }
    }
}

fn gather_syms(val_sym: &[u32], val_def: &[bool], args: &[u32]) -> Option<Vec<u32>> {
    let mut out = Vec::new();
    let mut ok = true;
    let mut i: usize = 0;
    while ok && i < args.len() {
        let a = args[i] as usize;
        if a >= val_sym.len() || a >= val_def.len() || !val_def[a] {
            ok = false;
        } else {
            out.push(val_sym[a]);
        }
        i += 1;
    }
    if ok {
        Some(out)
    } else {
        None
    }
}

struct IrLowerStateA64 {
    val_sym: Vec<u32>,
    val_def: Vec<bool>,
    effects: Vec<A64MachEffect>,
}

fn bind_ir_block_params_a64_at(
    arena: &mut Sym64Arena,
    n: usize,
    params: &[u32],
    pi: usize,
    st: &mut IrLowerStateA64,
) -> bool {
    if pi >= params.len() {
        true
    } else {
        let p = params[pi] as usize;
        if p >= n || p >= st.val_sym.len() || p >= st.val_def.len() {
            false
        } else {
            st.val_sym[p] = intern64(arena, Sym64::Param(pi as u32));
            st.val_def[p] = true;
            bind_ir_block_params_a64_at(arena, n, params, pi + 1, st)
        }
    }
}

fn ir_lower_one_instr_a64(
    arena: &mut Sym64Arena,
    m: &ModuleV2,
    n: usize,
    instr: &InstrV2,
    st: &mut IrLowerStateA64,
) -> bool {
    match instr {
        InstrV2::Const { dst, ty, val } => {
            let d = *dst as usize;
            if d >= n || d >= st.val_sym.len() || d >= st.val_def.len() {
                false
            } else {
                st.val_sym[d] = c64(arena, mask_val(*ty, *val));
                st.val_def[d] = true;
                true
            }
        }
        InstrV2::Copy { dst, src } => {
            let d = *dst as usize;
            let s = *src as usize;
            if d >= n
                || s >= n
                || d >= st.val_sym.len()
                || s >= st.val_sym.len()
                || d >= st.val_def.len()
                || s >= st.val_def.len()
                || !st.val_def[s]
            {
                false
            } else {
                st.val_sym[d] = st.val_sym[s];
                st.val_def[d] = true;
                true
            }
        }
        InstrV2::Binary {
            dst,
            op,
            op_ty,
            lhs,
            rhs,
        } => {
            let d = *dst as usize;
            let l = *lhs as usize;
            let r = *rhs as usize;
            if d >= n
                || l >= n
                || r >= n
                || d >= st.val_sym.len()
                || l >= st.val_sym.len()
                || r >= st.val_sym.len()
                || d >= st.val_def.len()
                || l >= st.val_def.len()
                || r >= st.val_def.len()
                || !st.val_def[l]
                || !st.val_def[r]
            {
                false
            } else {
                st.val_sym[d] =
                    lower_binop_sym_a64(arena, *op, *op_ty, st.val_sym[l], st.val_sym[r]);
                st.val_def[d] = true;
                true
            }
        }
        InstrV2::Cast {
            dst,
            op,
            src_ty,
            dst_ty,
            src,
        } => {
            let d = *dst as usize;
            let s = *src as usize;
            if d >= n
                || s >= n
                || d >= st.val_sym.len()
                || s >= st.val_sym.len()
                || d >= st.val_def.len()
                || s >= st.val_def.len()
                || !st.val_def[s]
            {
                false
            } else {
                st.val_sym[d] = lower_cast_sym_a64(arena, *op, *src_ty, *dst_ty, st.val_sym[s]);
                st.val_def[d] = true;
                true
            }
        }
        InstrV2::Load {
            dst,
            width,
            signed,
            dst_ty,
            addr,
        } => {
            let d = *dst as usize;
            let a = *addr as usize;
            if d >= n
                || a >= n
                || d >= st.val_sym.len()
                || a >= st.val_sym.len()
                || d >= st.val_def.len()
                || a >= st.val_def.len()
                || !st.val_def[a]
            {
                false
            } else {
                st.val_sym[d] = ir_lower_load_a64(
                    arena,
                    *width,
                    *signed,
                    *dst_ty,
                    st.val_sym[a],
                    &mut st.effects,
                );
                st.val_def[d] = true;
                true
            }
        }
        InstrV2::Store { width, addr, val } => {
            let a = *addr as usize;
            let v = *val as usize;
            if a >= n
                || v >= n
                || a >= st.val_sym.len()
                || v >= st.val_sym.len()
                || a >= st.val_def.len()
                || v >= st.val_def.len()
                || !st.val_def[a]
                || !st.val_def[v]
            {
                false
            } else {
                st.effects.push(A64MachEffect::Store64 {
                    width: *width,
                    addr: st.val_sym[a],
                    val: st.val_sym[v],
                });
                true
            }
        }
        InstrV2::Call { dst, callee, args } => {
            let d = *dst as usize;
            let c = *callee as usize;
            if d >= n
                || c >= m.functions.len()
                || d >= st.val_sym.len()
                || d >= st.val_def.len()
            {
                false
            } else {
                match gather_syms(&st.val_sym, &st.val_def, args) {
                    Some(call_args) => {
                        let k = st.effects.len() as u32;
                        st.effects.push(A64MachEffect::Call {
                            callee: *callee,
                            args: call_args,
                        });
                        st.val_sym[d] = intern64(arena, Sym64::Eff(k));
                        st.val_def[d] = true;
                        true
                    }
                    None => false,
                }
            }
        }
    }
}

fn ir_lower_instrs_a64_at(
    arena: &mut Sym64Arena,
    m: &ModuleV2,
    n: usize,
    instrs: &[InstrV2],
    ii: usize,
    st: &mut IrLowerStateA64,
) -> bool {
    if ii >= instrs.len() {
        true
    } else if !ir_lower_one_instr_a64(arena, m, n, &instrs[ii], st) {
        false
    } else {
        ir_lower_instrs_a64_at(arena, m, n, instrs, ii + 1, st)
    }
}

fn lower_ir_block_sym_a64(
    arena: &mut Sym64Arena,
    m: &ModuleV2,
    f: &FunctionV2,
    block: &BlockV2,
) -> Option<IrBlockSym> {
    let n = f.value_types.len();
    let mut st = IrLowerStateA64 {
        val_sym: vec![0u32; n],
        val_def: vec![false; n],
        effects: Vec::new(),
    };
    if !bind_ir_block_params_a64_at(arena, n, &block.params, 0, &mut st) {
        return None;
    }
    if !ir_lower_instrs_a64_at(arena, m, n, &block.instrs, 0, &mut st) {
        return None;
    }
    let val_sym = st.val_sym;
    let val_def = st.val_def;
    let effects = st.effects;

    let zero = c64(arena, 0);
    match &block.term {
        TermV2::Trap => Some(IrBlockSym {
            effects,
            ret_sym: zero,
            edge1_syms: Vec::new(),
            edge2_syms: Vec::new(),
            cond_sym: zero,
        }),
        TermV2::Return { val } => {
            let v = *val as usize;
            if v >= n || !val_def[v] {
                return None;
            }
            Some(IrBlockSym {
                effects,
                ret_sym: val_sym[v],
                edge1_syms: Vec::new(),
                edge2_syms: Vec::new(),
                cond_sym: zero,
            })
        }
        TermV2::Jump { args, .. } => {
            let e1 = match gather_syms(&val_sym, &val_def, args) {
                Some(v) => v,
                None => return None,
            };
            Some(IrBlockSym {
                effects,
                ret_sym: zero,
                edge1_syms: e1,
                edge2_syms: Vec::new(),
                cond_sym: zero,
            })
        }
        TermV2::BrIf {
            cond,
            then_args,
            else_args,
            ..
        } => {
            let c = *cond as usize;
            if c >= n || !val_def[c] {
                return None;
            }
            let e1 = match gather_syms(&val_sym, &val_def, then_args) {
                Some(v) => v,
                None => return None,
            };
            let e2 = match gather_syms(&val_sym, &val_def, else_args) {
                Some(v) => v,
                None => return None,
            };
            Some(IrBlockSym {
                effects,
                ret_sym: zero,
                edge1_syms: e1,
                edge2_syms: e2,
                cond_sym: val_sym[c],
            })
        }
    }
}

#[derive(Clone, Copy)]
struct CmpState {
    sf: bool,
    lhs: u32,
    rhs: u32,
}

struct SymMachState {
    regs: Vec<u32>,
    spills: Vec<u32>,
    effects: Vec<A64MachEffect>,
    flags: Option<CmpState>,
}

fn clone_u32_vec(src: &[u32]) -> Vec<u32> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < src.len() {
        out.push(src[i]);
        i += 1;
    }
    out
}

fn clone_sym_mach_state_no_effects(st: &SymMachState) -> SymMachState {
    SymMachState {
        regs: clone_u32_vec(&st.regs),
        spills: clone_u32_vec(&st.spills),
        effects: Vec::new(),
        flags: st.flags,
    }
}

fn reg_in_list(list: &[u8], r: u8) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while !found && i < list.len() {
        if list[i] == r {
            found = true;
        }
        i += 1;
    }
    found
}

fn check_saved_regs_valid(saved_regs: &[u8]) -> bool {
    let mut ok = true;
    let mut i: usize = 0;
    while ok && i < saved_regs.len() {
        let r = saved_regs[i];
        if !is_callee_saved_reg_a64(r) {
            ok = false;
        } else {
            let mut j = i + 1;
            while ok && j < saved_regs.len() {
                if saved_regs[j] == r {
                    ok = false;
                }
                j += 1;
            }
        }
        i += 1;
    }
    ok
}

/// Check whether writing GP register `rd` is permitted inside a function body (ZR writes allowed).
fn reg_writable(rd: u8, saved_regs: &[u8], has_mem: bool, allow_x28: bool) -> bool {
    if rd == REG_ZR {
        return true;
    }
    if rd >= 32 || rd == REG_X18 || rd == REG_FP || rd == REG_LR {
        return false;
    }
    if has_mem && rd == REG_X28 && !allow_x28 {
        return false;
    }
    if is_callee_saved_reg_a64(rd) {
        reg_in_list(saved_regs, rd)
    } else {
        true
    }
}

fn read_sym_reg(arena: &mut Sym64Arena, st: &SymMachState, r: u8) -> Option<u32> {
    if r == REG_ZR {
        Some(c64(arena, 0))
    } else if r == REG_X18 || (r as usize) >= st.regs.len() {
        None
    } else {
        let v = st.regs[r as usize];
        if v == NO_SYM {
            None
        } else {
            Some(v)
        }
    }
}

fn write_sym_reg(st: &mut SymMachState, rd: u8, v: u32) {
    if rd != REG_ZR && (rd as usize) < st.regs.len() {
        st.regs[rd as usize] = v;
    }
}

fn clobber_caller_saved(regs: &mut [u32]) {
    let mut r: usize = 0;
    while r < regs.len() {
        if is_caller_saved_reg_a64(r as u8) {
            regs[r] = NO_SYM;
        }
        r += 1;
    }
}

fn extract_a64_mem_offset(arena: &mut Sym64Arena, addr_sym: u32) -> Option<u32> {
    match get_sym64(&arena.nodes, addr_sym) {
        Some(Sym64::MemBase) => Some(c64(arena, 0)),
        Some(Sym64::Op {
            op: A64AluOp::AddExtUxtw,
            lhs,
            rhs,
        }) => match get_sym64(&arena.nodes, lhs) {
            Some(Sym64::MemBase) => Some(rhs),
            _ => None,
        },
        _ => None,
    }
}

fn find_callee_by_entry(funcs: &[AArch64FuncPlan], target_idx: u32) -> Option<u32> {
    let mut found: Option<u32> = None;
    let mut i: usize = 0;
    while found.is_none() && i < funcs.len() {
        if funcs[i].entry_idx == target_idx {
            found = Some(i as u32);
        }
        i += 1;
    }
    found
}

fn read_abi_call_args(
    arena: &mut Sym64Arena,
    st: &SymMachState,
    start_reg: u8,
    count: usize,
) -> Option<Vec<u32>> {
    let mut out = Vec::new();
    let mut ok = true;
    let mut k: usize = 0;
    while ok && k < count {
        let reg = start_reg + (k as u8);
        match read_sym_reg(arena, st, reg) {
            Some(sym) => out.push(sym),
            None => {
                ok = false;
            }
        }
        k += 1;
    }
    if ok {
        Some(out)
    } else {
        None
    }
}

fn cond_to_cmp_op(sf: bool, cond: u8) -> Option<A64AluOp> {
    if sf {
        match cond {
            COND_NE => Some(A64AluOp::Eq64),
            COND_EQ => Some(A64AluOp::Ne64),
            COND_HS => Some(A64AluOp::LtU64),
            COND_HI => Some(A64AluOp::LeU64),
            COND_LS => Some(A64AluOp::GtU64),
            COND_LO => Some(A64AluOp::GeU64),
            COND_GE => Some(A64AluOp::LtS64),
            COND_GT => Some(A64AluOp::LeS64),
            COND_LE => Some(A64AluOp::GtS64),
            COND_LT => Some(A64AluOp::GeS64),
            _ => None,
        }
    } else {
        match cond {
            COND_NE => Some(A64AluOp::Eq32),
            COND_EQ => Some(A64AluOp::Ne32),
            COND_HS => Some(A64AluOp::LtU32),
            COND_HI => Some(A64AluOp::LeU32),
            COND_LS => Some(A64AluOp::GtU32),
            COND_LO => Some(A64AluOp::GeU32),
            COND_GE => Some(A64AluOp::LtS32),
            COND_GT => Some(A64AluOp::LeS32),
            COND_LE => Some(A64AluOp::GtS32),
            COND_LT => Some(A64AluOp::GeS32),
            _ => None,
        }
    }
}

fn sym_step_rr(
    arena: &mut Sym64Arena,
    fplan: &AArch64FuncPlan,
    has_mem: bool,
    allow_x28: bool,
    op: A64AluOp,
    rd: u8,
    rn: u8,
    rm: u8,
    st: &mut SymMachState,
) -> bool {
    if !reg_writable(rd, &fplan.saved_regs, has_mem, allow_x28) {
        return false;
    }
    let a = match read_sym_reg(arena, st, rn) {
        Some(x) => x,
        None => return false,
    };
    let b = match read_sym_reg(arena, st, rm) {
        Some(y) => y,
        None => return false,
    };
    let v = mk_op64(arena, op, a, b);
    write_sym_reg(st, rd, v);
    true
}

fn sym_step_mem_load(
    arena: &mut Sym64Arena,
    fplan: &AArch64FuncPlan,
    has_mem: bool,
    allow_effects: bool,
    allow_x28: bool,
    width: MemWidth,
    signed: bool,
    dst_64: bool,
    rt: u8,
    rn: u8,
    st: &mut SymMachState,
) -> bool {
    if !allow_effects
        || !has_mem
        || rn == REG_SP
        || !reg_writable(rt, &fplan.saved_regs, has_mem, allow_x28)
    {
        return false;
    }
    let base = match read_sym_reg(arena, st, rn) {
        Some(x) => x,
        None => return false,
    };
    let off = match extract_a64_mem_offset(arena, base) {
        Some(o) => o,
        None => return false,
    };
    let k = st.effects.len() as u32;
    st.effects.push(A64MachEffect::Load64 {
        width,
        signed,
        dst_64,
        addr: off,
    });
    let v = intern64(arena, Sym64::Eff(k));
    write_sym_reg(st, rt, v);
    true
}

fn sym_step_mem_store(
    arena: &mut Sym64Arena,
    has_mem: bool,
    allow_effects: bool,
    width: MemWidth,
    rt: u8,
    rn: u8,
    st: &mut SymMachState,
) -> bool {
    if !allow_effects || !has_mem || rn == REG_SP {
        return false;
    }
    let base = match read_sym_reg(arena, st, rn) {
        Some(x) => x,
        None => return false,
    };
    let val = match read_sym_reg(arena, st, rt) {
        Some(x) => x,
        None => return false,
    };
    let off = match extract_a64_mem_offset(arena, base) {
        Some(o) => o,
        None => return false,
    };
    st.effects.push(A64MachEffect::Store64 {
        width,
        addr: off,
        val,
    });
    true
}

fn sym_step_call(
    arena: &mut Sym64Arena,
    m: &ModuleV2,
    plan: &AArch64Plan,
    prog_len: usize,
    pc_idx: usize,
    imm26: u32,
    allow_effects: bool,
    st: &mut SymMachState,
) -> bool {
    let has_mem = m.mem_size > 0;
    if !allow_effects {
        return false;
    }
    let target_idx64 = (pc_idx as u64).wrapping_add(sext26(imm26));
    if target_idx64 >= (prog_len as u64) {
        return false;
    }
    let callee = match find_callee_by_entry(&plan.funcs, target_idx64 as u32) {
        Some(c) => c,
        None => return false,
    };
    let ci = callee as usize;
    if ci >= m.functions.len() || m.functions[ci].blocks.is_empty() {
        return false;
    }
    let arg_count = m.functions[ci].blocks[0].params.len();
    let start_reg = if has_mem {
        let x0_is_mem_base = match read_sym_reg(arena, st, REG_X0) {
            Some(id) => match get_sym64(&arena.nodes, id) {
                Some(Sym64::MemBase) => true,
                _ => false,
            },
            None => false,
        };
        if !x0_is_mem_base || arg_count > 7 {
            return false;
        }
        REG_X1
    } else {
        if arg_count > 8 {
            return false;
        }
        REG_X0
    };
    let call_args = match read_abi_call_args(arena, st, start_reg, arg_count) {
        Some(v) => v,
        None => return false,
    };
    let k = st.effects.len() as u32;
    st.effects.push(A64MachEffect::Call {
        callee,
        args: call_args,
    });
    clobber_caller_saved(&mut st.regs);
    st.flags = None;
    st.regs[REG_X0 as usize] = intern64(arena, Sym64::Eff(k));
    true
}

fn sym_step_instr(
    arena: &mut Sym64Arena,
    m: &ModuleV2,
    plan: &AArch64Plan,
    fplan: &AArch64FuncPlan,
    prog_len: usize,
    pc_idx: usize,
    instr: A64Instr,
    allow_effects: bool,
    allow_x28: bool,
    st: &mut SymMachState,
) -> bool {
    let has_mem = m.mem_size > 0;
    match instr {
        A64Instr::Movz { sf, rd, imm16, hw } => {
            if !reg_writable(rd, &fplan.saved_regs, has_mem, allow_x28) {
                return false;
            }
            if !sf && hw >= 2 {
                return false;
            }
            let raw = (imm16 as u64) << ((hw as u32) * 16);
            let val = if sf { raw } else { raw & 0xFFFF_FFFF };
            let id = c64(arena, val);
            write_sym_reg(st, rd, id);
            true
        }
        A64Instr::Movk { sf, rd, imm16, hw } => {
            if !reg_writable(rd, &fplan.saved_regs, has_mem, allow_x28) {
                return false;
            }
            if !sf && hw >= 2 {
                return false;
            }
            let prev_id = match read_sym_reg(arena, st, rd) {
                Some(id) => id,
                None => return false,
            };
            let prev = match is_const_sym64(get_sym64(&arena.nodes, prev_id)) {
                Some(v) => v,
                None => return false,
            };
            let shift = (hw as u32) * 16;
            let clear = !(0xFFFFu64 << shift);
            let next = (prev & clear) | ((imm16 as u64) << shift);
            let val = if sf { next } else { next & 0xFFFF_FFFF };
            let id = c64(arena, val);
            write_sym_reg(st, rd, id);
            true
        }
        A64Instr::OrrReg { sf, rd, rn, rm } => {
            let op = if sf { A64AluOp::Or64 } else { A64AluOp::Or32 };
            sym_step_rr(arena, fplan, has_mem, allow_x28, op, rd, rn, rm, st)
        }
        A64Instr::AndReg { sf, rd, rn, rm } => {
            let op = if sf { A64AluOp::And64 } else { A64AluOp::And32 };
            sym_step_rr(arena, fplan, has_mem, allow_x28, op, rd, rn, rm, st)
        }
        A64Instr::EorReg { sf, rd, rn, rm } => {
            let op = if sf { A64AluOp::Xor64 } else { A64AluOp::Xor32 };
            sym_step_rr(arena, fplan, has_mem, allow_x28, op, rd, rn, rm, st)
        }
        A64Instr::AddReg { sf, rd, rn, rm } => {
            let op = if sf { A64AluOp::Add64 } else { A64AluOp::Add32 };
            sym_step_rr(arena, fplan, has_mem, allow_x28, op, rd, rn, rm, st)
        }
        A64Instr::SubReg { sf, rd, rn, rm } => {
            let op = if sf { A64AluOp::Sub64 } else { A64AluOp::Sub32 };
            sym_step_rr(arena, fplan, has_mem, allow_x28, op, rd, rn, rm, st)
        }
        A64Instr::SubsReg { sf, rd, rn, rm } => {
            if rd != REG_ZR {
                return false;
            }
            let a = match read_sym_reg(arena, st, rn) {
                Some(x) => x,
                None => return false,
            };
            let b = match read_sym_reg(arena, st, rm) {
                Some(y) => y,
                None => return false,
            };
            st.flags = Some(CmpState { sf, lhs: a, rhs: b });
            true
        }
        A64Instr::AddExtUxtw { rd, rn, rm } => {
            if rd == REG_SP || rn == REG_SP {
                return false;
            }
            sym_step_rr(
                arena,
                fplan,
                has_mem,
                allow_x28,
                A64AluOp::AddExtUxtw,
                rd,
                rn,
                rm,
                st,
            )
        }
        A64Instr::Lslv { sf, rd, rn, rm } => {
            let op = if sf { A64AluOp::Shl64 } else { A64AluOp::Shl32 };
            sym_step_rr(arena, fplan, has_mem, allow_x28, op, rd, rn, rm, st)
        }
        A64Instr::Lsrv { sf, rd, rn, rm } => {
            let op = if sf { A64AluOp::ShrU64 } else { A64AluOp::ShrU32 };
            sym_step_rr(arena, fplan, has_mem, allow_x28, op, rd, rn, rm, st)
        }
        A64Instr::Asrv { sf, rd, rn, rm } => {
            let op = if sf { A64AluOp::ShrS64 } else { A64AluOp::ShrS32 };
            sym_step_rr(arena, fplan, has_mem, allow_x28, op, rd, rn, rm, st)
        }
        A64Instr::Csinc {
            rd, rn, rm, cond, ..
        } => {
            if rn != REG_ZR || rm != REG_ZR {
                return false;
            }
            if !reg_writable(rd, &fplan.saved_regs, has_mem, allow_x28) {
                return false;
            }
            let cmp = match st.flags {
                Some(c) => c,
                None => return false,
            };
            let op = match cond_to_cmp_op(cmp.sf, cond) {
                Some(o) => o,
                None => return false,
            };
            let v = mk_op64(arena, op, cmp.lhs, cmp.rhs);
            write_sym_reg(st, rd, v);
            true
        }
        A64Instr::Sbfm {
            sf,
            rd,
            rn,
            immr,
            imms,
        } => {
            if immr != 0 || !reg_writable(rd, &fplan.saved_regs, has_mem, allow_x28) {
                return false;
            }
            let op = match (sf, imms) {
                (false, 7) => A64AluOp::Sxtb32,
                (false, 15) => A64AluOp::Sxth32,
                (true, 7) => A64AluOp::Sxtb64,
                (true, 15) => A64AluOp::Sxth64,
                (true, 31) => A64AluOp::Sxtw64,
                _ => return false,
            };
            let a = match read_sym_reg(arena, st, rn) {
                Some(x) => x,
                None => return false,
            };
            let zero = c64(arena, 0);
            let v = mk_op64(arena, op, a, zero);
            write_sym_reg(st, rd, v);
            true
        }
        A64Instr::Ldrb { rt, rn } => sym_step_mem_load(
            arena, fplan, has_mem, allow_effects, allow_x28, MemWidth::Byte, false, false, rt, rn, st,
        ),
        A64Instr::Ldrh { rt, rn } => sym_step_mem_load(
            arena, fplan, has_mem, allow_effects, allow_x28, MemWidth::Half, false, false, rt, rn, st,
        ),
        A64Instr::LdrW { rt, rn } => sym_step_mem_load(
            arena, fplan, has_mem, allow_effects, allow_x28, MemWidth::Word, false, false, rt, rn, st,
        ),
        A64Instr::LdrsbW { rt, rn } => sym_step_mem_load(
            arena, fplan, has_mem, allow_effects, allow_x28, MemWidth::Byte, true, false, rt, rn, st,
        ),
        A64Instr::LdrshW { rt, rn } => sym_step_mem_load(
            arena, fplan, has_mem, allow_effects, allow_x28, MemWidth::Half, true, false, rt, rn, st,
        ),
        A64Instr::LdrsbX { rt, rn } => sym_step_mem_load(
            arena, fplan, has_mem, allow_effects, allow_x28, MemWidth::Byte, true, true, rt, rn, st,
        ),
        A64Instr::LdrshX { rt, rn } => sym_step_mem_load(
            arena, fplan, has_mem, allow_effects, allow_x28, MemWidth::Half, true, true, rt, rn, st,
        ),
        A64Instr::LdrswX { rt, rn } => sym_step_mem_load(
            arena, fplan, has_mem, allow_effects, allow_x28, MemWidth::Word, true, true, rt, rn, st,
        ),
        A64Instr::Strb { rt, rn } => {
            sym_step_mem_store(arena, has_mem, allow_effects, MemWidth::Byte, rt, rn, st)
        }
        A64Instr::Strh { rt, rn } => {
            sym_step_mem_store(arena, has_mem, allow_effects, MemWidth::Half, rt, rn, st)
        }
        A64Instr::StrW { rt, rn } => {
            sym_step_mem_store(arena, has_mem, allow_effects, MemWidth::Word, rt, rn, st)
        }
        A64Instr::LdrXImm { rt, rn, imm12 } => {
            if rn == REG_SP {
                if !reg_writable(rt, &fplan.saved_regs, has_mem, allow_x28) {
                    return false;
                }
                let slot = imm12 as usize;
                if slot >= st.spills.len() {
                    return false;
                }
                let v = st.spills[slot];
                if v == NO_SYM {
                    return false;
                }
                write_sym_reg(st, rt, v);
                true
            } else if imm12 == 0 {
                sym_step_mem_load(
                    arena,
                    fplan,
                    has_mem,
                    allow_effects,
                    allow_x28,
                    MemWidth::DWord,
                    false,
                    true,
                    rt,
                    rn,
                    st,
                )
            } else {
                false
            }
        }
        A64Instr::StrXImm { rt, rn, imm12 } => {
            if rn == REG_SP {
                let val = match read_sym_reg(arena, st, rt) {
                    Some(x) => x,
                    None => return false,
                };
                let slot = imm12 as usize;
                if slot >= st.spills.len() {
                    return false;
                }
                st.spills[slot] = val;
                true
            } else if imm12 == 0 {
                sym_step_mem_store(arena, has_mem, allow_effects, MemWidth::DWord, rt, rn, st)
            } else {
                false
            }
        }
        A64Instr::Bl { imm26 } => {
            sym_step_call(arena, m, plan, prog_len, pc_idx, imm26, allow_effects, st)
        }
        // `AddImm`, `SubImm`, `B`, `Cbz`, `Cbnz`, `Ret` are only allowed in prologue/epilogue/terminators.
        _ => false,
    }
}

fn sym_exec_range(
    arena: &mut Sym64Arena,
    m: &ModuleV2,
    plan: &AArch64Plan,
    fplan: &AArch64FuncPlan,
    prog: &[A64Instr],
    start: usize,
    end: usize,
    allow_effects: bool,
    allow_x28: bool,
    st: &mut SymMachState,
) -> bool {
    let mut ok = true;
    let mut cur = start;
    while ok && cur < end {
        if cur >= prog.len() {
            ok = false;
        } else if !sym_step_instr(
            arena,
            m,
            plan,
            fplan,
            prog.len(),
            cur,
            prog[cur],
            allow_effects,
            allow_x28,
            st,
        ) {
            ok = false;
        }
        cur += 1;
    }
    ok
}

fn check_loc_valid(loc: AArch64ValLoc, fplan: &AArch64FuncPlan, has_mem: bool) -> bool {
    match loc {
        AArch64ValLoc::Reg64(r) => {
            r != REG_ZR && reg_writable(r, &fplan.saved_regs, has_mem, false)
        }
        AArch64ValLoc::Spill64(s) => s < fplan.spill_slots,
    }
}

fn init_param_locs(
    arena: &mut Sym64Arena,
    fplan: &AArch64FuncPlan,
    params: &[u32],
    locs: &[AArch64ValLoc],
    has_mem: bool,
    st: &mut SymMachState,
) -> bool {
    if params.len() != locs.len() {
        return false;
    }
    let mut ok = true;
    let mut i: usize = 0;
    while ok && i < params.len() {
        let loc = locs[i];
        if !check_loc_valid(loc, fplan, has_mem) {
            ok = false;
        } else {
            let id = intern64(arena, Sym64::Param(i as u32));
            match loc {
                AArch64ValLoc::Reg64(r) => {
                    if st.regs[r as usize] != NO_SYM {
                        ok = false;
                    } else {
                        st.regs[r as usize] = id;
                    }
                }
                AArch64ValLoc::Spill64(s) => {
                    if st.spills[s as usize] != NO_SYM {
                        ok = false;
                    } else {
                        st.spills[s as usize] = id;
                    }
                }
            }
        }
        i += 1;
    }
    ok
}

fn check_loc_matches_sym(st: &SymMachState, loc: AArch64ValLoc, expected: u32) -> bool {
    match loc {
        AArch64ValLoc::Reg64(r) => {
            (r as usize) < st.regs.len()
                && st.regs[r as usize] != NO_SYM
                && st.regs[r as usize] == expected
        }
        AArch64ValLoc::Spill64(s) => {
            (s as usize) < st.spills.len()
                && st.spills[s as usize] != NO_SYM
                && st.spills[s as usize] == expected
        }
    }
}

fn check_locs_match_syms_at(
    st: &SymMachState,
    locs: &[AArch64ValLoc],
    syms: &[u32],
    i: usize,
) -> bool {
    if i >= locs.len() {
        i == syms.len()
    } else if i >= syms.len() {
        false
    } else if !check_loc_matches_sym(st, locs[i], syms[i]) {
        false
    } else {
        check_locs_match_syms_at(st, locs, syms, i + 1)
    }
}

fn check_locs_match_syms(st: &SymMachState, locs: &[AArch64ValLoc], syms: &[u32]) -> bool {
    locs.len() == syms.len() && check_locs_match_syms_at(st, locs, syms, 0)
}

fn check_edge_jump(
    prog: &[A64Instr],
    start: usize,
    end: usize,
    target_start: usize,
) -> (usize, bool) {
    if end > start {
        let last = end - 1;
        match as_b_imm26(prog[last]) {
            Some(imm26) => {
                let dst = (last as u64).wrapping_add(sext26(imm26));
                (last, dst == (target_start as u64))
            }
            None => (end, end == target_start),
        }
    } else {
        (end, end == target_start)
    }
}

fn validate_edge_slice(
    arena: &mut Sym64Arena,
    m: &ModuleV2,
    plan: &AArch64Plan,
    fplan: &AArch64FuncPlan,
    prog: &[A64Instr],
    slice_start: usize,
    slice_end: usize,
    target: u32,
    expected_syms: &[u32],
    mut st: SymMachState,
) -> bool {
    let ti = target as usize;
    if ti >= fplan.blocks.len() || slice_start > slice_end || slice_end > prog.len() {
        return false;
    }
    let target_start = fplan.blocks[ti].start_idx as usize;
    let target_locs = &fplan.blocks[ti].param_locs;
    let (move_end, jump_ok) = check_edge_jump(prog, slice_start, slice_end, target_start);
    if !jump_ok {
        return false;
    }
    if !sym_exec_range(
        arena,
        m,
        plan,
        fplan,
        prog,
        slice_start,
        move_end,
        false,
        false,
        &mut st,
    ) {
        return false;
    }
    arena.nodes.len() < (NO_SYM as usize) && check_locs_match_syms(&st, target_locs, expected_syms)
}

fn check_prologue_saves(
    prog: &[A64Instr],
    saved_regs: &[u8],
    frame_bytes: u32,
    base_idx: usize,
) -> bool {
    let mut ok = true;
    let mut k: usize = 0;
    while ok && k < saved_regs.len() {
        if base_idx + k >= prog.len() {
            ok = false;
        } else {
            let off_bytes = frame_bytes - 24 - (k as u32) * 8;
            let expected = encode_a64_instr(A64Instr::StrXImm {
                rt: saved_regs[k],
                rn: REG_SP,
                imm12: (off_bytes / 8) as u16,
            });
            if encode_a64_instr(prog[base_idx + k]) != expected {
                ok = false;
            }
        }
        k += 1;
    }
    ok
}

fn check_epilogue_restores(
    prog: &[A64Instr],
    saved_regs: &[u8],
    frame_bytes: u32,
    base_idx: usize,
) -> bool {
    let mut ok = true;
    let mut k: usize = 0;
    while ok && k < saved_regs.len() {
        if base_idx + k >= prog.len() {
            ok = false;
        } else {
            let off_bytes = frame_bytes - 24 - (k as u32) * 8;
            let expected = encode_a64_instr(A64Instr::LdrXImm {
                rt: saved_regs[k],
                rn: REG_SP,
                imm12: (off_bytes / 8) as u16,
            });
            if encode_a64_instr(prog[base_idx + k]) != expected {
                ok = false;
            }
        }
        k += 1;
    }
    ok
}

fn choose_u32(cond: bool, a: u32, b: u32) -> u32 {
    if cond {
        a
    } else {
        b
    }
}

fn validate_func_prologue(
    m: &ModuleV2,
    plan: &AArch64Plan,
    f: &FunctionV2,
    fplan: &AArch64FuncPlan,
    prog: &[A64Instr],
) -> bool {
    let has_mem = m.mem_size > 0;
    if fplan.frame_bytes < 16 || fplan.frame_bytes > 2048 || (fplan.frame_bytes % 16) != 0 {
        return false;
    }
    if !check_saved_regs_valid(&fplan.saved_regs) {
        return false;
    }
    if has_mem && !reg_in_list(&fplan.saved_regs, REG_X28) {
        return false;
    }
    let min_frame = (fplan.spill_slots + (fplan.saved_regs.len() as u32) + 2) * 8;
    if min_frame > fplan.frame_bytes {
        return false;
    }
    if fplan.blocks.len() != f.blocks.len()
        || fplan.blocks.is_empty()
        || f.blocks[0].params.len() >= (NO_SYM as usize)
    {
        return false;
    }
    let max_args: usize = if has_mem { 7 } else { 8 };
    if f.blocks[0].params.len() > max_args {
        return false;
    }
    let entry = fplan.entry_idx as usize;
    let b0_start = fplan.blocks[0].start_idx as usize;
    let fixed_pro_len = 3 + fplan.saved_regs.len();
    if entry + fixed_pro_len > b0_start || b0_start > prog.len() {
        return false;
    }
    if encode_a64_instr(prog[entry])
        != encode_a64_instr(A64Instr::SubImm {
            sf: true,
            rd: REG_SP,
            rn: REG_SP,
            imm12: fplan.frame_bytes as u16,
        })
    {
        return false;
    }
    if encode_a64_instr(prog[entry + 1])
        != encode_a64_instr(A64Instr::StrXImm {
            rt: REG_FP,
            rn: REG_SP,
            imm12: ((fplan.frame_bytes - 16) / 8) as u16,
        })
    {
        return false;
    }
    if encode_a64_instr(prog[entry + 2])
        != encode_a64_instr(A64Instr::StrXImm {
            rt: REG_LR,
            rn: REG_SP,
            imm12: ((fplan.frame_bytes - 8) / 8) as u16,
        })
    {
        return false;
    }
    if !check_prologue_saves(prog, &fplan.saved_regs, fplan.frame_bytes, entry + 3) {
        return false;
    }

    let mut arena = Sym64Arena { nodes: Vec::new() };
    let mb_id = intern64(&mut arena, Sym64::MemBase);
    let mut st = SymMachState {
        regs: vec![NO_SYM; 32],
        spills: vec![NO_SYM; fplan.spill_slots as usize],
        effects: Vec::new(),
        flags: None,
    };
    st.regs[REG_X0 as usize] = choose_u32(has_mem, mb_id, NO_SYM);
    let start_reg = if has_mem { REG_X1 } else { REG_X0 };
    let mut expected_syms = Vec::new();
    let mut pi: usize = 0;
    while pi < f.blocks[0].params.len() {
        let p_id = intern64(&mut arena, Sym64::Param(pi as u32));
        st.regs[(start_reg as usize) + pi] = p_id;
        expected_syms.push(p_id);
        pi += 1;
    }

    if !sym_exec_range(
        &mut arena,
        m,
        plan,
        fplan,
        prog,
        entry + fixed_pro_len,
        b0_start,
        false,
        true,
        &mut st,
    ) {
        return false;
    }
    if has_mem && st.regs[REG_X28 as usize] != mb_id {
        return false;
    }
    arena.nodes.len() < (NO_SYM as usize)
        && check_locs_match_syms(&st, &fplan.blocks[0].param_locs, &expected_syms)
}

fn validate_single_aarch64_block(
    m: &ModuleV2,
    plan: &AArch64Plan,
    f: &FunctionV2,
    fplan: &AArch64FuncPlan,
    prog: &[A64Instr],
    bi: usize,
) -> bool {
    let has_mem = m.mem_size > 0;
    let block = &f.blocks[bi];
    let bplan = &fplan.blocks[bi];
    let start = bplan.start_idx as usize;
    let end = bplan.end_idx as usize;
    if start > end
        || end > prog.len()
        || bplan.param_locs.len() != block.params.len()
        || block.params.len() >= (NO_SYM as usize)
    {
        return false;
    }

    let mut arena = Sym64Arena { nodes: Vec::new() };
    let ir_sym = match lower_ir_block_sym_a64(&mut arena, m, f, block) {
        Some(s) => s,
        None => return false,
    };
    if ir_sym.effects.len() >= (NO_SYM as usize) {
        return false;
    }

    let mb_id = intern64(&mut arena, Sym64::MemBase);
    let mut st = SymMachState {
        regs: vec![NO_SYM; 32],
        spills: vec![NO_SYM; fplan.spill_slots as usize],
        effects: Vec::new(),
        flags: None,
    };
    st.regs[REG_X28 as usize] = choose_u32(has_mem, mb_id, NO_SYM);
    if !init_param_locs(
        &mut arena,
        fplan,
        &block.params,
        &bplan.param_locs,
        has_mem,
        &mut st,
    ) {
        return false;
    }

    match &block.term {
        TermV2::Trap => {
            if end <= start {
                return false;
            }
            let trap_idx = end - 1;
            if !sym_exec_range(
                &mut arena, m, plan, fplan, prog, start, trap_idx, true, false, &mut st,
            ) {
                return false;
            }
            if !mach_effects_eq(&st.effects, &ir_sym.effects) {
                return false;
            }
            arena.nodes.len() < (NO_SYM as usize)
                && encode_a64_instr(prog[trap_idx]) == encode_a64_instr(A64Instr::B { imm26: 0 })
        }
        TermV2::Return { .. } => {
            let ep_len = fplan.saved_regs.len() + 4;
            if end < start + ep_len {
                return false;
            }
            let ep_start = end - ep_len;
            if !sym_exec_range(
                &mut arena, m, plan, fplan, prog, start, ep_start, true, false, &mut st,
            ) {
                return false;
            }
            if !mach_effects_eq(&st.effects, &ir_sym.effects) {
                return false;
            }
            if !opt_u32_eq(read_sym_reg(&mut arena, &st, REG_X0), ir_sym.ret_sym) {
                return false;
            }
            if !check_epilogue_restores(prog, &fplan.saved_regs, fplan.frame_bytes, ep_start) {
                return false;
            }
            let fp_idx = ep_start + fplan.saved_regs.len();
            if encode_a64_instr(prog[fp_idx])
                != encode_a64_instr(A64Instr::LdrXImm {
                    rt: REG_FP,
                    rn: REG_SP,
                    imm12: ((fplan.frame_bytes - 16) / 8) as u16,
                })
            {
                return false;
            }
            if encode_a64_instr(prog[fp_idx + 1])
                != encode_a64_instr(A64Instr::LdrXImm {
                    rt: REG_LR,
                    rn: REG_SP,
                    imm12: ((fplan.frame_bytes - 8) / 8) as u16,
                })
            {
                return false;
            }
            if encode_a64_instr(prog[fp_idx + 2])
                != encode_a64_instr(A64Instr::AddImm {
                    sf: true,
                    rd: REG_SP,
                    rn: REG_SP,
                    imm12: fplan.frame_bytes as u16,
                })
            {
                return false;
            }
            arena.nodes.len() < (NO_SYM as usize)
                && encode_a64_instr(prog[fp_idx + 3]) == encode_a64_instr(A64Instr::Ret)
        }
        TermV2::Jump { target, .. } => {
            let ti = *target as usize;
            if ti >= fplan.blocks.len() {
                return false;
            }
            let target_start = fplan.blocks[ti].start_idx as usize;
            let (body_end, jump_ok) = check_edge_jump(prog, start, end, target_start);
            if !jump_ok {
                return false;
            }
            if !sym_exec_range(
                &mut arena, m, plan, fplan, prog, start, body_end, true, false, &mut st,
            ) {
                return false;
            }
            if !mach_effects_eq(&st.effects, &ir_sym.effects) {
                return false;
            }
            arena.nodes.len() < (NO_SYM as usize)
                && check_locs_match_syms(&st, &fplan.blocks[ti].param_locs, &ir_sym.edge1_syms)
        }
        TermV2::BrIf {
            cond,
            then_target,
            else_target,
            ..
        } => {
            let br_idx = bplan.br_idx as usize;
            let stub2 = bplan.else_stub_idx as usize;
            if br_idx < start || br_idx + 1 > stub2 || stub2 > end {
                return false;
            }
            let ci = *cond as usize;
            if ci >= f.value_types.len() {
                return false;
            }
            let expected_sf = f.value_types[ci].is_64();
            if !sym_exec_range(
                &mut arena, m, plan, fplan, prog, start, br_idx, true, false, &mut st,
            ) {
                return false;
            }
            if !mach_effects_eq(&st.effects, &ir_sym.effects) {
                return false;
            }
            let (is_cbnz, sf, rt, imm19) = match as_cbz_or_cbnz(prog[br_idx]) {
                Some(info) => info,
                None => return false,
            };
            if !bool_eq(sf, expected_sf) {
                return false;
            }
            if !opt_u32_eq(read_sym_reg(&mut arena, &st, rt), ir_sym.cond_sym) {
                return false;
            }
            let dst_idx64 = (br_idx as u64).wrapping_add(sext19(imm19));
            if dst_idx64 != (stub2 as u64) {
                return false;
            }
            let st_second = clone_sym_mach_state_no_effects(&st);
            if !is_cbnz {
                // `cbz`: not-taken (cond != 0) -> then_target; taken (cond == 0) -> else_target
                validate_edge_slice(
                    &mut arena,
                    m,
                    plan,
                    fplan,
                    prog,
                    br_idx + 1,
                    stub2,
                    *then_target,
                    &ir_sym.edge1_syms,
                    st,
                ) && validate_edge_slice(
                    &mut arena,
                    m,
                    plan,
                    fplan,
                    prog,
                    stub2,
                    end,
                    *else_target,
                    &ir_sym.edge2_syms,
                    st_second,
                )
            } else {
                // `cbnz`: not-taken (cond == 0) -> else_target; taken (cond != 0) -> then_target
                validate_edge_slice(
                    &mut arena,
                    m,
                    plan,
                    fplan,
                    prog,
                    br_idx + 1,
                    stub2,
                    *else_target,
                    &ir_sym.edge2_syms,
                    st,
                ) && validate_edge_slice(
                    &mut arena,
                    m,
                    plan,
                    fplan,
                    prog,
                    stub2,
                    end,
                    *then_target,
                    &ir_sym.edge1_syms,
                    st_second,
                )
            }
        }
    }
}

fn validate_func_blocks_a64_at(
    m: &ModuleV2,
    plan: &AArch64Plan,
    f: &FunctionV2,
    fplan: &AArch64FuncPlan,
    prog: &[A64Instr],
    bi: usize,
) -> bool {
    if bi >= f.blocks.len() {
        true
    } else if !validate_single_aarch64_block(m, plan, f, fplan, prog, bi) {
        false
    } else {
        validate_func_blocks_a64_at(m, plan, f, fplan, prog, bi + 1)
    }
}

fn validate_plan_funcs_a64_at(
    m: &ModuleV2,
    plan: &AArch64Plan,
    prog: &[A64Instr],
    fi: usize,
) -> bool {
    if fi >= m.functions.len() {
        true
    } else if fi >= plan.funcs.len() {
        false
    } else {
        let f = &m.functions[fi];
        let fplan = &plan.funcs[fi];
        if !validate_func_prologue(m, plan, f, fplan, prog) {
            false
        } else if !validate_func_blocks_a64_at(m, plan, f, fplan, prog, 0) {
            false
        } else {
            validate_plan_funcs_a64_at(m, plan, prog, fi + 1)
        }
    }
}

/// Gate 2 — Verified AArch64 (`A64`) Register-Allocation Binary Translation Validator.
///
/// Decodes `code_bytes` directly word-by-word and verifies:
/// - Canonical minimal A64 instruction encodings (no logical bitmask immediates);
/// - AAPCS64 prologue/epilogue framing, 16-byte stack alignment, `x18` exclusion, callee-saved
///   register discipline (`x19..=x28`, `x29`, `x30`), and spill-slot bounds;
/// - Exact symbolic equivalence of register-allocated A64 instructions against `m` across all
///   blocks, branches, loops, multi-function `bl` calls, `TermV2::Trap` (`b .`), linear memory
///   loads/stores (`AddExtUxtw` + `[rn, #0]`), and all 8 integer types (`u8..u64`, `i8..i64`).
pub fn validate_aarch64_v2(m: &ModuleV2, plan: &AArch64Plan, code_bytes: &[u8]) -> bool {
    if !validate_v2_module(m) {
        return false;
    }
    if plan.funcs.len() != m.functions.len() || m.functions.len() >= (NO_SYM as usize) {
        return false;
    }
    if code_bytes.len() > 65536 {
        return false;
    }
    let prog = match decode_a64_bytes(code_bytes) {
        Some(p) => p,
        None => return false,
    };
    validate_plan_funcs_a64_at(m, plan, &prog, 0)
}
