use alloc::vec;
use alloc::vec::Vec;
use magnetite_ir_v2::{
    validate_v2_module, BinOpV2, BlockV2, CastOp, FunctionV2, InstrV2, IntTy, MemWidth, ModuleV2,
    TermV2,
};

use crate::rv32i_isa::{
    as_branch_zero, as_jal_zero_imm, decode_code_bytes, encode_instr, is_callee_saved_reg,
    is_caller_saved_reg, sext12, sext13, sext21, Rv32iInstr, REG_A0, REG_A1, REG_GP, REG_RA,
    REG_S11, REG_SP, REG_TP, REG_ZERO,
};

/// Register-allocator chosen storage location for an SSA block parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValLoc {
    Reg32(u8),
    Spill32(u32),
    Reg64(u8, u8),
    Spill64(u32),
}

/// Untrusted per-block layout and parameter-location certificate checked by Gate 2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rv32iBlockPlan {
    /// Start instruction index (byte offset = `4 * start_idx`).
    pub start_idx: u32,
    /// Exclusive end instruction index.
    pub end_idx: u32,
    /// For `BrIf` blocks: index of the `beq`/`bne` instruction.
    pub br_idx: u32,
    /// For `BrIf` blocks: start index of the second edge stub (target of `beq`/`bne`).
    pub else_stub_idx: u32,
    /// Assigned storage location for each parameter of this block.
    pub param_locs: Vec<ValLoc>,
}

/// Untrusted per-function ABI & frame plan checked by Gate 2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rv32iFuncPlan {
    pub entry_idx: u32,
    pub frame_bytes: u32,
    pub spill_slots: u32,
    pub saved_regs: Vec<u8>,
    pub blocks: Vec<Rv32iBlockPlan>,
}

/// Complete untrusted RV32I codegen plan checked by Gate 2 against final `.text` bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rv32iPlan {
    pub funcs: Vec<Rv32iFuncPlan>,
}

/// 32-bit RV32I ALU operators in the shared symbolic machine-code algebra.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RvAluOp {
    Add,
    Sub,
    And,
    Or,
    Xor,
    Sll,
    Srl,
    Sra,
    Slt,
    Sltu,
}

/// Canonical 32-bit symbolic expression over block params, effect results, and `MemBase`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sym32 {
    Const(u32),
    ParamLo(u32),
    ParamHi(u32),
    EffLo(u32),
    EffHi(u32),
    MemBase,
    Op { op: RvAluOp, lhs: u32, rhs: u32 },
}

/// Machine-level observable side effect inside a basic block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MachEffect {
    Load32 {
        width: MemWidth,
        signed: bool,
        addr: u32,
    },
    Store32 {
        width: MemWidth,
        addr: u32,
        val: u32,
    },
    Call {
        callee: u32,
        args: Vec<u32>,
    },
}

/// Flat interning arena for 32-bit symbolic expressions.
pub struct Sym32Arena {
    pub nodes: Vec<Sym32>,
}

pub fn eval_rv_alu(op: RvAluOp, a: u32, b: u32) -> u32 {
    let sh = b & 31;
    match op {
        RvAluOp::Add => a.wrapping_add(b),
        RvAluOp::Sub => a.wrapping_sub(b),
        RvAluOp::And => a & b,
        RvAluOp::Or => a | b,
        RvAluOp::Xor => a ^ b,
        RvAluOp::Sll => a << sh,
        RvAluOp::Srl => a >> sh,
        RvAluOp::Sra => {
            if sh == 0 {
                a
            } else if (a & 0x8000_0000) != 0 {
                (a >> sh) | (!0u32 << (32 - sh))
            } else {
                a >> sh
            }
        }
        RvAluOp::Slt => {
            let sa = a ^ 0x8000_0000;
            let sb = b ^ 0x8000_0000;
            if sa < sb {
                1
            } else {
                0
            }
        }
        RvAluOp::Sltu => {
            if a < b {
                1
            } else {
                0
            }
        }
    }
}

fn find_sym32_at(nodes: &[Sym32], target: Sym32, i: usize) -> Option<u32> {
    if i >= nodes.len() {
        None
    } else if nodes[i] == target {
        Some(i as u32)
    } else {
        find_sym32_at(nodes, target, i + 1)
    }
}

pub fn intern32(arena: &mut Sym32Arena, node: Sym32) -> u32 {
    match find_sym32_at(&arena.nodes, node, 0) {
        Some(idx) => idx,
        None => {
            let idx = arena.nodes.len() as u32;
            arena.nodes.push(node);
            idx
        }
    }
}

fn get_sym32(arena: &Sym32Arena, id: u32) -> Option<Sym32> {
    let i = id as usize;
    if i >= arena.nodes.len() {
        None
    } else {
        Some(arena.nodes[i])
    }
}

fn is_comm_rv_alu(op: RvAluOp) -> bool {
    match op {
        RvAluOp::Add | RvAluOp::And | RvAluOp::Or | RvAluOp::Xor => true,
        _ => false,
    }
}

enum Op32Plan {
    Existing(u32),
    Const(u32),
    ReassocMem { mb: u32, off: u32, add: u32 },
    ReassocConst { x: u32, sum: u32 },
    Node { op: RvAluOp, lhs: u32, rhs: u32 },
}

fn opt_u32_eq(opt: Option<u32>, expected: u32) -> bool {
    match opt {
        Some(v) => v == expected,
        None => false,
    }
}

fn bool_eq_v(a: bool, b: bool) -> bool {
    if a {
        b
    } else {
        !b
    }
}

fn vec_u32_eq_at_v(a: &[u32], b: &[u32], i: usize) -> bool {
    if i >= a.len() {
        true
    } else if a[i] != b[i] {
        false
    } else {
        vec_u32_eq_at_v(a, b, i + 1)
    }
}

fn mach_effect_eq(a: &MachEffect, b: &MachEffect) -> bool {
    match (a, b) {
        (
            MachEffect::Load32 {
                width: w1,
                signed: s1,
                addr: a1,
            },
            MachEffect::Load32 {
                width: w2,
                signed: s2,
                addr: a2,
            },
        ) => *w1 == *w2 && bool_eq_v(*s1, *s2) && *a1 == *a2,
        (
            MachEffect::Store32 {
                width: w1,
                addr: a1,
                val: v1,
            },
            MachEffect::Store32 {
                width: w2,
                addr: a2,
                val: v2,
            },
        ) => *w1 == *w2 && *a1 == *a2 && *v1 == *v2,
        (
            MachEffect::Call {
                callee: c1,
                args: a1,
            },
            MachEffect::Call {
                callee: c2,
                args: a2,
            },
        ) => *c1 == *c2 && a1.len() == a2.len() && vec_u32_eq_at_v(a1, a2, 0),
        _ => false,
    }
}

fn mach_effects_eq_at(a: &[MachEffect], b: &[MachEffect], i: usize) -> bool {
    if i >= a.len() {
        true
    } else if !mach_effect_eq(&a[i], &b[i]) {
        false
    } else {
        mach_effects_eq_at(a, b, i + 1)
    }
}

fn mach_effects_eq(a: &[MachEffect], b: &[MachEffect]) -> bool {
    a.len() == b.len() && mach_effects_eq_at(a, b, 0)
}

const NO_SYM: u32 = 0xFFFF_FFFF;

fn clone_u32_vec_at(src: &[u32], i: usize, mut out: Vec<u32>) -> Vec<u32> {
    if i >= src.len() {
        out
    } else {
        out.push(src[i]);
        clone_u32_vec_at(src, i + 1, out)
    }
}

fn clone_sym_mach_state_no_effects(st: &SymMachState) -> SymMachState {
    SymMachState {
        regs: clone_u32_vec_at(&st.regs, 0, Vec::new()),
        spills: clone_u32_vec_at(&st.spills, 0, Vec::new()),
        effects: Vec::new(),
    }
}

fn get_node_slice(nodes: &[Sym32], id: u32) -> Option<Sym32> {
    let i = id as usize;
    if i < nodes.len() {
        Some(nodes[i])
    } else {
        None
    }
}

fn is_const_sym32(n: Option<Sym32>) -> Option<u32> {
    match n {
        Some(Sym32::Const(v)) => Some(v),
        _ => None,
    }
}

fn is_mem_base_opt(n: Option<Sym32>) -> bool {
    match n {
        Some(Sym32::MemBase) => true,
        _ => false,
    }
}

fn try_self_op32(op: RvAluOp, lhs: u32) -> Option<Op32Plan> {
    match op {
        RvAluOp::Sub | RvAluOp::Xor | RvAluOp::Slt | RvAluOp::Sltu => Some(Op32Plan::Const(0)),
        RvAluOp::And | RvAluOp::Or => Some(Op32Plan::Existing(lhs)),
        _ => None,
    }
}

fn try_right_const_op32(op: RvAluOp, nl: u32, c: u32) -> Option<Op32Plan> {
    match op {
        RvAluOp::Add | RvAluOp::Xor => {
            if c == 0 {
                Some(Op32Plan::Existing(nl))
            } else {
                None
            }
        }
        RvAluOp::Sub => {
            if c == 0 {
                Some(Op32Plan::Existing(nl))
            } else {
                Some(Op32Plan::ReassocConst {
                    x: nl,
                    sum: 0u32.wrapping_sub(c),
                })
            }
        }
        RvAluOp::Or => {
            if c == 0 {
                Some(Op32Plan::Existing(nl))
            } else if c == 0xFFFF_FFFF {
                Some(Op32Plan::Const(0xFFFF_FFFF))
            } else {
                None
            }
        }
        RvAluOp::And => {
            if c == 0 {
                Some(Op32Plan::Const(0))
            } else if c == 0xFFFF_FFFF {
                Some(Op32Plan::Existing(nl))
            } else {
                None
            }
        }
        RvAluOp::Sll | RvAluOp::Srl | RvAluOp::Sra => {
            if (c & 31) == 0 {
                Some(Op32Plan::Existing(nl))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn try_left_zero_op32(op: RvAluOp) -> Option<Op32Plan> {
    match op {
        RvAluOp::Sll | RvAluOp::Srl | RvAluOp::Sra => Some(Op32Plan::Const(0)),
        _ => None,
    }
}

fn try_reassoc_add_op32(
    nodes: &[Sym32],
    nln: Option<Sym32>,
    nr: u32,
    nrn: Option<Sym32>,
) -> Option<Op32Plan> {
    match nln {
        Some(Sym32::Op {
            op: RvAluOp::Add,
            lhs: inner_l,
            rhs: inner_r,
        }) => {
            if is_mem_base_opt(get_node_slice(nodes, inner_l)) && !is_mem_base_opt(nrn) {
                Some(Op32Plan::ReassocMem {
                    mb: inner_l,
                    off: inner_r,
                    add: nr,
                })
            } else {
                match (is_const_sym32(get_node_slice(nodes, inner_r)), is_const_sym32(nrn)) {
                    (Some(c1), Some(c2)) => Some(Op32Plan::ReassocConst {
                        x: inner_l,
                        sum: c1.wrapping_add(c2),
                    }),
                    _ => None,
                }
            }
        }
        _ => None,
    }
}

fn plan_op32(nodes: &[Sym32], op: RvAluOp, lhs: u32, rhs: u32) -> Op32Plan {
    let ln = get_node_slice(nodes, lhs);
    let rn = get_node_slice(nodes, rhs);

    if let (Some(a), Some(b)) = (is_const_sym32(ln), is_const_sym32(rn)) {
        return Op32Plan::Const(eval_rv_alu(op, a, b));
    }

    if lhs == rhs {
        if let Some(p) = try_self_op32(op, lhs) {
            return p;
        }
    }

    let swap_mem = op == RvAluOp::Add && is_mem_base_opt(rn) && !is_mem_base_opt(ln);
    let swap_comm = is_comm_rv_alu(op) && is_const_sym32(ln).is_some() && is_const_sym32(rn).is_none();
    let do_swap = swap_mem || swap_comm;
    let nl = if do_swap { rhs } else { lhs };
    let nr = if do_swap { lhs } else { rhs };
    let nln = get_node_slice(nodes, nl);
    let nrn = get_node_slice(nodes, nr);

    if let Some(c) = is_const_sym32(nrn) {
        if let Some(p) = try_right_const_op32(op, nl, c) {
            return p;
        }
    }

    if opt_u32_eq(is_const_sym32(nln), 0) {
        if let Some(p) = try_left_zero_op32(op) {
            return p;
        }
    }

    if op == RvAluOp::Add {
        if let Some(p) = try_reassoc_add_op32(nodes, nln, nr, nrn) {
            return p;
        }
    }

    Op32Plan::Node {
        op,
        lhs: nl,
        rhs: nr,
    }
}

/// Canonical 32-bit symbolic constructor (handles constant folding, `mv` = `addi 0`,
/// `lui+addi`, `MemBase + off` reassociation, and immediate identities).
pub fn mk_op32(arena: &mut Sym32Arena, op: RvAluOp, lhs: u32, rhs: u32) -> u32 {
    match plan_op32(&arena.nodes, op, lhs, rhs) {
        Op32Plan::Existing(id) => id,
        Op32Plan::Const(c) => intern32(arena, Sym32::Const(c)),
        Op32Plan::ReassocMem { mb, off, add } => {
            let combined_off = mk_op32(arena, RvAluOp::Add, off, add);
            mk_op32(arena, RvAluOp::Add, mb, combined_off)
        }
        Op32Plan::ReassocConst { x, sum } => {
            let sc = intern32(arena, Sym32::Const(sum));
            mk_op32(arena, RvAluOp::Add, x, sc)
        }
        Op32Plan::Node { op, lhs, rhs } => intern32(arena, Sym32::Op { op, lhs, rhs }),
    }
}

fn c32(arena: &mut Sym32Arena, v: u32) -> u32 {
    intern32(arena, Sym32::Const(v))
}

fn mask_sym32(arena: &mut Sym32Arena, ty: IntTy, x: u32) -> u32 {
    match ty {
        IntTy::U8 | IntTy::I8 => {
            let m = c32(arena, 0xFF);
            mk_op32(arena, RvAluOp::And, x, m)
        }
        IntTy::U16 | IntTy::I16 => {
            let m = c32(arena, 0xFFFF);
            mk_op32(arena, RvAluOp::And, x, m)
        }
        _ => x,
    }
}

fn sext_sym32(arena: &mut Sym32Arena, ty: IntTy, x: u32) -> u32 {
    match ty {
        IntTy::U8 | IntTy::I8 => {
            let s24 = c32(arena, 24);
            let up = mk_op32(arena, RvAluOp::Sll, x, s24);
            mk_op32(arena, RvAluOp::Sra, up, s24)
        }
        IntTy::U16 | IntTy::I16 => {
            let s16 = c32(arena, 16);
            let up = mk_op32(arena, RvAluOp::Sll, x, s16);
            mk_op32(arena, RvAluOp::Sra, up, s16)
        }
        _ => x,
    }
}

fn shift_mask_sym32(arena: &mut Sym32Arena, ty: IntTy, b: u32) -> u32 {
    match ty {
        IntTy::U8 | IntTy::I8 => {
            let m = c32(arena, 7);
            mk_op32(arena, RvAluOp::And, b, m)
        }
        IntTy::U16 | IntTy::I16 => {
            let m = c32(arena, 15);
            mk_op32(arena, RvAluOp::And, b, m)
        }
        _ => b,
    }
}

/// Exact branchless 64-bit lowering of `BinOpV2` into canonical 32-bit `(lo, hi)` `Sym32` pairs.
fn lower_binop_sym64(
    arena: &mut Sym32Arena,
    op: BinOpV2,
    a_lo: u32,
    a_hi: u32,
    b_lo: u32,
    b_hi: u32,
) -> (u32, u32) {
    let zero = c32(arena, 0);
    let one = c32(arena, 1);
    match op {
        BinOpV2::Add => {
            let lo = mk_op32(arena, RvAluOp::Add, a_lo, b_lo);
            let carry = mk_op32(arena, RvAluOp::Sltu, lo, a_lo);
            let hi0 = mk_op32(arena, RvAluOp::Add, a_hi, b_hi);
            let hi = mk_op32(arena, RvAluOp::Add, hi0, carry);
            (lo, hi)
        }
        BinOpV2::Sub => {
            let borrow = mk_op32(arena, RvAluOp::Sltu, a_lo, b_lo);
            let lo = mk_op32(arena, RvAluOp::Sub, a_lo, b_lo);
            let hi0 = mk_op32(arena, RvAluOp::Sub, a_hi, b_hi);
            let hi = mk_op32(arena, RvAluOp::Sub, hi0, borrow);
            (lo, hi)
        }
        BinOpV2::And => (
            mk_op32(arena, RvAluOp::And, a_lo, b_lo),
            mk_op32(arena, RvAluOp::And, a_hi, b_hi),
        ),
        BinOpV2::Or => (
            mk_op32(arena, RvAluOp::Or, a_lo, b_lo),
            mk_op32(arena, RvAluOp::Or, a_hi, b_hi),
        ),
        BinOpV2::Xor => (
            mk_op32(arena, RvAluOp::Xor, a_lo, b_lo),
            mk_op32(arena, RvAluOp::Xor, a_hi, b_hi),
        ),
        BinOpV2::Shl => {
            let c26 = c32(arena, 26);
            let c31 = c32(arena, 31);
            let all1 = c32(arena, 0xFFFF_FFFF);
            let big0 = mk_op32(arena, RvAluOp::Sll, b_lo, c26);
            let big = mk_op32(arena, RvAluOp::Sra, big0, c31);
            let not_big = mk_op32(arena, RvAluOp::Xor, big, all1);
            let s5 = mk_op32(arena, RvAluOp::And, b_lo, c31);
            let inv_s5 = mk_op32(arena, RvAluOp::Xor, s5, c31);
            let lo_small = mk_op32(arena, RvAluOp::Sll, a_lo, s5);
            let hi_l = mk_op32(arena, RvAluOp::Sll, a_hi, s5);
            let lo_r1 = mk_op32(arena, RvAluOp::Srl, a_lo, one);
            let hi_r = mk_op32(arena, RvAluOp::Srl, lo_r1, inv_s5);
            let hi_small = mk_op32(arena, RvAluOp::Or, hi_l, hi_r);
            let res_lo = mk_op32(arena, RvAluOp::And, lo_small, not_big);
            let h1 = mk_op32(arena, RvAluOp::And, lo_small, big);
            let h2 = mk_op32(arena, RvAluOp::And, hi_small, not_big);
            let res_hi = mk_op32(arena, RvAluOp::Or, h1, h2);
            (res_lo, res_hi)
        }
        BinOpV2::ShrU => {
            let c26 = c32(arena, 26);
            let c31 = c32(arena, 31);
            let all1 = c32(arena, 0xFFFF_FFFF);
            let big0 = mk_op32(arena, RvAluOp::Sll, b_lo, c26);
            let big = mk_op32(arena, RvAluOp::Sra, big0, c31);
            let not_big = mk_op32(arena, RvAluOp::Xor, big, all1);
            let s5 = mk_op32(arena, RvAluOp::And, b_lo, c31);
            let inv_s5 = mk_op32(arena, RvAluOp::Xor, s5, c31);
            let hi_small = mk_op32(arena, RvAluOp::Srl, a_hi, s5);
            let lo_r = mk_op32(arena, RvAluOp::Srl, a_lo, s5);
            let hi_l1 = mk_op32(arena, RvAluOp::Sll, a_hi, one);
            let lo_l = mk_op32(arena, RvAluOp::Sll, hi_l1, inv_s5);
            let lo_small = mk_op32(arena, RvAluOp::Or, lo_r, lo_l);
            let res_hi = mk_op32(arena, RvAluOp::And, hi_small, not_big);
            let l1 = mk_op32(arena, RvAluOp::And, hi_small, big);
            let l2 = mk_op32(arena, RvAluOp::And, lo_small, not_big);
            let res_lo = mk_op32(arena, RvAluOp::Or, l1, l2);
            (res_lo, res_hi)
        }
        BinOpV2::ShrS => {
            let c26 = c32(arena, 26);
            let c31 = c32(arena, 31);
            let all1 = c32(arena, 0xFFFF_FFFF);
            let big0 = mk_op32(arena, RvAluOp::Sll, b_lo, c26);
            let big = mk_op32(arena, RvAluOp::Sra, big0, c31);
            let not_big = mk_op32(arena, RvAluOp::Xor, big, all1);
            let s5 = mk_op32(arena, RvAluOp::And, b_lo, c31);
            let inv_s5 = mk_op32(arena, RvAluOp::Xor, s5, c31);
            let sign = mk_op32(arena, RvAluOp::Sra, a_hi, c31);
            let hi_small = mk_op32(arena, RvAluOp::Sra, a_hi, s5);
            let lo_r = mk_op32(arena, RvAluOp::Srl, a_lo, s5);
            let hi_l1 = mk_op32(arena, RvAluOp::Sll, a_hi, one);
            let lo_l = mk_op32(arena, RvAluOp::Sll, hi_l1, inv_s5);
            let lo_small = mk_op32(arena, RvAluOp::Or, lo_r, lo_l);
            let h1 = mk_op32(arena, RvAluOp::And, sign, big);
            let h2 = mk_op32(arena, RvAluOp::And, hi_small, not_big);
            let res_hi = mk_op32(arena, RvAluOp::Or, h1, h2);
            let l1 = mk_op32(arena, RvAluOp::And, hi_small, big);
            let l2 = mk_op32(arena, RvAluOp::And, lo_small, not_big);
            let res_lo = mk_op32(arena, RvAluOp::Or, l1, l2);
            (res_lo, res_hi)
        }
        BinOpV2::Eq => {
            let xlo = mk_op32(arena, RvAluOp::Xor, a_lo, b_lo);
            let xhi = mk_op32(arena, RvAluOp::Xor, a_hi, b_hi);
            let diff = mk_op32(arena, RvAluOp::Or, xlo, xhi);
            (mk_op32(arena, RvAluOp::Sltu, diff, one), zero)
        }
        BinOpV2::Ne => {
            let xlo = mk_op32(arena, RvAluOp::Xor, a_lo, b_lo);
            let xhi = mk_op32(arena, RvAluOp::Xor, a_hi, b_hi);
            let diff = mk_op32(arena, RvAluOp::Or, xlo, xhi);
            (mk_op32(arena, RvAluOp::Sltu, zero, diff), zero)
        }
        BinOpV2::LtU => {
            let hi_lt = mk_op32(arena, RvAluOp::Sltu, a_hi, b_hi);
            let hi_xor = mk_op32(arena, RvAluOp::Xor, a_hi, b_hi);
            let hi_eq = mk_op32(arena, RvAluOp::Sltu, hi_xor, one);
            let lo_lt = mk_op32(arena, RvAluOp::Sltu, a_lo, b_lo);
            let tie = mk_op32(arena, RvAluOp::And, hi_eq, lo_lt);
            (mk_op32(arena, RvAluOp::Or, hi_lt, tie), zero)
        }
        BinOpV2::GtU => {
            let hi_lt = mk_op32(arena, RvAluOp::Sltu, b_hi, a_hi);
            let hi_xor = mk_op32(arena, RvAluOp::Xor, b_hi, a_hi);
            let hi_eq = mk_op32(arena, RvAluOp::Sltu, hi_xor, one);
            let lo_lt = mk_op32(arena, RvAluOp::Sltu, b_lo, a_lo);
            let tie = mk_op32(arena, RvAluOp::And, hi_eq, lo_lt);
            (mk_op32(arena, RvAluOp::Or, hi_lt, tie), zero)
        }
        BinOpV2::LeU => {
            let (gt, _) = lower_binop_sym64(arena, BinOpV2::GtU, a_lo, a_hi, b_lo, b_hi);
            (mk_op32(arena, RvAluOp::Xor, gt, one), zero)
        }
        BinOpV2::GeU => {
            let (lt, _) = lower_binop_sym64(arena, BinOpV2::LtU, a_lo, a_hi, b_lo, b_hi);
            (mk_op32(arena, RvAluOp::Xor, lt, one), zero)
        }
        BinOpV2::LtS => {
            let hi_lt = mk_op32(arena, RvAluOp::Slt, a_hi, b_hi);
            let hi_xor = mk_op32(arena, RvAluOp::Xor, a_hi, b_hi);
            let hi_eq = mk_op32(arena, RvAluOp::Sltu, hi_xor, one);
            let lo_lt = mk_op32(arena, RvAluOp::Sltu, a_lo, b_lo);
            let tie = mk_op32(arena, RvAluOp::And, hi_eq, lo_lt);
            (mk_op32(arena, RvAluOp::Or, hi_lt, tie), zero)
        }
        BinOpV2::GtS => {
            let hi_lt = mk_op32(arena, RvAluOp::Slt, b_hi, a_hi);
            let hi_xor = mk_op32(arena, RvAluOp::Xor, b_hi, a_hi);
            let hi_eq = mk_op32(arena, RvAluOp::Sltu, hi_xor, one);
            let lo_lt = mk_op32(arena, RvAluOp::Sltu, b_lo, a_lo);
            let tie = mk_op32(arena, RvAluOp::And, hi_eq, lo_lt);
            (mk_op32(arena, RvAluOp::Or, hi_lt, tie), zero)
        }
        BinOpV2::LeS => {
            let (gt, _) = lower_binop_sym64(arena, BinOpV2::GtS, a_lo, a_hi, b_lo, b_hi);
            (mk_op32(arena, RvAluOp::Xor, gt, one), zero)
        }
        BinOpV2::GeS => {
            let (lt, _) = lower_binop_sym64(arena, BinOpV2::LtS, a_lo, a_hi, b_lo, b_hi);
            (mk_op32(arena, RvAluOp::Xor, lt, one), zero)
        }
    }
}

/// Lower any `MiniIR v2` binary op (at any of the 8 integer types) into `(lo, hi)` `Sym32` IDs.
pub fn lower_binop_sym(
    arena: &mut Sym32Arena,
    op: BinOpV2,
    op_ty: IntTy,
    a_lo: u32,
    a_hi: u32,
    b_lo: u32,
    b_hi: u32,
) -> (u32, u32) {
    if op_ty.is_64() {
        return lower_binop_sym64(arena, op, a_lo, a_hi, b_lo, b_hi);
    }
    let zero = c32(arena, 0);
    let one = c32(arena, 1);
    let res = match op {
        BinOpV2::Add => {
            let s = mk_op32(arena, RvAluOp::Add, a_lo, b_lo);
            mask_sym32(arena, op_ty, s)
        }
        BinOpV2::Sub => {
            let s = mk_op32(arena, RvAluOp::Sub, a_lo, b_lo);
            mask_sym32(arena, op_ty, s)
        }
        BinOpV2::And => mk_op32(arena, RvAluOp::And, a_lo, b_lo),
        BinOpV2::Or => mk_op32(arena, RvAluOp::Or, a_lo, b_lo),
        BinOpV2::Xor => mk_op32(arena, RvAluOp::Xor, a_lo, b_lo),
        BinOpV2::Shl => {
            let sh = shift_mask_sym32(arena, op_ty, b_lo);
            let s = mk_op32(arena, RvAluOp::Sll, a_lo, sh);
            mask_sym32(arena, op_ty, s)
        }
        BinOpV2::ShrU => {
            let sh = shift_mask_sym32(arena, op_ty, b_lo);
            mk_op32(arena, RvAluOp::Srl, a_lo, sh)
        }
        BinOpV2::ShrS => {
            let sa = sext_sym32(arena, op_ty, a_lo);
            let sh = shift_mask_sym32(arena, op_ty, b_lo);
            let s = mk_op32(arena, RvAluOp::Sra, sa, sh);
            mask_sym32(arena, op_ty, s)
        }
        BinOpV2::Eq => {
            let x = mk_op32(arena, RvAluOp::Xor, a_lo, b_lo);
            mk_op32(arena, RvAluOp::Sltu, x, one)
        }
        BinOpV2::Ne => {
            let x = mk_op32(arena, RvAluOp::Xor, a_lo, b_lo);
            mk_op32(arena, RvAluOp::Sltu, zero, x)
        }
        BinOpV2::LtU => mk_op32(arena, RvAluOp::Sltu, a_lo, b_lo),
        BinOpV2::GtU => mk_op32(arena, RvAluOp::Sltu, b_lo, a_lo),
        BinOpV2::LeU => {
            let gt = mk_op32(arena, RvAluOp::Sltu, b_lo, a_lo);
            mk_op32(arena, RvAluOp::Xor, gt, one)
        }
        BinOpV2::GeU => {
            let lt = mk_op32(arena, RvAluOp::Sltu, a_lo, b_lo);
            mk_op32(arena, RvAluOp::Xor, lt, one)
        }
        BinOpV2::LtS => {
            let sa = sext_sym32(arena, op_ty, a_lo);
            let sb = sext_sym32(arena, op_ty, b_lo);
            mk_op32(arena, RvAluOp::Slt, sa, sb)
        }
        BinOpV2::GtS => {
            let sa = sext_sym32(arena, op_ty, a_lo);
            let sb = sext_sym32(arena, op_ty, b_lo);
            mk_op32(arena, RvAluOp::Slt, sb, sa)
        }
        BinOpV2::LeS => {
            let sa = sext_sym32(arena, op_ty, a_lo);
            let sb = sext_sym32(arena, op_ty, b_lo);
            let gt = mk_op32(arena, RvAluOp::Slt, sb, sa);
            mk_op32(arena, RvAluOp::Xor, gt, one)
        }
        BinOpV2::GeS => {
            let sa = sext_sym32(arena, op_ty, a_lo);
            let sb = sext_sym32(arena, op_ty, b_lo);
            let lt = mk_op32(arena, RvAluOp::Slt, sa, sb);
            mk_op32(arena, RvAluOp::Xor, lt, one)
        }
    };
    (res, zero)
}

fn choose_u32(cond: bool, a: u32, b: u32) -> u32 {
    if cond {
        a
    } else {
        b
    }
}

/// Lower any `MiniIR v2` cast into `(lo, hi)` `Sym32` IDs.
pub fn lower_cast_sym(
    arena: &mut Sym32Arena,
    op: CastOp,
    src_ty: IntTy,
    dst_ty: IntTy,
    s_lo: u32,
    s_hi: u32,
) -> (u32, u32) {
    let zero = c32(arena, 0);
    match op {
        CastOp::ZExt => (s_lo, zero),
        CastOp::SExt => {
            let s32 = sext_sym32(arena, src_ty, s_lo);
            if dst_ty.is_64() {
                let c31 = c32(arena, 31);
                let hi = mk_op32(arena, RvAluOp::Sra, s32, c31);
                (s32, hi)
            } else {
                (mask_sym32(arena, dst_ty, s32), zero)
            }
        }
        CastOp::Trunc => (mask_sym32(arena, dst_ty, s_lo), zero),
        CastOp::Bitcast => {
            if dst_ty.is_64() {
                (s_lo, s_hi)
            } else {
                (s_lo, zero)
            }
        }
    }
}

/// Flattened 32-bit IR-side symbolic summary of a `BlockV2`.
struct IrBlockSym {
    effects: Vec<MachEffect>,
    /// For `Return`: `(ret_lo, ret_hi)`.
    ret_pair: (u32, u32),
    /// For `Jump` / `BrIf`: flattened `(lo, hi)` pairs for then/jump edge and else edge.
    edge1_pairs: Vec<(u32, u32)>,
    edge2_pairs: Vec<(u32, u32)>,
    /// For `BrIf`: 32-bit value that is nonzero iff `cond != 0`.
    cond_sym: u32,
}

fn bind_ir_block_params_at(
    arena: &mut Sym32Arena,
    f: &FunctionV2,
    params: &[u32],
    i: usize,
    val_lo: &mut [u32],
    val_hi: &mut [u32],
    val_def: &mut [bool],
) -> bool {
    if i >= params.len() {
        true
    } else {
        let p = params[i] as usize;
        if p >= f.value_types.len() || p >= val_lo.len() || p >= val_hi.len() || p >= val_def.len()
        {
            false
        } else {
            let lo = intern32(arena, Sym32::ParamLo(i as u32));
            let hi = if f.value_types[p].is_64() {
                intern32(arena, Sym32::ParamHi(i as u32))
            } else {
                c32(arena, 0)
            };
            val_lo[p] = lo;
            val_hi[p] = hi;
            val_def[p] = true;
            bind_ir_block_params_at(arena, f, params, i + 1, val_lo, val_hi, val_def)
        }
    }
}

fn flatten_call_args_at(
    f: &FunctionV2,
    val_lo: &[u32],
    val_hi: &[u32],
    val_def: &[bool],
    args: &[u32],
    i: usize,
    mut out: Vec<u32>,
) -> Option<Vec<u32>> {
    if i >= args.len() {
        Some(out)
    } else {
        let a = args[i] as usize;
        if a >= f.value_types.len() || a >= val_lo.len() || a >= val_hi.len() || !val_def[a] {
            None
        } else {
            out.push(val_lo[a]);
            if f.value_types[a].is_64() {
                out.push(val_hi[a]);
            }
            flatten_call_args_at(f, val_lo, val_hi, val_def, args, i + 1, out)
        }
    }
}

fn gather_edge_pairs_at(
    val_lo: &[u32],
    val_hi: &[u32],
    val_def: &[bool],
    args: &[u32],
    i: usize,
    mut out: Vec<(u32, u32)>,
) -> Option<Vec<(u32, u32)>> {
    if i >= args.len() {
        Some(out)
    } else {
        let a = args[i] as usize;
        if a >= val_lo.len() || a >= val_hi.len() || !val_def[a] {
            None
        } else {
            out.push((val_lo[a], val_hi[a]));
            gather_edge_pairs_at(val_lo, val_hi, val_def, args, i + 1, out)
        }
    }
}

struct IrLowerState {
    val_lo: Vec<u32>,
    val_hi: Vec<u32>,
    val_def: Vec<bool>,
    effects: Vec<MachEffect>,
}

fn ir_lower_load(
    arena: &mut Sym32Arena,
    width: MemWidth,
    signed: bool,
    dst_ty: IntTy,
    addr_sym: u32,
    effects: &mut Vec<MachEffect>,
) -> (u32, u32) {
    let zero = c32(arena, 0);
    match width {
        MemWidth::Byte => {
            if signed && dst_ty.bit_width() > 8 {
                let k = effects.len() as u32;
                effects.push(MachEffect::Load32 {
                    width: MemWidth::Byte,
                    signed: true,
                    addr: addr_sym,
                });
                let raw = intern32(arena, Sym32::EffLo(k));
                if dst_ty.is_64() {
                    let c31 = c32(arena, 31);
                    (raw, mk_op32(arena, RvAluOp::Sra, raw, c31))
                } else {
                    (mask_sym32(arena, dst_ty, raw), zero)
                }
            } else {
                let k = effects.len() as u32;
                effects.push(MachEffect::Load32 {
                    width: MemWidth::Byte,
                    signed: false,
                    addr: addr_sym,
                });
                (intern32(arena, Sym32::EffLo(k)), zero)
            }
        }
        MemWidth::Half => {
            if signed && dst_ty.bit_width() > 16 {
                let k = effects.len() as u32;
                effects.push(MachEffect::Load32 {
                    width: MemWidth::Half,
                    signed: true,
                    addr: addr_sym,
                });
                let raw = intern32(arena, Sym32::EffLo(k));
                if dst_ty.is_64() {
                    let c31 = c32(arena, 31);
                    (raw, mk_op32(arena, RvAluOp::Sra, raw, c31))
                } else {
                    (raw, zero)
                }
            } else {
                let k = effects.len() as u32;
                effects.push(MachEffect::Load32 {
                    width: MemWidth::Half,
                    signed: false,
                    addr: addr_sym,
                });
                (intern32(arena, Sym32::EffLo(k)), zero)
            }
        }
        MemWidth::Word => {
            let k = effects.len() as u32;
            effects.push(MachEffect::Load32 {
                width: MemWidth::Word,
                signed: false,
                addr: addr_sym,
            });
            let raw = intern32(arena, Sym32::EffLo(k));
            if signed && dst_ty.is_64() {
                let c31 = c32(arena, 31);
                (raw, mk_op32(arena, RvAluOp::Sra, raw, c31))
            } else {
                (raw, zero)
            }
        }
        MemWidth::DWord => {
            let k0 = effects.len() as u32;
            effects.push(MachEffect::Load32 {
                width: MemWidth::Word,
                signed: false,
                addr: addr_sym,
            });
            let c4 = c32(arena, 4);
            let addr_hi = mk_op32(arena, RvAluOp::Add, addr_sym, c4);
            let k1 = effects.len() as u32;
            effects.push(MachEffect::Load32 {
                width: MemWidth::Word,
                signed: false,
                addr: addr_hi,
            });
            (
                intern32(arena, Sym32::EffLo(k0)),
                intern32(arena, Sym32::EffLo(k1)),
            )
        }
    }
}

fn ir_lower_one_instr(
    arena: &mut Sym32Arena,
    m: &ModuleV2,
    f: &FunctionV2,
    instr: &InstrV2,
    st: &mut IrLowerState,
) -> bool {
    let zero = c32(arena, 0);
    match instr {
        InstrV2::Const { dst, ty, val } => {
            let d = *dst as usize;
            if d >= st.val_lo.len() || d >= st.val_hi.len() || d >= st.val_def.len() {
                false
            } else {
                let masked = magnetite_ir_v2::mask_val(*ty, *val);
                let lo = c32(arena, masked as u32);
                let hi_val = c32(arena, (masked >> 32) as u32);
                let hi = if ty.is_64() { hi_val } else { zero };
                st.val_lo[d] = lo;
                st.val_hi[d] = hi;
                st.val_def[d] = true;
                true
            }
        }
        InstrV2::Copy { dst, src } => {
            let d = *dst as usize;
            let s = *src as usize;
            if d >= st.val_lo.len()
                || s >= st.val_lo.len()
                || d >= st.val_hi.len()
                || s >= st.val_hi.len()
                || d >= st.val_def.len()
                || s >= st.val_def.len()
                || !st.val_def[s]
            {
                false
            } else {
                st.val_lo[d] = st.val_lo[s];
                st.val_hi[d] = st.val_hi[s];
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
            if d >= st.val_lo.len()
                || l >= st.val_lo.len()
                || r >= st.val_lo.len()
                || d >= st.val_hi.len()
                || l >= st.val_hi.len()
                || r >= st.val_hi.len()
                || d >= st.val_def.len()
                || l >= st.val_def.len()
                || r >= st.val_def.len()
                || !st.val_def[l]
                || !st.val_def[r]
            {
                false
            } else {
                let (lo, hi) = lower_binop_sym(
                    arena,
                    *op,
                    *op_ty,
                    st.val_lo[l],
                    st.val_hi[l],
                    st.val_lo[r],
                    st.val_hi[r],
                );
                st.val_lo[d] = lo;
                st.val_hi[d] = hi;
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
            if d >= st.val_lo.len()
                || s >= st.val_lo.len()
                || d >= st.val_hi.len()
                || s >= st.val_hi.len()
                || d >= st.val_def.len()
                || s >= st.val_def.len()
                || !st.val_def[s]
            {
                false
            } else {
                let (lo, hi) =
                    lower_cast_sym(arena, *op, *src_ty, *dst_ty, st.val_lo[s], st.val_hi[s]);
                st.val_lo[d] = lo;
                st.val_hi[d] = hi;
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
            if d >= st.val_lo.len()
                || a >= st.val_lo.len()
                || d >= st.val_hi.len()
                || d >= st.val_def.len()
                || a >= st.val_def.len()
                || !st.val_def[a]
            {
                false
            } else {
                let addr_sym = st.val_lo[a];
                let (lo, hi) =
                    ir_lower_load(arena, *width, *signed, *dst_ty, addr_sym, &mut st.effects);
                st.val_lo[d] = lo;
                st.val_hi[d] = hi;
                st.val_def[d] = true;
                true
            }
        }
        InstrV2::Store { width, addr, val } => {
            let a = *addr as usize;
            let v = *val as usize;
            if a >= st.val_lo.len()
                || v >= st.val_lo.len()
                || v >= st.val_hi.len()
                || a >= st.val_def.len()
                || v >= st.val_def.len()
                || !st.val_def[a]
                || !st.val_def[v]
            {
                false
            } else {
                let addr_sym = st.val_lo[a];
                match width {
                    MemWidth::Byte | MemWidth::Half | MemWidth::Word => {
                        st.effects.push(MachEffect::Store32 {
                            width: *width,
                            addr: addr_sym,
                            val: st.val_lo[v],
                        });
                    }
                    MemWidth::DWord => {
                        st.effects.push(MachEffect::Store32 {
                            width: MemWidth::Word,
                            addr: addr_sym,
                            val: st.val_lo[v],
                        });
                        let c4 = c32(arena, 4);
                        let addr_hi = mk_op32(arena, RvAluOp::Add, addr_sym, c4);
                        st.effects.push(MachEffect::Store32 {
                            width: MemWidth::Word,
                            addr: addr_hi,
                            val: st.val_hi[v],
                        });
                    }
                }
                true
            }
        }
        InstrV2::Call { dst, callee, args } => {
            let d = *dst as usize;
            let c = *callee as usize;
            if d >= st.val_lo.len()
                || d >= st.val_hi.len()
                || d >= st.val_def.len()
                || c >= m.functions.len()
            {
                false
            } else {
                match flatten_call_args_at(
                    f,
                    &st.val_lo,
                    &st.val_hi,
                    &st.val_def,
                    args,
                    0,
                    Vec::new(),
                ) {
                    Some(flat_args) => {
                        let k = st.effects.len() as u32;
                        st.effects.push(MachEffect::Call {
                            callee: *callee,
                            args: flat_args,
                        });
                        let eff_lo = intern32(arena, Sym32::EffLo(k));
                        let eff_hi = intern32(arena, Sym32::EffHi(k));
                        st.val_lo[d] = eff_lo;
                        st.val_hi[d] = if m.functions[c].ret_ty.is_64() {
                            eff_hi
                        } else {
                            zero
                        };
                        st.val_def[d] = true;
                        true
                    }
                    None => false,
                }
            }
        }
    }
}

fn ir_lower_instrs_at(
    arena: &mut Sym32Arena,
    m: &ModuleV2,
    f: &FunctionV2,
    instrs: &[InstrV2],
    i: usize,
    st: &mut IrLowerState,
) -> bool {
    if i >= instrs.len() {
        true
    } else if !ir_lower_one_instr(arena, m, f, &instrs[i], st) {
        false
    } else {
        ir_lower_instrs_at(arena, m, f, instrs, i + 1, st)
    }
}

fn lower_ir_block_sym(
    arena: &mut Sym32Arena,
    m: &ModuleV2,
    f: &FunctionV2,
    block: &BlockV2,
) -> Option<IrBlockSym> {
    let n = f.value_types.len();
    let mut st = IrLowerState {
        val_lo: vec![0u32; n],
        val_hi: vec![0u32; n],
        val_def: vec![false; n],
        effects: Vec::new(),
    };
    if !bind_ir_block_params_at(
        arena,
        f,
        &block.params,
        0,
        &mut st.val_lo,
        &mut st.val_hi,
        &mut st.val_def,
    ) {
        return None;
    }
    if !ir_lower_instrs_at(arena, m, f, &block.instrs, 0, &mut st) {
        return None;
    }
    let zero = c32(arena, 0);
    match &block.term {
        TermV2::Trap => Some(IrBlockSym {
            effects: st.effects,
            ret_pair: (zero, zero),
            edge1_pairs: Vec::new(),
            edge2_pairs: Vec::new(),
            cond_sym: zero,
        }),
        TermV2::Return { val } => {
            let v = *val as usize;
            if v >= n || !st.val_def[v] {
                return None;
            }
            Some(IrBlockSym {
                effects: st.effects,
                ret_pair: (st.val_lo[v], st.val_hi[v]),
                edge1_pairs: Vec::new(),
                edge2_pairs: Vec::new(),
                cond_sym: zero,
            })
        }
        TermV2::Jump { args, .. } => {
            let e1 = match gather_edge_pairs_at(
                &st.val_lo,
                &st.val_hi,
                &st.val_def,
                args,
                0,
                Vec::new(),
            ) {
                Some(v) => v,
                None => return None,
            };
            Some(IrBlockSym {
                effects: st.effects,
                ret_pair: (zero, zero),
                edge1_pairs: e1,
                edge2_pairs: Vec::new(),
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
            if c >= n || !st.val_def[c] {
                return None;
            }
            let c_lo = st.val_lo[c];
            let c_hi = st.val_hi[c];
            let or64 = mk_op32(arena, RvAluOp::Or, c_lo, c_hi);
            let cond_sym = choose_u32(f.value_types[c].is_64(), or64, c_lo);
            let e1 = match gather_edge_pairs_at(
                &st.val_lo,
                &st.val_hi,
                &st.val_def,
                then_args,
                0,
                Vec::new(),
            ) {
                Some(v) => v,
                None => return None,
            };
            let e2 = match gather_edge_pairs_at(
                &st.val_lo,
                &st.val_hi,
                &st.val_def,
                else_args,
                0,
                Vec::new(),
            ) {
                Some(v) => v,
                None => return None,
            };
            Some(IrBlockSym {
                effects: st.effects,
                ret_pair: (zero, zero),
                edge1_pairs: e1,
                edge2_pairs: e2,
                cond_sym,
            })
        }
    }
}

/// Abstract symbolic RV32I machine state for straight-line block verification.
/// Each entry holds either a valid `Sym32Arena` node index or `NO_SYM` (`0xFFFF_FFFF`).
struct SymMachState {
    regs: Vec<u32>,
    spills: Vec<u32>,
    effects: Vec<MachEffect>,
}

fn reg_in_list_at(list: &[u8], r: u8, i: usize) -> bool {
    if i >= list.len() {
        false
    } else if list[i] == r {
        true
    } else {
        reg_in_list_at(list, r, i + 1)
    }
}

fn check_saved_regs_valid_at(saved_regs: &[u8], i: usize) -> bool {
    if i >= saved_regs.len() {
        true
    } else {
        let r = saved_regs[i];
        if !is_callee_saved_reg(r) || reg_in_list_at(saved_regs, r, i + 1) {
            false
        } else {
            check_saved_regs_valid_at(saved_regs, i + 1)
        }
    }
}

/// Check whether writing physical register `rd` is permitted inside a function body.
fn reg_writable(rd: u8, saved_regs: &[u8], has_mem: bool, allow_s11: bool) -> bool {
    if rd == REG_ZERO {
        return true;
    }
    if rd >= 32 || rd == REG_SP || rd == REG_RA || rd == REG_GP || rd == REG_TP {
        return false;
    }
    if has_mem && rd == REG_S11 && !allow_s11 {
        return false;
    }
    if is_callee_saved_reg(rd) {
        reg_in_list_at(saved_regs, rd, 0)
    } else {
        true
    }
}

fn read_sym_reg(arena: &mut Sym32Arena, st: &SymMachState, r: u8) -> Option<u32> {
    if r == REG_ZERO {
        Some(c32(arena, 0))
    } else if (r as usize) >= st.regs.len() {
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
    if rd != REG_ZERO && (rd as usize) < st.regs.len() {
        st.regs[rd as usize] = v;
    }
}

fn clobber_caller_saved_at(regs: &mut [u32], r: usize) {
    if r >= regs.len() {
        return;
    }
    if is_caller_saved_reg(r as u8) {
        regs[r] = NO_SYM;
    }
    clobber_caller_saved_at(regs, r + 1);
}

/// Extract linear-memory offset `off` from an address expression `MemBase + off` (or `MemBase` -> `0`).
fn extract_mem_offset(arena: &mut Sym32Arena, addr_sym: u32) -> Option<u32> {
    let node = match get_sym32(arena, addr_sym) {
        Some(n) => n,
        None => return None,
    };
    match node {
        Sym32::MemBase => Some(c32(arena, 0)),
        Sym32::Op {
            op: RvAluOp::Add,
            lhs,
            rhs,
        } => {
            if matches!(get_sym32(arena, lhs), Some(Sym32::MemBase)) {
                Some(rhs)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn find_callee_by_entry_at(funcs: &[Rv32iFuncPlan], target_idx: u32, i: usize) -> Option<u32> {
    if i >= funcs.len() {
        None
    } else if funcs[i].entry_idx == target_idx {
        Some(i as u32)
    } else {
        find_callee_by_entry_at(funcs, target_idx, i + 1)
    }
}

fn func_arg_word_count_at(f: &FunctionV2, params: &[u32], i: usize, acc: u32) -> Option<u32> {
    if i >= params.len() {
        Some(acc)
    } else {
        let p = params[i] as usize;
        if p >= f.value_types.len() {
            None
        } else {
            let add = if f.value_types[p].is_64() { 2 } else { 1 };
            func_arg_word_count_at(f, params, i + 1, acc + add)
        }
    }
}

fn read_abi_call_args_at(
    arena: &mut Sym32Arena,
    st: &SymMachState,
    start_reg: u8,
    count: u32,
    k: u32,
    mut out: Vec<u32>,
) -> Option<Vec<u32>> {
    if k >= count {
        Some(out)
    } else {
        let reg = start_reg + (k as u8);
        let sym = match read_sym_reg(arena, st, reg) {
            Some(s) => s,
            None => return None,
        };
        out.push(sym);
        read_abi_call_args_at(arena, st, start_reg, count, k + 1, out)
    }
}

fn sym_step_rr(
    arena: &mut Sym32Arena,
    fplan: &Rv32iFuncPlan,
    has_mem: bool,
    allow_s11: bool,
    op: RvAluOp,
    rd: u8,
    rs1: u8,
    rs2: u8,
    st: &mut SymMachState,
) -> bool {
    if !reg_writable(rd, &fplan.saved_regs, has_mem, allow_s11) {
        return false;
    }
    let a = match read_sym_reg(arena, st, rs1) {
        Some(x) => x,
        None => return false,
    };
    let b = match read_sym_reg(arena, st, rs2) {
        Some(y) => y,
        None => return false,
    };
    let v = mk_op32(arena, op, a, b);
    write_sym_reg(st, rd, v);
    true
}

fn sym_step_ri(
    arena: &mut Sym32Arena,
    fplan: &Rv32iFuncPlan,
    has_mem: bool,
    allow_s11: bool,
    op: RvAluOp,
    rd: u8,
    rs1: u8,
    imm_val: u32,
    st: &mut SymMachState,
) -> bool {
    if !reg_writable(rd, &fplan.saved_regs, has_mem, allow_s11) {
        return false;
    }
    let a = match read_sym_reg(arena, st, rs1) {
        Some(x) => x,
        None => return false,
    };
    let imm = c32(arena, imm_val);
    let v = mk_op32(arena, op, a, imm);
    write_sym_reg(st, rd, v);
    true
}

fn sym_step_mem_load(
    arena: &mut Sym32Arena,
    fplan: &Rv32iFuncPlan,
    has_mem: bool,
    allow_effects: bool,
    allow_s11: bool,
    width: MemWidth,
    signed: bool,
    rd: u8,
    rs1: u8,
    imm12: u32,
    st: &mut SymMachState,
) -> bool {
    if !allow_effects || !has_mem || !reg_writable(rd, &fplan.saved_regs, has_mem, allow_s11) {
        return false;
    }
    let base = match read_sym_reg(arena, st, rs1) {
        Some(x) => x,
        None => return false,
    };
    let imm = c32(arena, sext12(imm12));
    let ea = mk_op32(arena, RvAluOp::Add, base, imm);
    let off = match extract_mem_offset(arena, ea) {
        Some(o) => o,
        None => return false,
    };
    let k = st.effects.len() as u32;
    st.effects.push(MachEffect::Load32 {
        width,
        signed,
        addr: off,
    });
    let v = intern32(arena, Sym32::EffLo(k));
    write_sym_reg(st, rd, v);
    true
}

fn sym_step_lw(
    arena: &mut Sym32Arena,
    fplan: &Rv32iFuncPlan,
    has_mem: bool,
    allow_effects: bool,
    allow_s11: bool,
    rd: u8,
    rs1: u8,
    imm12: u32,
    st: &mut SymMachState,
) -> bool {
    if !reg_writable(rd, &fplan.saved_regs, has_mem, allow_s11) {
        return false;
    }
    if rs1 == REG_SP {
        if imm12 >= 2048 || (imm12 % 4) != 0 {
            return false;
        }
        let slot = (imm12 / 4) as usize;
        if slot >= st.spills.len() {
            return false;
        }
        let v = st.spills[slot];
        if v == NO_SYM {
            false
        } else {
            write_sym_reg(st, rd, v);
            true
        }
    } else {
        sym_step_mem_load(
            arena,
            fplan,
            has_mem,
            allow_effects,
            allow_s11,
            MemWidth::Word,
            false,
            rd,
            rs1,
            imm12,
            st,
        )
    }
}

fn sym_step_mem_store(
    arena: &mut Sym32Arena,
    has_mem: bool,
    allow_effects: bool,
    width: MemWidth,
    rs1: u8,
    rs2: u8,
    imm12: u32,
    st: &mut SymMachState,
) -> bool {
    if !allow_effects || !has_mem {
        return false;
    }
    let base = match read_sym_reg(arena, st, rs1) {
        Some(x) => x,
        None => return false,
    };
    let val = match read_sym_reg(arena, st, rs2) {
        Some(x) => x,
        None => return false,
    };
    let imm = c32(arena, sext12(imm12));
    let ea = mk_op32(arena, RvAluOp::Add, base, imm);
    let off = match extract_mem_offset(arena, ea) {
        Some(o) => o,
        None => return false,
    };
    st.effects.push(MachEffect::Store32 {
        width,
        addr: off,
        val,
    });
    true
}

fn sym_step_sw(
    arena: &mut Sym32Arena,
    has_mem: bool,
    allow_effects: bool,
    rs1: u8,
    rs2: u8,
    imm12: u32,
    st: &mut SymMachState,
) -> bool {
    if rs1 == REG_SP {
        let val = match read_sym_reg(arena, st, rs2) {
            Some(x) => x,
            None => return false,
        };
        if imm12 >= 2048 || (imm12 % 4) != 0 {
            return false;
        }
        let slot = (imm12 / 4) as usize;
        if slot >= st.spills.len() {
            return false;
        }
        st.spills[slot] = val;
        true
    } else {
        sym_step_mem_store(
            arena,
            has_mem,
            allow_effects,
            MemWidth::Word,
            rs1,
            rs2,
            imm12,
            st,
        )
    }
}

fn is_opt_mem_base(arena: &Sym32Arena, opt_id: Option<u32>) -> bool {
    match opt_id {
        Some(id) => match get_sym32(arena, id) {
            Some(Sym32::MemBase) => true,
            _ => false,
        },
        None => false,
    }
}

fn check_edge_jump(
    prog: &[Rv32iInstr],
    start: usize,
    end: usize,
    target_start: usize,
) -> (usize, bool) {
    if end > start {
        let last = end - 1;
        match as_jal_zero_imm(prog[last]) {
            Some(imm21) => {
                let pc_b = (last as u32).wrapping_mul(4);
                let dst_b = pc_b.wrapping_add(sext21(imm21));
                (last, dst_b == (target_start as u32).wrapping_mul(4))
            }
            None => (end, end == target_start),
        }
    } else {
        (end, end == target_start)
    }
}

fn sym_step_call(
    arena: &mut Sym32Arena,
    m: &ModuleV2,
    plan: &Rv32iPlan,
    prog_len: usize,
    pc_idx: usize,
    rd: u8,
    imm21: u32,
    allow_effects: bool,
    st: &mut SymMachState,
) -> bool {
    let has_mem = m.mem_size > 0;
    if !allow_effects || rd != REG_RA {
        return false;
    }
    let pc_bytes = (pc_idx as u32).wrapping_mul(4);
    let target_bytes = pc_bytes.wrapping_add(sext21(imm21));
    if (target_bytes % 4) != 0 {
        return false;
    }
    let target_idx = target_bytes / 4;
    if (target_idx as usize) >= prog_len {
        return false;
    }
    let callee = match find_callee_by_entry_at(&plan.funcs, target_idx, 0) {
        Some(c) => c,
        None => return false,
    };
    let ci = callee as usize;
    if ci >= m.functions.len() || m.functions[ci].blocks.is_empty() {
        return false;
    }
    let callee_fn = &m.functions[ci];
    let arg_words = match func_arg_word_count_at(callee_fn, &callee_fn.blocks[0].params, 0, 0) {
        Some(n) => n,
        None => return false,
    };
    let a0_sym = read_sym_reg(arena, st, REG_A0);
    let a0_is_mem_base = is_opt_mem_base(arena, a0_sym);
    let start_reg = if has_mem {
        if !a0_is_mem_base || arg_words > 7 {
            return false;
        }
        REG_A1
    } else {
        if arg_words > 8 {
            return false;
        }
        REG_A0
    };
    let call_args = match read_abi_call_args_at(arena, st, start_reg, arg_words, 0, Vec::new()) {
        Some(v) => v,
        None => return false,
    };
    let k = st.effects.len() as u32;
    st.effects.push(MachEffect::Call {
        callee,
        args: call_args,
    });
    clobber_caller_saved_at(&mut st.regs, 0);
    let eff_lo = intern32(arena, Sym32::EffLo(k));
    let eff_hi = intern32(arena, Sym32::EffHi(k));
    st.regs[REG_A0 as usize] = eff_lo;
    st.regs[REG_A1 as usize] = choose_u32(callee_fn.ret_ty.is_64(), eff_hi, NO_SYM);
    true
}

/// Symbolically step one decoded RV32I instruction inside a basic block / prologue / edge stub.
fn sym_step_instr(
    arena: &mut Sym32Arena,
    m: &ModuleV2,
    plan: &Rv32iPlan,
    fplan: &Rv32iFuncPlan,
    prog_len: usize,
    pc_idx: usize,
    instr: Rv32iInstr,
    allow_effects: bool,
    allow_s11: bool,
    st: &mut SymMachState,
) -> bool {
    let has_mem = m.mem_size > 0;
    match instr {
        Rv32iInstr::Add { rd, rs1, rs2 } => {
            sym_step_rr(arena, fplan, has_mem, allow_s11, RvAluOp::Add, rd, rs1, rs2, st)
        }
        Rv32iInstr::Sub { rd, rs1, rs2 } => {
            sym_step_rr(arena, fplan, has_mem, allow_s11, RvAluOp::Sub, rd, rs1, rs2, st)
        }
        Rv32iInstr::Sll { rd, rs1, rs2 } => {
            sym_step_rr(arena, fplan, has_mem, allow_s11, RvAluOp::Sll, rd, rs1, rs2, st)
        }
        Rv32iInstr::Slt { rd, rs1, rs2 } => {
            sym_step_rr(arena, fplan, has_mem, allow_s11, RvAluOp::Slt, rd, rs1, rs2, st)
        }
        Rv32iInstr::Sltu { rd, rs1, rs2 } => {
            sym_step_rr(arena, fplan, has_mem, allow_s11, RvAluOp::Sltu, rd, rs1, rs2, st)
        }
        Rv32iInstr::Xor { rd, rs1, rs2 } => {
            sym_step_rr(arena, fplan, has_mem, allow_s11, RvAluOp::Xor, rd, rs1, rs2, st)
        }
        Rv32iInstr::Srl { rd, rs1, rs2 } => {
            sym_step_rr(arena, fplan, has_mem, allow_s11, RvAluOp::Srl, rd, rs1, rs2, st)
        }
        Rv32iInstr::Sra { rd, rs1, rs2 } => {
            sym_step_rr(arena, fplan, has_mem, allow_s11, RvAluOp::Sra, rd, rs1, rs2, st)
        }
        Rv32iInstr::Or { rd, rs1, rs2 } => {
            sym_step_rr(arena, fplan, has_mem, allow_s11, RvAluOp::Or, rd, rs1, rs2, st)
        }
        Rv32iInstr::And { rd, rs1, rs2 } => {
            sym_step_rr(arena, fplan, has_mem, allow_s11, RvAluOp::And, rd, rs1, rs2, st)
        }
        Rv32iInstr::Addi { rd, rs1, imm12 } => {
            sym_step_ri(arena, fplan, has_mem, allow_s11, RvAluOp::Add, rd, rs1, sext12(imm12), st)
        }
        Rv32iInstr::Slti { rd, rs1, imm12 } => {
            sym_step_ri(arena, fplan, has_mem, allow_s11, RvAluOp::Slt, rd, rs1, sext12(imm12), st)
        }
        Rv32iInstr::Sltiu { rd, rs1, imm12 } => {
            sym_step_ri(arena, fplan, has_mem, allow_s11, RvAluOp::Sltu, rd, rs1, sext12(imm12), st)
        }
        Rv32iInstr::Xori { rd, rs1, imm12 } => {
            sym_step_ri(arena, fplan, has_mem, allow_s11, RvAluOp::Xor, rd, rs1, sext12(imm12), st)
        }
        Rv32iInstr::Ori { rd, rs1, imm12 } => {
            sym_step_ri(arena, fplan, has_mem, allow_s11, RvAluOp::Or, rd, rs1, sext12(imm12), st)
        }
        Rv32iInstr::Andi { rd, rs1, imm12 } => {
            sym_step_ri(arena, fplan, has_mem, allow_s11, RvAluOp::And, rd, rs1, sext12(imm12), st)
        }
        Rv32iInstr::Slli { rd, rs1, shamt } => {
            sym_step_ri(arena, fplan, has_mem, allow_s11, RvAluOp::Sll, rd, rs1, (shamt as u32) & 31, st)
        }
        Rv32iInstr::Srli { rd, rs1, shamt } => {
            sym_step_ri(arena, fplan, has_mem, allow_s11, RvAluOp::Srl, rd, rs1, (shamt as u32) & 31, st)
        }
        Rv32iInstr::Srai { rd, rs1, shamt } => {
            sym_step_ri(arena, fplan, has_mem, allow_s11, RvAluOp::Sra, rd, rs1, (shamt as u32) & 31, st)
        }
        Rv32iInstr::Lui { rd, imm_hi20 } => {
            if !reg_writable(rd, &fplan.saved_regs, has_mem, allow_s11) {
                false
            } else {
                let v = c32(arena, imm_hi20 & 0xFFFF_F000);
                write_sym_reg(st, rd, v);
                true
            }
        }
        Rv32iInstr::Lw { rd, rs1, imm12 } => {
            sym_step_lw(arena, fplan, has_mem, allow_effects, allow_s11, rd, rs1, imm12, st)
        }
        Rv32iInstr::Lb { rd, rs1, imm12 } => sym_step_mem_load(
            arena, fplan, has_mem, allow_effects, allow_s11, MemWidth::Byte, true, rd, rs1, imm12, st,
        ),
        Rv32iInstr::Lbu { rd, rs1, imm12 } => sym_step_mem_load(
            arena, fplan, has_mem, allow_effects, allow_s11, MemWidth::Byte, false, rd, rs1, imm12, st,
        ),
        Rv32iInstr::Lh { rd, rs1, imm12 } => sym_step_mem_load(
            arena, fplan, has_mem, allow_effects, allow_s11, MemWidth::Half, true, rd, rs1, imm12, st,
        ),
        Rv32iInstr::Lhu { rd, rs1, imm12 } => sym_step_mem_load(
            arena, fplan, has_mem, allow_effects, allow_s11, MemWidth::Half, false, rd, rs1, imm12, st,
        ),
        Rv32iInstr::Sw { rs1, rs2, imm12 } => {
            sym_step_sw(arena, has_mem, allow_effects, rs1, rs2, imm12, st)
        }
        Rv32iInstr::Sb { rs1, rs2, imm12 } => {
            sym_step_mem_store(arena, has_mem, allow_effects, MemWidth::Byte, rs1, rs2, imm12, st)
        }
        Rv32iInstr::Sh { rs1, rs2, imm12 } => {
            sym_step_mem_store(arena, has_mem, allow_effects, MemWidth::Half, rs1, rs2, imm12, st)
        }
        Rv32iInstr::Jal { rd, imm21 } => {
            sym_step_call(arena, m, plan, prog_len, pc_idx, rd, imm21, allow_effects, st)
        }
        _ => false,
    }
}

fn sym_exec_range_at(
    arena: &mut Sym32Arena,
    m: &ModuleV2,
    plan: &Rv32iPlan,
    fplan: &Rv32iFuncPlan,
    prog: &[Rv32iInstr],
    cur: usize,
    end: usize,
    allow_effects: bool,
    allow_s11: bool,
    st: &mut SymMachState,
) -> bool {
    if cur >= end {
        true
    } else if cur >= prog.len() {
        false
    } else if !sym_step_instr(
        arena,
        m,
        plan,
        fplan,
        prog.len(),
        cur,
        prog[cur],
        allow_effects,
        allow_s11,
        st,
    ) {
        false
    } else {
        sym_exec_range_at(
            arena,
            m,
            plan,
            fplan,
            prog,
            cur + 1,
            end,
            allow_effects,
            allow_s11,
            st,
        )
    }
}

fn check_loc_valid(
    loc: ValLoc,
    ty: IntTy,
    fplan: &Rv32iFuncPlan,
    has_mem: bool,
) -> bool {
    match (loc, ty.is_64()) {
        (ValLoc::Reg32(r), false) => {
            r != REG_ZERO && reg_writable(r, &fplan.saved_regs, has_mem, false)
        }
        (ValLoc::Spill32(s), false) => s < fplan.spill_slots,
        (ValLoc::Reg64(rlo, rhi), true) => {
            rlo != REG_ZERO
                && rhi != REG_ZERO
                && rlo != rhi
                && reg_writable(rlo, &fplan.saved_regs, has_mem, false)
                && reg_writable(rhi, &fplan.saved_regs, has_mem, false)
        }
        (ValLoc::Spill64(s), true) => s + 1 < fplan.spill_slots,
        _ => false,
    }
}

fn init_param_locs_at(
    arena: &mut Sym32Arena,
    f: &FunctionV2,
    fplan: &Rv32iFuncPlan,
    params: &[u32],
    locs: &[ValLoc],
    has_mem: bool,
    i: usize,
    st: &mut SymMachState,
) -> bool {
    if i >= params.len() {
        true
    } else if i >= locs.len() {
        false
    } else {
        let p = params[i] as usize;
        if p >= f.value_types.len() {
            return false;
        }
        let ty = f.value_types[p];
        let loc = locs[i];
        if !check_loc_valid(loc, ty, fplan, has_mem) {
            return false;
        }
        let lo = intern32(arena, Sym32::ParamLo(i as u32));
        match loc {
            ValLoc::Reg32(r) => {
                if st.regs[r as usize] != NO_SYM {
                    return false; // Duplicate location assignment!
                }
                st.regs[r as usize] = lo;
            }
            ValLoc::Spill32(s) => {
                if st.spills[s as usize] != NO_SYM {
                    return false;
                }
                st.spills[s as usize] = lo;
            }
            ValLoc::Reg64(rlo, rhi) => {
                if st.regs[rlo as usize] != NO_SYM || st.regs[rhi as usize] != NO_SYM {
                    return false;
                }
                let hi = intern32(arena, Sym32::ParamHi(i as u32));
                st.regs[rlo as usize] = lo;
                st.regs[rhi as usize] = hi;
            }
            ValLoc::Spill64(s) => {
                if st.spills[s as usize] != NO_SYM || st.spills[(s + 1) as usize] != NO_SYM {
                    return false;
                }
                let hi = intern32(arena, Sym32::ParamHi(i as u32));
                st.spills[s as usize] = lo;
                st.spills[(s + 1) as usize] = hi;
            }
        }
        init_param_locs_at(arena, f, fplan, params, locs, has_mem, i + 1, st)
    }
}

fn check_locs_match_pairs_at(
    st: &SymMachState,
    locs: &[ValLoc],
    pairs: &[(u32, u32)],
    i: usize,
) -> bool {
    if i >= locs.len() {
        i == pairs.len()
    } else if i >= pairs.len() {
        false
    } else {
        let (elo, ehi) = pairs[i];
        let loc = locs[i];
        let ok = match loc {
            ValLoc::Reg32(r) => {
                (r as usize) < st.regs.len()
                    && st.regs[r as usize] != NO_SYM
                    && st.regs[r as usize] == elo
            }
            ValLoc::Spill32(s) => {
                (s as usize) < st.spills.len()
                    && st.spills[s as usize] != NO_SYM
                    && st.spills[s as usize] == elo
            }
            ValLoc::Reg64(rlo, rhi) => {
                (rlo as usize) < st.regs.len()
                    && (rhi as usize) < st.regs.len()
                    && st.regs[rlo as usize] != NO_SYM
                    && st.regs[rhi as usize] != NO_SYM
                    && st.regs[rlo as usize] == elo
                    && st.regs[rhi as usize] == ehi
            }
            ValLoc::Spill64(s) => {
                ((s + 1) as usize) < st.spills.len()
                    && st.spills[s as usize] != NO_SYM
                    && st.spills[(s + 1) as usize] != NO_SYM
                    && st.spills[s as usize] == elo
                    && st.spills[(s + 1) as usize] == ehi
            }
        };
        if !ok {
            false
        } else {
            check_locs_match_pairs_at(st, locs, pairs, i + 1)
        }
    }
}

/// Validate a jump/fallthrough edge slice `[slice_start .. slice_end)` transitioning to `target`.
fn validate_edge_slice(
    arena: &mut Sym32Arena,
    m: &ModuleV2,
    plan: &Rv32iPlan,
    fplan: &Rv32iFuncPlan,
    prog: &[Rv32iInstr],
    slice_start: usize,
    slice_end: usize,
    target: u32,
    expected_pairs: &[(u32, u32)],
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
    if !sym_exec_range_at(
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
    arena.nodes.len() < (NO_SYM as usize)
        && check_locs_match_pairs_at(&st, target_locs, expected_pairs, 0)
}

fn check_prologue_saves_at(
    prog: &[Rv32iInstr],
    saved_regs: &[u8],
    frame_bytes: u32,
    base_idx: usize,
    k: usize,
) -> bool {
    if k >= saved_regs.len() {
        true
    } else if base_idx + k >= prog.len() {
        false
    } else {
        let off = frame_bytes - 8 - (k as u32) * 4;
        if encode_instr(prog[base_idx + k])
            != encode_instr(Rv32iInstr::Sw {
                rs1: REG_SP,
                rs2: saved_regs[k],
                imm12: off,
            })
        {
            false
        } else {
            check_prologue_saves_at(prog, saved_regs, frame_bytes, base_idx, k + 1)
        }
    }
}

fn check_epilogue_restores_at(
    prog: &[Rv32iInstr],
    saved_regs: &[u8],
    frame_bytes: u32,
    base_idx: usize,
    k: usize,
) -> bool {
    if k >= saved_regs.len() {
        true
    } else if base_idx + k >= prog.len() {
        false
    } else {
        let off = frame_bytes - 8 - (k as u32) * 4;
        if encode_instr(prog[base_idx + k])
            != encode_instr(Rv32iInstr::Lw {
                rd: saved_regs[k],
                rs1: REG_SP,
                imm12: off,
            })
        {
            false
        } else {
            check_epilogue_restores_at(prog, saved_regs, frame_bytes, base_idx, k + 1)
        }
    }
}

fn init_abi_entry_params_at(
    arena: &mut Sym32Arena,
    f: &FunctionV2,
    params: &[u32],
    i: usize,
    cur_reg: u8,
    st: &mut SymMachState,
) -> bool {
    if i >= params.len() {
        true
    } else {
        let p = params[i] as usize;
        if p >= f.value_types.len() {
            return false;
        }
        let lo = intern32(arena, Sym32::ParamLo(i as u32));
        if f.value_types[p].is_64() {
            if cur_reg > 16 {
                return false; // Exceeds a0..a7
            }
            let hi = intern32(arena, Sym32::ParamHi(i as u32));
            st.regs[cur_reg as usize] = lo;
            st.regs[(cur_reg + 1) as usize] = hi;
            init_abi_entry_params_at(arena, f, params, i + 1, cur_reg + 2, st)
        } else {
            if cur_reg > 17 {
                return false;
            }
            st.regs[cur_reg as usize] = lo;
            init_abi_entry_params_at(arena, f, params, i + 1, cur_reg + 1, st)
        }
    }
}

fn gather_entry_param_pairs_at(
    arena: &mut Sym32Arena,
    f: &FunctionV2,
    params: &[u32],
    i: usize,
    mut out: Vec<(u32, u32)>,
) -> Option<Vec<(u32, u32)>> {
    if i >= params.len() {
        Some(out)
    } else {
        let p = params[i] as usize;
        if p >= f.value_types.len() {
            None
        } else {
            let lo = intern32(arena, Sym32::ParamLo(i as u32));
            let hi = if f.value_types[p].is_64() {
                intern32(arena, Sym32::ParamHi(i as u32))
            } else {
                c32(arena, 0)
            };
            out.push((lo, hi));
            gather_entry_param_pairs_at(arena, f, params, i + 1, out)
        }
    }
}

fn validate_func_prologue(
    m: &ModuleV2,
    plan: &Rv32iPlan,
    f: &FunctionV2,
    fplan: &Rv32iFuncPlan,
    prog: &[Rv32iInstr],
) -> bool {
    let has_mem = m.mem_size > 0;
    if fplan.frame_bytes < 16 || fplan.frame_bytes > 1024 || (fplan.frame_bytes % 16) != 0 {
        return false;
    }
    if !check_saved_regs_valid_at(&fplan.saved_regs, 0) {
        return false;
    }
    if has_mem && !reg_in_list_at(&fplan.saved_regs, REG_S11, 0) {
        return false;
    }
    let min_frame = (fplan.spill_slots + (fplan.saved_regs.len() as u32) + 1) * 4;
    if min_frame > fplan.frame_bytes {
        return false;
    }
    if fplan.blocks.len() != f.blocks.len()
        || fplan.blocks.is_empty()
        || f.blocks[0].params.len() >= (NO_SYM as usize)
    {
        return false;
    }
    let entry = fplan.entry_idx as usize;
    let b0_start = fplan.blocks[0].start_idx as usize;
    let fixed_pro_len = 2 + fplan.saved_regs.len();
    if entry + fixed_pro_len > b0_start || b0_start > prog.len() {
        return false;
    }
    let neg_frame_imm12 = (0u32.wrapping_sub(fplan.frame_bytes)) & 0xFFF;
    if encode_instr(prog[entry])
        != encode_instr(Rv32iInstr::Addi {
            rd: REG_SP,
            rs1: REG_SP,
            imm12: neg_frame_imm12,
        })
    {
        return false;
    }
    if encode_instr(prog[entry + 1])
        != encode_instr(Rv32iInstr::Sw {
            rs1: REG_SP,
            rs2: REG_RA,
            imm12: fplan.frame_bytes - 4,
        })
    {
        return false;
    }
    if !check_prologue_saves_at(
        prog,
        &fplan.saved_regs,
        fplan.frame_bytes,
        entry + 2,
        0,
    ) {
        return false;
    }

    // Symbolically validate ABI-param -> block[0].param_locs moves (and s11 <- a0 if mem_size > 0)
    let mut arena = Sym32Arena { nodes: Vec::new() };
    let mb_id = intern32(&mut arena, Sym32::MemBase);
    let mut st = SymMachState {
        regs: vec![NO_SYM; 32],
        spills: vec![NO_SYM; fplan.spill_slots as usize],
        effects: Vec::new(),
    };
    st.regs[REG_A0 as usize] = choose_u32(has_mem, mb_id, NO_SYM);
    let start_reg = if has_mem { REG_A1 } else { REG_A0 };
    if !init_abi_entry_params_at(&mut arena, f, &f.blocks[0].params, 0, start_reg, &mut st) {
        return false;
    }
    if !sym_exec_range_at(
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
    if has_mem && st.regs[REG_S11 as usize] != mb_id {
        return false;
    }
    let expected_pairs =
        match gather_entry_param_pairs_at(&mut arena, f, &f.blocks[0].params, 0, Vec::new()) {
            Some(p) => p,
            None => return false,
        };
    arena.nodes.len() < (NO_SYM as usize)
        && check_locs_match_pairs_at(&st, &fplan.blocks[0].param_locs, &expected_pairs, 0)
}

fn validate_single_rv32i_block(
    m: &ModuleV2,
    plan: &Rv32iPlan,
    f: &FunctionV2,
    fplan: &Rv32iFuncPlan,
    prog: &[Rv32iInstr],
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

    let mut arena = Sym32Arena { nodes: Vec::new() };
    let ir_sym = match lower_ir_block_sym(&mut arena, m, f, block) {
        Some(s) => s,
        None => return false,
    };
    if ir_sym.effects.len() >= (NO_SYM as usize) {
        return false;
    }

    let mb_id = intern32(&mut arena, Sym32::MemBase);
    let mut st = SymMachState {
        regs: vec![NO_SYM; 32],
        spills: vec![NO_SYM; fplan.spill_slots as usize],
        effects: Vec::new(),
    };
    st.regs[REG_S11 as usize] = choose_u32(has_mem, mb_id, NO_SYM);
    if !init_param_locs_at(
        &mut arena,
        f,
        fplan,
        &block.params,
        &bplan.param_locs,
        has_mem,
        0,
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
            if !sym_exec_range_at(
                &mut arena, m, plan, fplan, prog, start, trap_idx, true, false, &mut st,
            ) {
                return false;
            }
            if !mach_effects_eq(&st.effects, &ir_sym.effects) {
                return false;
            }
            arena.nodes.len() < (NO_SYM as usize)
                && encode_instr(prog[trap_idx])
                    == encode_instr(Rv32iInstr::Jal {
                        rd: REG_ZERO,
                        imm21: 0,
                    })
        }
        TermV2::Return { .. } => {
            let ep_len = fplan.saved_regs.len() + 3;
            if end < start + ep_len {
                return false;
            }
            let ep_start = end - ep_len;
            if !sym_exec_range_at(
                &mut arena, m, plan, fplan, prog, start, ep_start, true, false, &mut st,
            ) {
                return false;
            }
            if !mach_effects_eq(&st.effects, &ir_sym.effects) {
                return false;
            }
            let (rlo, rhi) = ir_sym.ret_pair;
            if !opt_u32_eq(read_sym_reg(&mut arena, &st, REG_A0), rlo) {
                return false;
            }
            if f.ret_ty.is_64() && !opt_u32_eq(read_sym_reg(&mut arena, &st, REG_A1), rhi) {
                return false;
            }
            if !check_epilogue_restores_at(
                prog,
                &fplan.saved_regs,
                fplan.frame_bytes,
                ep_start,
                0,
            ) {
                return false;
            }
            let ra_idx = ep_start + fplan.saved_regs.len();
            if encode_instr(prog[ra_idx])
                != encode_instr(Rv32iInstr::Lw {
                    rd: REG_RA,
                    rs1: REG_SP,
                    imm12: fplan.frame_bytes - 4,
                })
            {
                return false;
            }
            if encode_instr(prog[ra_idx + 1])
                != encode_instr(Rv32iInstr::Addi {
                    rd: REG_SP,
                    rs1: REG_SP,
                    imm12: fplan.frame_bytes,
                })
            {
                return false;
            }
            arena.nodes.len() < (NO_SYM as usize)
                && encode_instr(prog[ra_idx + 2])
                    == encode_instr(Rv32iInstr::Jalr {
                        rd: REG_ZERO,
                        rs1: REG_RA,
                        imm12: 0,
                    })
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
            if !sym_exec_range_at(
                &mut arena, m, plan, fplan, prog, start, body_end, true, false, &mut st,
            ) {
                return false;
            }
            if !mach_effects_eq(&st.effects, &ir_sym.effects) {
                return false;
            }
            arena.nodes.len() < (NO_SYM as usize)
                && check_locs_match_pairs_at(&st, &fplan.blocks[ti].param_locs, &ir_sym.edge1_pairs, 0)
        }
        TermV2::BrIf {
            then_target,
            else_target,
            ..
        } => {
            let br_idx = bplan.br_idx as usize;
            let stub2 = bplan.else_stub_idx as usize;
            if br_idx < start || br_idx + 1 > stub2 || stub2 > end {
                return false;
            }
            if !sym_exec_range_at(
                &mut arena, m, plan, fplan, prog, start, br_idx, true, false, &mut st,
            ) {
                return false;
            }
            if !mach_effects_eq(&st.effects, &ir_sym.effects) {
                return false;
            }
            let br_pc_b = (br_idx as u32).wrapping_mul(4);
            let stub2_b = (stub2 as u32).wrapping_mul(4);
            let (is_bne, cond_reg, imm13) = match as_branch_zero(prog[br_idx]) {
                Some(info) => info,
                None => return false,
            };
            if !opt_u32_eq(read_sym_reg(&mut arena, &st, cond_reg), ir_sym.cond_sym) {
                return false;
            }
            if br_pc_b.wrapping_add(sext13(imm13)) != stub2_b {
                return false;
            }
            let st_second = clone_sym_mach_state_no_effects(&st);
            if !is_bne {
                // `beq`: not-taken (cond != 0) -> then_target; taken (cond == 0) -> else_target
                validate_edge_slice(
                    &mut arena,
                    m,
                    plan,
                    fplan,
                    prog,
                    br_idx + 1,
                    stub2,
                    *then_target,
                    &ir_sym.edge1_pairs,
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
                    &ir_sym.edge2_pairs,
                    st_second,
                )
            } else {
                // `bne`: not-taken (cond == 0) -> else_target; taken (cond != 0) -> then_target
                validate_edge_slice(
                    &mut arena,
                    m,
                    plan,
                    fplan,
                    prog,
                    br_idx + 1,
                    stub2,
                    *else_target,
                    &ir_sym.edge2_pairs,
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
                    &ir_sym.edge1_pairs,
                    st_second,
                )
            }
        }
    }
}

fn validate_func_blocks_at(
    m: &ModuleV2,
    plan: &Rv32iPlan,
    f: &FunctionV2,
    fplan: &Rv32iFuncPlan,
    prog: &[Rv32iInstr],
    bi: usize,
) -> bool {
    if bi >= f.blocks.len() {
        true
    } else if !validate_single_rv32i_block(m, plan, f, fplan, prog, bi) {
        false
    } else {
        validate_func_blocks_at(m, plan, f, fplan, prog, bi + 1)
    }
}

fn validate_plan_funcs_at(
    m: &ModuleV2,
    plan: &Rv32iPlan,
    prog: &[Rv32iInstr],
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
        } else if !validate_func_blocks_at(m, plan, f, fplan, prog, 0) {
            false
        } else {
            validate_plan_funcs_at(m, plan, prog, fi + 1)
        }
    }
}

/// Gate 2 — Verified RV32I Register-Allocation & Peephole Binary Translation Validator.
///
/// Decodes `code_bytes` directly word-by-word and verifies:
/// - Canonical RV32I instruction encodings;
/// - ILP32 ABI prologue/epilogue framing, callee-saved register discipline, and spill-slot bounds;
/// - Exact symbolic equivalence of register-allocated and peephole-optimized RV32I instructions
///   against `m` across all blocks, branches, loops, multi-function `jal ra` calls, linear
///   memory loads/stores, and all 8 integer types (`u8..u64`, `i8..i64`).
pub fn validate_rv32i_v2(m: &ModuleV2, plan: &Rv32iPlan, code_bytes: &[u8]) -> bool {
    if !validate_v2_module(m) {
        return false;
    }
    if plan.funcs.len() != m.functions.len() || m.functions.len() >= (NO_SYM as usize) {
        return false;
    }
    if code_bytes.len() > 65536 {
        return false;
    }
    let prog = match decode_code_bytes(code_bytes) {
        Some(p) => p,
        None => return false,
    };
    validate_plan_funcs_at(m, plan, &prog, 0)
}
