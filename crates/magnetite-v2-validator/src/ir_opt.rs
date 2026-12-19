use alloc::vec;
use alloc::vec::Vec;
use magnetite_ir_v2::{
    eval_binop_v2, eval_cast_v2, mask_val, validate_v2_module, BinOpV2, BlockV2, CastOp,
    FunctionV2, InstrV2, IntTy, MemWidth, ModuleV2, TermV2,
};

/// Canonical hash-consed symbolic expression node for Gate 1 IR translation validation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymNode {
    Const { ty: IntTy, val: u64 },
    Param { idx: u32, ty: IntTy },
    EffectVal { eff_idx: u32, ty: IntTy },
    Binary { op: BinOpV2, op_ty: IntTy, lhs: u32, rhs: u32 },
    Cast { op: CastOp, src_ty: IntTy, dst_ty: IntTy, src: u32 },
}

/// Canonical effect record inside a basic block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SymEffect {
    Load {
        width: MemWidth,
        signed: bool,
        dst_ty: IntTy,
        addr: u32,
    },
    Store {
        width: MemWidth,
        addr: u32,
        val: u32,
    },
    Call {
        callee: u32,
        args: Vec<u32>,
    },
}

/// Canonical block terminator after symbolic evaluation and constant-branch folding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CanonTerm {
    Jump {
        target: u32,
        args: Vec<u32>,
    },
    BrIf {
        cond: u32,
        then_target: u32,
        then_args: Vec<u32>,
        else_target: u32,
        else_args: Vec<u32>,
    },
    Return {
        val: u32,
    },
    Trap,
}

/// Per-block Gate 1 optimization witness for `orig.functions[fi].blocks[bi]`.
///
/// Structured as an explicit enum so future optimization passes (LICM, GVN,
/// inlining, loop unrolling) can add new verified witness variants without
/// redesigning Gate 1's architecture.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptBlockRule {
    /// Block `bi` in `orig` is unreachable from function entry block `0` and eliminated.
    /// Gate 1 verifies `bi != 0` and no `Live` block (nor any jump-threaded hop) targets `bi`.
    Dead,
    /// Block `bi` in `orig` is an effect-free trampoline folded into predecessors via
    /// jump threading (`edge1_hops` / `edge2_hops`). Not directly emitted in `opt`.
    FoldedTrampoline,
    /// Reachable block `bi` in `orig` maps to block `opt_block` in `opt`, allowing
    /// block renumbering, dead-block compaction, intra-block CSE / copy / algebraic /
    /// constant-folding / branch-folding rewrites, and zero-or-more hop jump threading
    /// on outgoing CFG edges.
    Live {
        opt_block: u32,
        edge1_hops: Vec<u32>,
        edge2_hops: Vec<u32>,
    },
}

/// Per-function Gate 1 optimization witness (`blocks.len() == orig.functions[fi].blocks.len()`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptFuncCert {
    pub blocks: Vec<OptBlockRule>,
}

/// Untrusted module-level Gate 1 optimization witness (`funcs.len() == orig.functions.len()`).
///
/// Produced outside the TCB (e.g. by `magnetite-v2-opt`) and checked fail-closed by the
/// Lean-verified `validate_ir_opt`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptCert {
    pub funcs: Vec<OptFuncCert>,
}

/// Target-independent Gate 1 provenance classification for a single `TermV2::BrIf` in `orig`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IrBranchOutcome {
    /// Branch survived into `opt` at `(func_idx, opt_block)`.
    Surviving { opt_block: u32 },
    /// Gate 1 proved the branch condition symbolically equals a constant (`taken = cv != 0`).
    ConstantFolded { taken: bool },
    /// Gate 1 proved both `then` and `else` edges resolve to the same target and arguments.
    SameTargetFolded,
    /// Block was eliminated as an effect-free trampoline specialized/folded by jump threading.
    JumpThreaded,
    /// Block is provably unreachable from function entry (`Dead` in `OptCert`).
    DeadBlock,
}

/// Target-independent Gate 1 branch provenance entry for `orig.functions[func_idx].blocks[orig_block]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IrBranchProvenance {
    pub func_idx: u32,
    pub orig_block: u32,
    pub outcome: IrBranchOutcome,
}

fn build_identity_blocks_at(n: usize, bi: usize, mut out: Vec<OptBlockRule>) -> Vec<OptBlockRule> {
    if bi >= n {
        out
    } else {
        out.push(OptBlockRule::Live {
            opt_block: bi as u32,
            edge1_hops: Vec::new(),
            edge2_hops: Vec::new(),
        });
        build_identity_blocks_at(n, bi + 1, out)
    }
}

fn build_identity_funcs_at(
    funcs: &[FunctionV2],
    fi: usize,
    mut out: Vec<OptFuncCert>,
) -> Vec<OptFuncCert> {
    if fi >= funcs.len() {
        out
    } else {
        out.push(OptFuncCert {
            blocks: build_identity_blocks_at(funcs[fi].blocks.len(), 0, Vec::new()),
        });
        build_identity_funcs_at(funcs, fi + 1, out)
    }
}

/// Construct the trivial 1-to-1 identity Gate 1 witness (`Live { opt_block: bi, [], [] }`).
pub fn identity_opt_cert(orig: &ModuleV2) -> OptCert {
    OptCert {
        funcs: build_identity_funcs_at(&orig.functions, 0, Vec::new()),
    }
}

fn bool_eq(a: bool, b: bool) -> bool {
    if a {
        b
    } else {
        !b
    }
}

fn vec_u32_eq_at(a: &[u32], b: &[u32], i: usize) -> bool {
    if i >= a.len() {
        true
    } else if a[i] != b[i] {
        false
    } else {
        vec_u32_eq_at(a, b, i + 1)
    }
}

fn vec_u32_eq(a: &[u32], b: &[u32]) -> bool {
    a.len() == b.len() && vec_u32_eq_at(a, b, 0)
}

fn sym_effect_eq(a: &SymEffect, b: &SymEffect) -> bool {
    match (a, b) {
        (
            SymEffect::Load {
                width: w1,
                signed: s1,
                dst_ty: t1,
                addr: a1,
            },
            SymEffect::Load {
                width: w2,
                signed: s2,
                dst_ty: t2,
                addr: a2,
            },
        ) => *w1 == *w2 && bool_eq(*s1, *s2) && *t1 == *t2 && *a1 == *a2,
        (
            SymEffect::Store {
                width: w1,
                addr: a1,
                val: v1,
            },
            SymEffect::Store {
                width: w2,
                addr: a2,
                val: v2,
            },
        ) => *w1 == *w2 && *a1 == *a2 && *v1 == *v2,
        (
            SymEffect::Call {
                callee: c1,
                args: args1,
            },
            SymEffect::Call {
                callee: c2,
                args: args2,
            },
        ) => *c1 == *c2 && vec_u32_eq(args1, args2),
        _ => false,
    }
}

fn sym_effects_eq_at(a: &[SymEffect], b: &[SymEffect], i: usize) -> bool {
    if i >= a.len() {
        true
    } else if !sym_effect_eq(&a[i], &b[i]) {
        false
    } else {
        sym_effects_eq_at(a, b, i + 1)
    }
}

fn sym_effects_eq(a: &[SymEffect], b: &[SymEffect]) -> bool {
    a.len() == b.len() && sym_effects_eq_at(a, b, 0)
}

fn canon_term_eq(a: &CanonTerm, b: &CanonTerm) -> bool {
    match (a, b) {
        (
            CanonTerm::Jump {
                target: t1,
                args: a1,
            },
            CanonTerm::Jump {
                target: t2,
                args: a2,
            },
        ) => *t1 == *t2 && vec_u32_eq(a1, a2),
        (
            CanonTerm::BrIf {
                cond: c1,
                then_target: tt1,
                then_args: ta1,
                else_target: et1,
                else_args: ea1,
            },
            CanonTerm::BrIf {
                cond: c2,
                then_target: tt2,
                then_args: ta2,
                else_target: et2,
                else_args: ea2,
            },
        ) => {
            *c1 == *c2
                && *tt1 == *tt2
                && *et1 == *et2
                && vec_u32_eq(ta1, ta2)
                && vec_u32_eq(ea1, ea2)
        }
        (CanonTerm::Return { val: v1 }, CanonTerm::Return { val: v2 }) => *v1 == *v2,
        (CanonTerm::Trap, CanonTerm::Trap) => true,
        _ => false,
    }
}

/// Flat interning arena for `SymNode` (hash-free linear scan, 0-axiom Aeneas-extractable).
pub struct SymArena {
    pub nodes: Vec<SymNode>,
}

fn find_sym_node_at(nodes: &[SymNode], target: &SymNode, i: usize) -> Option<u32> {
    if i >= nodes.len() {
        None
    } else if nodes[i] == *target {
        Some(i as u32)
    } else {
        find_sym_node_at(nodes, target, i + 1)
    }
}

pub fn arena_intern(arena: &mut SymArena, node: SymNode) -> u32 {
    match find_sym_node_at(&arena.nodes, &node, 0) {
        Some(idx) => idx,
        None => {
            let idx = arena.nodes.len() as u32;
            arena.nodes.push(node);
            idx
        }
    }
}

fn get_sym_node(nodes: &[SymNode], id: u32) -> Option<SymNode> {
    let i = id as usize;
    if i < nodes.len() {
        Some(nodes[i])
    } else {
        None
    }
}

fn get_sym_const(nodes: &[SymNode], id: u32) -> Option<(IntTy, u64)> {
    match get_sym_node(nodes, id) {
        Some(SymNode::Const { ty, val }) => Some((ty, val)),
        _ => None,
    }
}

fn arena_get_const(arena: &SymArena, id: u32) -> Option<(IntTy, u64)> {
    get_sym_const(&arena.nodes, id)
}

fn is_comm_binop(op: BinOpV2) -> bool {
    match op {
        BinOpV2::Add
        | BinOpV2::And
        | BinOpV2::Or
        | BinOpV2::Xor
        | BinOpV2::Eq
        | BinOpV2::Ne => true,
        _ => false,
    }
}

fn canonicalize_cmp_op(op: BinOpV2, lhs: u32, rhs: u32) -> (BinOpV2, u32, u32) {
    match op {
        BinOpV2::GtU => (BinOpV2::LtU, rhs, lhs),
        BinOpV2::GeU => (BinOpV2::LeU, rhs, lhs),
        BinOpV2::GtS => (BinOpV2::LtS, rhs, lhs),
        BinOpV2::GeS => (BinOpV2::LeS, rhs, lhs),
        _ => (op, lhs, rhs),
    }
}

enum SymBinPlan {
    Existing(u32),
    Const { ty: IntTy, val: u64 },
    ReassocConst { op: BinOpV2, op_ty: IntTy, base: u32, c: u64 },
    Node { op: BinOpV2, op_ty: IntTy, lhs: u32, rhs: u32 },
}

fn try_reassoc_right_const(
    nodes: &[SymNode],
    op: BinOpV2,
    op_ty: IntTy,
    nl: u32,
    c2: u64,
) -> Option<SymBinPlan> {
    let all_ones = op_ty.mask();
    match get_sym_node(nodes, nl) {
        Some(SymNode::Binary {
            op: inner_op,
            op_ty: inner_ty,
            lhs: x,
            rhs: y,
        }) => {
            if inner_ty != op_ty {
                return None;
            }
            let c1 = match get_sym_const(nodes, y) {
                Some((_, raw)) => mask_val(op_ty, raw),
                None => return None,
            };
            match op {
                BinOpV2::Add => match inner_op {
                    BinOpV2::Add => {
                        let comb = mask_val(op_ty, eval_binop_v2(BinOpV2::Add, op_ty, c1, c2));
                        if comb == 0 {
                            Some(SymBinPlan::Existing(x))
                        } else {
                            Some(SymBinPlan::ReassocConst {
                                op: BinOpV2::Add,
                                op_ty,
                                base: x,
                                c: comb,
                            })
                        }
                    }
                    BinOpV2::Sub => {
                        let diff = mask_val(op_ty, eval_binop_v2(BinOpV2::Sub, op_ty, c2, c1));
                        if diff == 0 {
                            Some(SymBinPlan::Existing(x))
                        } else {
                            Some(SymBinPlan::ReassocConst {
                                op: BinOpV2::Add,
                                op_ty,
                                base: x,
                                c: diff,
                            })
                        }
                    }
                    _ => None,
                },
                BinOpV2::Sub => match inner_op {
                    BinOpV2::Add => {
                        let diff = mask_val(op_ty, eval_binop_v2(BinOpV2::Sub, op_ty, c1, c2));
                        if diff == 0 {
                            Some(SymBinPlan::Existing(x))
                        } else {
                            Some(SymBinPlan::ReassocConst {
                                op: BinOpV2::Add,
                                op_ty,
                                base: x,
                                c: diff,
                            })
                        }
                    }
                    BinOpV2::Sub => {
                        let sum = mask_val(op_ty, eval_binop_v2(BinOpV2::Add, op_ty, c1, c2));
                        if sum == 0 {
                            Some(SymBinPlan::Existing(x))
                        } else {
                            Some(SymBinPlan::ReassocConst {
                                op: BinOpV2::Sub,
                                op_ty,
                                base: x,
                                c: sum,
                            })
                        }
                    }
                    _ => None,
                },
                BinOpV2::Xor => match inner_op {
                    BinOpV2::Xor => {
                        let comb = mask_val(op_ty, eval_binop_v2(BinOpV2::Xor, op_ty, c1, c2));
                        if comb == 0 {
                            Some(SymBinPlan::Existing(x))
                        } else {
                            Some(SymBinPlan::ReassocConst {
                                op: BinOpV2::Xor,
                                op_ty,
                                base: x,
                                c: comb,
                            })
                        }
                    }
                    _ => None,
                },
                BinOpV2::And => match inner_op {
                    BinOpV2::And => {
                        let comb = mask_val(op_ty, eval_binop_v2(BinOpV2::And, op_ty, c1, c2));
                        if comb == 0 {
                            Some(SymBinPlan::Const { ty: op_ty, val: 0 })
                        } else if comb == all_ones {
                            Some(SymBinPlan::Existing(x))
                        } else {
                            Some(SymBinPlan::ReassocConst {
                                op: BinOpV2::And,
                                op_ty,
                                base: x,
                                c: comb,
                            })
                        }
                    }
                    _ => None,
                },
                BinOpV2::Or => match inner_op {
                    BinOpV2::Or => {
                        let comb = mask_val(op_ty, eval_binop_v2(BinOpV2::Or, op_ty, c1, c2));
                        if comb == 0 {
                            Some(SymBinPlan::Existing(x))
                        } else if comb == all_ones {
                            Some(SymBinPlan::Const {
                                ty: op_ty,
                                val: all_ones,
                            })
                        } else {
                            Some(SymBinPlan::ReassocConst {
                                op: BinOpV2::Or,
                                op_ty,
                                base: x,
                                c: comb,
                            })
                        }
                    }
                    _ => None,
                },
                _ => None,
            }
        }
        _ => None,
    }
}

fn try_var_cancel_left(
    nodes: &[SymNode],
    op: BinOpV2,
    op_ty: IntTy,
    nl: u32,
    nr: u32,
) -> Option<SymBinPlan> {
    match get_sym_node(nodes, nl) {
        Some(SymNode::Binary {
            op: iop,
            op_ty: ity,
            lhs: x,
            rhs: y,
        }) => {
            if ity != op_ty {
                None
            } else {
                match op {
                    BinOpV2::Sub => match iop {
                        BinOpV2::Add => {
                            if nr == y {
                                Some(SymBinPlan::Existing(x))
                            } else if nr == x {
                                Some(SymBinPlan::Existing(y))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    },
                    BinOpV2::Add => match iop {
                        BinOpV2::Sub => {
                            if nr == y {
                                Some(SymBinPlan::Existing(x))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    },
                    BinOpV2::Xor => match iop {
                        BinOpV2::Xor => {
                            if nr == y {
                                Some(SymBinPlan::Existing(x))
                            } else if nr == x {
                                Some(SymBinPlan::Existing(y))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    },
                    BinOpV2::And => match iop {
                        BinOpV2::And => {
                            if nr == y || nr == x {
                                Some(SymBinPlan::Existing(nl))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    },
                    BinOpV2::Or => match iop {
                        BinOpV2::Or => {
                            if nr == y || nr == x {
                                Some(SymBinPlan::Existing(nl))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    },
                    _ => None,
                }
            }
        }
        _ => None,
    }
}

fn try_var_cancel_right(
    nodes: &[SymNode],
    op: BinOpV2,
    op_ty: IntTy,
    nl: u32,
    nr: u32,
) -> Option<SymBinPlan> {
    match get_sym_node(nodes, nr) {
        Some(SymNode::Binary {
            op: iop,
            op_ty: ity,
            lhs: x,
            rhs: y,
        }) => {
            if ity != op_ty {
                None
            } else {
                match op {
                    BinOpV2::Add => match iop {
                        BinOpV2::Sub => {
                            if nl == y {
                                Some(SymBinPlan::Existing(x))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    },
                    BinOpV2::Xor => match iop {
                        BinOpV2::Xor => {
                            if nl == y {
                                Some(SymBinPlan::Existing(x))
                            } else if nl == x {
                                Some(SymBinPlan::Existing(y))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    },
                    BinOpV2::And => match iop {
                        BinOpV2::And => {
                            if nl == y || nl == x {
                                Some(SymBinPlan::Existing(nr))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    },
                    BinOpV2::Or => match iop {
                        BinOpV2::Or => {
                            if nl == y || nl == x {
                                Some(SymBinPlan::Existing(nr))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    },
                    _ => None,
                }
            }
        }
        _ => None,
    }
}

fn try_var_cancel(
    nodes: &[SymNode],
    op: BinOpV2,
    op_ty: IntTy,
    nl: u32,
    nr: u32,
) -> Option<SymBinPlan> {
    match try_var_cancel_left(nodes, op, op_ty, nl, nr) {
        Some(p) => Some(p),
        None => try_var_cancel_right(nodes, op, op_ty, nl, nr),
    }
}

fn should_swap_comm(
    op: BinOpV2,
    lc_some: bool,
    rc_some: bool,
    lhs: u32,
    rhs: u32,
) -> bool {
    if !is_comm_binop(op) {
        false
    } else if rc_some {
        false
    } else if lc_some {
        true
    } else {
        lhs > rhs
    }
}

fn plan_sym_binary_after_comm(
    nodes: &[SymNode],
    op: BinOpV2,
    op_ty: IntTy,
    nl: u32,
    nr: u32,
    nlc: Option<(IntTy, u64)>,
    nrc: Option<(IntTy, u64)>,
) -> SymBinPlan {
    if let Some((_, c_raw)) = nrc {
        let c = mask_val(op_ty, c_raw);
        let all_ones = op_ty.mask();
        let sh = (c as u32) & op_ty.shift_mask();
        match op {
            BinOpV2::Add | BinOpV2::Sub | BinOpV2::Or | BinOpV2::Xor => {
                if c == 0 {
                    return SymBinPlan::Existing(nl);
                }
                if op == BinOpV2::Or && c == all_ones {
                    return SymBinPlan::Const {
                        ty: op_ty,
                        val: all_ones,
                    };
                }
            }
            BinOpV2::And => {
                if c == 0 {
                    return SymBinPlan::Const { ty: op_ty, val: 0 };
                }
                if c == all_ones {
                    return SymBinPlan::Existing(nl);
                }
            }
            BinOpV2::Shl | BinOpV2::ShrU | BinOpV2::ShrS => {
                if sh == 0 {
                    return SymBinPlan::Existing(nl);
                }
            }
            _ => {}
        }
        if let Some(reassoc) = try_reassoc_right_const(nodes, op, op_ty, nl, c) {
            return reassoc;
        }
    }

    if let Some((_, c_raw)) = nlc {
        if mask_val(op_ty, c_raw) == 0 {
            match op {
                BinOpV2::Shl | BinOpV2::ShrU | BinOpV2::ShrS => {
                    return SymBinPlan::Const { ty: op_ty, val: 0 };
                }
                _ => {}
            }
        }
    }

    if let Some(cancel) = try_var_cancel(nodes, op, op_ty, nl, nr) {
        return cancel;
    }

    SymBinPlan::Node {
        op,
        op_ty,
        lhs: nl,
        rhs: nr,
    }
}

fn plan_sym_binary(
    nodes: &[SymNode],
    raw_op: BinOpV2,
    op_ty: IntTy,
    raw_lhs: u32,
    raw_rhs: u32,
) -> SymBinPlan {
    let (op, lhs, rhs) = canonicalize_cmp_op(raw_op, raw_lhs, raw_rhs);
    let lc = get_sym_const(nodes, lhs);
    let rc = get_sym_const(nodes, rhs);
    let res_ty = op.result_ty(op_ty);

    if let (Some((_, a)), Some((_, b))) = (lc, rc) {
        let folded = eval_binop_v2(op, op_ty, a, b);
        return SymBinPlan::Const {
            ty: res_ty,
            val: mask_val(res_ty, folded),
        };
    }

    if lhs == rhs {
        match op {
            BinOpV2::Sub | BinOpV2::Xor => return SymBinPlan::Const { ty: op_ty, val: 0 },
            BinOpV2::And | BinOpV2::Or => return SymBinPlan::Existing(lhs),
            BinOpV2::Eq | BinOpV2::LeU | BinOpV2::GeU | BinOpV2::LeS | BinOpV2::GeS => {
                return SymBinPlan::Const {
                    ty: IntTy::U32,
                    val: 1,
                };
            }
            BinOpV2::Ne | BinOpV2::LtU | BinOpV2::GtU | BinOpV2::LtS | BinOpV2::GtS => {
                return SymBinPlan::Const {
                    ty: IntTy::U32,
                    val: 0,
                };
            }
            _ => {}
        }
    }

    if should_swap_comm(op, lc.is_some(), rc.is_some(), lhs, rhs) {
        plan_sym_binary_after_comm(nodes, op, op_ty, rhs, lhs, rc, lc)
    } else {
        plan_sym_binary_after_comm(nodes, op, op_ty, lhs, rhs, lc, rc)
    }
}

/// Canonicalize and intern a binary operation, validating constant folding,
/// algebraic identities, associative constant reassociation, variable cancellation,
/// swapped-comparison normalization, and commutative CSE.
pub fn mk_sym_binary(
    arena: &mut SymArena,
    op: BinOpV2,
    op_ty: IntTy,
    lhs: u32,
    rhs: u32,
) -> u32 {
    match plan_sym_binary(&arena.nodes, op, op_ty, lhs, rhs) {
        SymBinPlan::Existing(id) => id,
        SymBinPlan::Const { ty, val } => arena_intern(arena, SymNode::Const { ty, val }),
        SymBinPlan::ReassocConst {
            op,
            op_ty,
            base,
            c,
        } => {
            let cid = arena_intern(arena, SymNode::Const { ty: op_ty, val: c });
            arena_intern(
                arena,
                SymNode::Binary {
                    op,
                    op_ty,
                    lhs: base,
                    rhs: cid,
                },
            )
        }
        SymBinPlan::Node {
            op,
            op_ty,
            lhs,
            rhs,
        } => arena_intern(
            arena,
            SymNode::Binary {
                op,
                op_ty,
                lhs,
                rhs,
            },
        ),
    }
}

enum SymCastPlan {
    Existing(u32),
    Const { ty: IntTy, val: u64 },
    Node { op: CastOp, src_ty: IntTy, dst_ty: IntTy, src: u32 },
}

fn plan_sym_cast(
    nodes: &[SymNode],
    op: CastOp,
    src_ty: IntTy,
    dst_ty: IntTy,
    src: u32,
) -> SymCastPlan {
    if let Some((_, v)) = get_sym_const(nodes, src) {
        let folded = eval_cast_v2(op, src_ty, dst_ty, v);
        return SymCastPlan::Const {
            ty: dst_ty,
            val: mask_val(dst_ty, folded),
        };
    }
    if op == CastOp::Bitcast && src_ty == dst_ty {
        return SymCastPlan::Existing(src);
    }
    if let Some(SymNode::Cast {
        op: inner_op,
        src_ty: inner_src_ty,
        dst_ty: inner_dst_ty,
        src: inner_src,
    }) = get_sym_node(nodes, src)
    {
        if inner_dst_ty == src_ty {
            match op {
                CastOp::Trunc => match inner_op {
                    CastOp::ZExt | CastOp::SExt => {
                        if inner_src_ty == dst_ty {
                            return SymCastPlan::Existing(inner_src);
                        }
                    }
                    CastOp::Trunc => {
                        if dst_ty.bit_width() < src_ty.bit_width()
                            && src_ty.bit_width() < inner_src_ty.bit_width()
                        {
                            return SymCastPlan::Node {
                                op: CastOp::Trunc,
                                src_ty: inner_src_ty,
                                dst_ty,
                                src: inner_src,
                            };
                        }
                    }
                    CastOp::Bitcast => {}
                },
                CastOp::Bitcast => match inner_op {
                    CastOp::Bitcast => {
                        if inner_src_ty == dst_ty {
                            return SymCastPlan::Existing(inner_src);
                        }
                    }
                    _ => {}
                },
                CastOp::ZExt => match inner_op {
                    CastOp::ZExt => {
                        if inner_src_ty.bit_width() < src_ty.bit_width()
                            && src_ty.bit_width() < dst_ty.bit_width()
                        {
                            return SymCastPlan::Node {
                                op: CastOp::ZExt,
                                src_ty: inner_src_ty,
                                dst_ty,
                                src: inner_src,
                            };
                        }
                    }
                    _ => {}
                },
                CastOp::SExt => match inner_op {
                    CastOp::SExt => {
                        if inner_src_ty.bit_width() < src_ty.bit_width()
                            && src_ty.bit_width() < dst_ty.bit_width()
                        {
                            return SymCastPlan::Node {
                                op: CastOp::SExt,
                                src_ty: inner_src_ty,
                                dst_ty,
                                src: inner_src,
                            };
                        }
                    }
                    _ => {}
                },
            }
        }
    }
    SymCastPlan::Node {
        op,
        src_ty,
        dst_ty,
        src,
    }
}

/// Canonicalize and intern an integer conversion (constant folding, identity & double-cast collapsing).
pub fn mk_sym_cast(
    arena: &mut SymArena,
    op: CastOp,
    src_ty: IntTy,
    dst_ty: IntTy,
    src: u32,
) -> u32 {
    match plan_sym_cast(&arena.nodes, op, src_ty, dst_ty, src) {
        SymCastPlan::Existing(id) => id,
        SymCastPlan::Const { ty, val } => arena_intern(arena, SymNode::Const { ty, val }),
        SymCastPlan::Node {
            op,
            src_ty,
            dst_ty,
            src,
        } => arena_intern(
            arena,
            SymNode::Cast {
                op,
                src_ty,
                dst_ty,
                src,
            },
        ),
    }
}

fn map_sym_ids_at(
    val_map: &[u32],
    val_defined: &[bool],
    ids: &[u32],
    i: usize,
    mut out: Vec<u32>,
) -> Option<Vec<u32>> {
    if i >= ids.len() {
        Some(out)
    } else {
        let id = ids[i] as usize;
        if id >= val_map.len() || id >= val_defined.len() || !val_defined[id] {
            None
        } else {
            out.push(val_map[id]);
            map_sym_ids_at(val_map, val_defined, ids, i + 1, out)
        }
    }
}

fn bind_block_sym_params_at(
    arena: &mut SymArena,
    f: &FunctionV2,
    params: &[u32],
    i: usize,
    val_map: &mut [u32],
    val_defined: &mut [bool],
) -> bool {
    if i >= params.len() {
        true
    } else {
        let p = params[i] as usize;
        if p >= f.value_types.len() || p >= val_map.len() || p >= val_defined.len() {
            false
        } else {
            let sid = arena_intern(
                arena,
                SymNode::Param {
                    idx: i as u32,
                    ty: f.value_types[p],
                },
            );
            val_map[p] = sid;
            val_defined[p] = true;
            bind_block_sym_params_at(arena, f, params, i + 1, val_map, val_defined)
        }
    }
}

fn bind_block_sym_args_at(
    params: &[u32],
    arg_sids: &[u32],
    i: usize,
    val_map: &mut [u32],
    val_defined: &mut [bool],
) -> bool {
    if i >= params.len() {
        true
    } else if i >= arg_sids.len() {
        false
    } else {
        let p = params[i] as usize;
        if p >= val_map.len() || p >= val_defined.len() {
            false
        } else {
            val_map[p] = arg_sids[i];
            val_defined[p] = true;
            bind_block_sym_args_at(params, arg_sids, i + 1, val_map, val_defined)
        }
    }
}

struct IrSymState {
    val_map: Vec<u32>,
    val_defined: Vec<bool>,
    effects: Vec<SymEffect>,
}

fn sym_exec_one_instr(
    arena: &mut SymArena,
    m: &ModuleV2,
    instr: &InstrV2,
    st: &mut IrSymState,
) -> bool {
    match instr {
        InstrV2::Const { dst, ty, val } => {
            let d = *dst as usize;
            if d >= st.val_map.len() || d >= st.val_defined.len() {
                false
            } else {
                let sid = arena_intern(
                    arena,
                    SymNode::Const {
                        ty: *ty,
                        val: mask_val(*ty, *val),
                    },
                );
                st.val_map[d] = sid;
                st.val_defined[d] = true;
                true
            }
        }
        InstrV2::Copy { dst, src } => {
            let d = *dst as usize;
            let s = *src as usize;
            if d >= st.val_map.len()
                || s >= st.val_map.len()
                || d >= st.val_defined.len()
                || s >= st.val_defined.len()
                || !st.val_defined[s]
            {
                false
            } else {
                st.val_map[d] = st.val_map[s];
                st.val_defined[d] = true;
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
            if d >= st.val_map.len()
                || l >= st.val_map.len()
                || r >= st.val_map.len()
                || d >= st.val_defined.len()
                || l >= st.val_defined.len()
                || r >= st.val_defined.len()
                || !st.val_defined[l]
                || !st.val_defined[r]
            {
                false
            } else {
                let sid = mk_sym_binary(arena, *op, *op_ty, st.val_map[l], st.val_map[r]);
                st.val_map[d] = sid;
                st.val_defined[d] = true;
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
            if d >= st.val_map.len()
                || s >= st.val_map.len()
                || d >= st.val_defined.len()
                || s >= st.val_defined.len()
                || !st.val_defined[s]
            {
                false
            } else {
                let sid = mk_sym_cast(arena, *op, *src_ty, *dst_ty, st.val_map[s]);
                st.val_map[d] = sid;
                st.val_defined[d] = true;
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
            if d >= st.val_map.len()
                || a >= st.val_map.len()
                || d >= st.val_defined.len()
                || a >= st.val_defined.len()
                || !st.val_defined[a]
            {
                false
            } else {
                let eff_idx = st.effects.len() as u32;
                st.effects.push(SymEffect::Load {
                    width: *width,
                    signed: *signed,
                    dst_ty: *dst_ty,
                    addr: st.val_map[a],
                });
                let sid = arena_intern(
                    arena,
                    SymNode::EffectVal {
                        eff_idx,
                        ty: *dst_ty,
                    },
                );
                st.val_map[d] = sid;
                st.val_defined[d] = true;
                true
            }
        }
        InstrV2::Store { width, addr, val } => {
            let a = *addr as usize;
            let v = *val as usize;
            if a >= st.val_map.len()
                || v >= st.val_map.len()
                || a >= st.val_defined.len()
                || v >= st.val_defined.len()
                || !st.val_defined[a]
                || !st.val_defined[v]
            {
                false
            } else {
                st.effects.push(SymEffect::Store {
                    width: *width,
                    addr: st.val_map[a],
                    val: st.val_map[v],
                });
                true
            }
        }
        InstrV2::Call { dst, callee, args } => {
            let d = *dst as usize;
            let c = *callee as usize;
            if d >= st.val_map.len() || d >= st.val_defined.len() || c >= m.functions.len() {
                false
            } else {
                match map_sym_ids_at(&st.val_map, &st.val_defined, args, 0, Vec::new()) {
                    Some(sym_args) => {
                        let eff_idx = st.effects.len() as u32;
                        st.effects.push(SymEffect::Call {
                            callee: *callee,
                            args: sym_args,
                        });
                        let sid = arena_intern(
                            arena,
                            SymNode::EffectVal {
                                eff_idx,
                                ty: m.functions[c].ret_ty,
                            },
                        );
                        st.val_map[d] = sid;
                        st.val_defined[d] = true;
                        true
                    }
                    None => false,
                }
            }
        }
    }
}

fn sym_exec_instrs_at(
    arena: &mut SymArena,
    m: &ModuleV2,
    instrs: &[InstrV2],
    i: usize,
    st: &mut IrSymState,
) -> bool {
    if i >= instrs.len() {
        true
    } else if !sym_exec_one_instr(arena, m, &instrs[i], st) {
        false
    } else {
        sym_exec_instrs_at(arena, m, instrs, i + 1, st)
    }
}

fn sym_exec_block_body(
    arena: &mut SymArena,
    m: &ModuleV2,
    block: &BlockV2,
    mut st: IrSymState,
) -> Option<(Vec<SymEffect>, CanonTerm)> {
    if !sym_exec_instrs_at(arena, m, &block.instrs, 0, &mut st) {
        return None;
    }
    let term = match &block.term {
        TermV2::Trap => CanonTerm::Trap,
        TermV2::Jump { target, args } => {
            let sargs = match map_sym_ids_at(&st.val_map, &st.val_defined, args, 0, Vec::new()) {
                Some(v) => v,
                None => return None,
            };
            CanonTerm::Jump {
                target: *target,
                args: sargs,
            }
        }
        TermV2::BrIf {
            cond,
            then_target,
            then_args,
            else_target,
            else_args,
        } => {
            let c = *cond as usize;
            if c >= st.val_map.len() || c >= st.val_defined.len() || !st.val_defined[c] {
                return None;
            }
            let sc = st.val_map[c];
            let sta = match map_sym_ids_at(&st.val_map, &st.val_defined, then_args, 0, Vec::new()) {
                Some(v) => v,
                None => return None,
            };
            let sea = match map_sym_ids_at(&st.val_map, &st.val_defined, else_args, 0, Vec::new()) {
                Some(v) => v,
                None => return None,
            };
            match arena_get_const(arena, sc) {
                Some((_, cv)) => {
                    if cv != 0 {
                        CanonTerm::Jump {
                            target: *then_target,
                            args: sta,
                        }
                    } else {
                        CanonTerm::Jump {
                            target: *else_target,
                            args: sea,
                        }
                    }
                }
                None => {
                    if *then_target == *else_target && vec_u32_eq(&sta, &sea) {
                        CanonTerm::Jump {
                            target: *then_target,
                            args: sta,
                        }
                    } else {
                        CanonTerm::BrIf {
                            cond: sc,
                            then_target: *then_target,
                            then_args: sta,
                            else_target: *else_target,
                            else_args: sea,
                        }
                    }
                }
            }
        }
        TermV2::Return { val } => {
            let v = *val as usize;
            if v >= st.val_map.len() || v >= st.val_defined.len() || !st.val_defined[v] {
                return None;
            }
            CanonTerm::Return { val: st.val_map[v] }
        }
    };
    Some((st.effects, term))
}

fn sym_exec_block(
    arena: &mut SymArena,
    m: &ModuleV2,
    f: &FunctionV2,
    block: &BlockV2,
) -> Option<(Vec<SymEffect>, CanonTerm)> {
    let n = f.value_types.len();
    let mut st = IrSymState {
        val_map: vec![0u32; n],
        val_defined: vec![false; n],
        effects: Vec::new(),
    };
    if !bind_block_sym_params_at(
        arena,
        f,
        &block.params,
        0,
        &mut st.val_map,
        &mut st.val_defined,
    ) {
        return None;
    }
    sym_exec_block_body(arena, m, block, st)
}

fn sym_exec_block_with_args(
    arena: &mut SymArena,
    m: &ModuleV2,
    f: &FunctionV2,
    block: &BlockV2,
    arg_sids: &[u32],
) -> Option<(Vec<SymEffect>, CanonTerm)> {
    if block.params.len() != arg_sids.len() {
        return None;
    }
    let n = f.value_types.len();
    let mut st = IrSymState {
        val_map: vec![0u32; n],
        val_defined: vec![false; n],
        effects: Vec::new(),
    };
    if !bind_block_sym_args_at(
        &block.params,
        arg_sids,
        0,
        &mut st.val_map,
        &mut st.val_defined,
    ) {
        return None;
    }
    sym_exec_block_body(arena, m, block, st)
}

fn is_dead_rule(rule: &OptBlockRule) -> bool {
    match rule {
        OptBlockRule::Dead => true,
        OptBlockRule::FoldedTrampoline => false,
        OptBlockRule::Live { .. } => false,
    }
}

fn is_entry_rule_ok(rule: &OptBlockRule) -> bool {
    match rule {
        OptBlockRule::Live { opt_block, .. } => *opt_block == 0,
        OptBlockRule::Dead => false,
        OptBlockRule::FoldedTrampoline => false,
    }
}

fn resolve_edge_hops_at(
    arena: &mut SymArena,
    orig_m: &ModuleV2,
    orig_f: &FunctionV2,
    func_cert: &OptFuncCert,
    target: u32,
    sargs: Vec<u32>,
    hops: &[u32],
    hi: usize,
) -> Option<(u32, Vec<u32>)> {
    if hi >= hops.len() {
        Some((target, sargs))
    } else {
        let hop = hops[hi];
        if target != hop {
            return None;
        }
        let hop_idx = hop as usize;
        if hop_idx >= orig_f.blocks.len() || hop_idx >= func_cert.blocks.len() {
            return None;
        }
        if is_dead_rule(&func_cert.blocks[hop_idx]) {
            return None;
        }
        let hop_b = &orig_f.blocks[hop_idx];
        match sym_exec_block_with_args(arena, orig_m, orig_f, hop_b, &sargs) {
            Some((
                effs,
                CanonTerm::Jump {
                    target: next_t,
                    args: next_args,
                },
            )) => {
                if !effs.is_empty() {
                    None
                } else {
                    resolve_edge_hops_at(
                        arena,
                        orig_m,
                        orig_f,
                        func_cert,
                        next_t,
                        next_args,
                        hops,
                        hi + 1,
                    )
                }
            }
            _ => None,
        }
    }
}

fn lookup_live_opt_block(func_cert: &OptFuncCert, orig_block: u32) -> Option<u32> {
    let bi = orig_block as usize;
    if bi >= func_cert.blocks.len() {
        None
    } else {
        match &func_cert.blocks[bi] {
            OptBlockRule::Live { opt_block, .. } => Some(*opt_block),
            _ => None,
        }
    }
}

fn remap_orig_term(
    arena: &mut SymArena,
    orig_m: &ModuleV2,
    orig_f: &FunctionV2,
    func_cert: &OptFuncCert,
    orig_term: CanonTerm,
    edge1_hops: &[u32],
    edge2_hops: &[u32],
) -> Option<CanonTerm> {
    match orig_term {
        CanonTerm::Trap => {
            if edge1_hops.is_empty() && edge2_hops.is_empty() {
                Some(CanonTerm::Trap)
            } else {
                None
            }
        }
        CanonTerm::Return { val } => {
            if edge1_hops.is_empty() && edge2_hops.is_empty() {
                Some(CanonTerm::Return { val })
            } else {
                None
            }
        }
        CanonTerm::Jump { target, args } => {
            if !edge2_hops.is_empty() {
                return None;
            }
            let (dest_orig, dest_args) = match resolve_edge_hops_at(
                arena, orig_m, orig_f, func_cert, target, args, edge1_hops, 0,
            ) {
                Some(res) => res,
                None => return None,
            };
            let dest_opt = match lookup_live_opt_block(func_cert, dest_orig) {
                Some(b) => b,
                None => return None,
            };
            Some(CanonTerm::Jump {
                target: dest_opt,
                args: dest_args,
            })
        }
        CanonTerm::BrIf {
            cond,
            then_target,
            then_args,
            else_target,
            else_args,
        } => {
            let (tt_orig, tt_args) = match resolve_edge_hops_at(
                arena,
                orig_m,
                orig_f,
                func_cert,
                then_target,
                then_args,
                edge1_hops,
                0,
            ) {
                Some(res) => res,
                None => return None,
            };
            let tt_opt = match lookup_live_opt_block(func_cert, tt_orig) {
                Some(b) => b,
                None => return None,
            };
            let (et_orig, et_args) = match resolve_edge_hops_at(
                arena,
                orig_m,
                orig_f,
                func_cert,
                else_target,
                else_args,
                edge2_hops,
                0,
            ) {
                Some(res) => res,
                None => return None,
            };
            let et_opt = match lookup_live_opt_block(func_cert, et_orig) {
                Some(b) => b,
                None => return None,
            };
            if tt_opt == et_opt && vec_u32_eq(&tt_args, &et_args) {
                Some(CanonTerm::Jump {
                    target: tt_opt,
                    args: tt_args,
                })
            } else {
                Some(CanonTerm::BrIf {
                    cond,
                    then_target: tt_opt,
                    then_args: tt_args,
                    else_target: et_opt,
                    else_args: et_args,
                })
            }
        }
    }
}

fn check_param_types_match_at(
    f1: &FunctionV2,
    p1: &[u32],
    f2: &FunctionV2,
    p2: &[u32],
    i: usize,
) -> bool {
    if i >= p1.len() {
        true
    } else if i >= p2.len() {
        false
    } else {
        let a = p1[i] as usize;
        let b = p2[i] as usize;
        if a >= f1.value_types.len() || b >= f2.value_types.len() {
            false
        } else if f1.value_types[a] != f2.value_types[b] {
            false
        } else {
            check_param_types_match_at(f1, p1, f2, p2, i + 1)
        }
    }
}

fn validate_opt_live_block(
    orig_m: &ModuleV2,
    orig_f: &FunctionV2,
    orig_b: &BlockV2,
    opt_m: &ModuleV2,
    opt_f: &FunctionV2,
    func_cert: &OptFuncCert,
    opt_block: u32,
    edge1_hops: &[u32],
    edge2_hops: &[u32],
) -> bool {
    let ob = opt_block as usize;
    if ob >= opt_f.blocks.len() {
        return false;
    }
    let opt_b = &opt_f.blocks[ob];
    if orig_b.params.len() != opt_b.params.len() || orig_b.params.len() >= 0xFFFF_FFFF {
        return false;
    }
    if !check_param_types_match_at(orig_f, &orig_b.params, opt_f, &opt_b.params, 0) {
        return false;
    }
    let mut arena = SymArena { nodes: Vec::new() };
    let (orig_eff, orig_term) = match sym_exec_block(&mut arena, orig_m, orig_f, orig_b) {
        Some(res) => res,
        None => return false,
    };
    let mapped_orig_term = match remap_orig_term(
        &mut arena,
        orig_m,
        orig_f,
        func_cert,
        orig_term,
        edge1_hops,
        edge2_hops,
    ) {
        Some(t) => t,
        None => return false,
    };
    let (opt_eff, opt_term) = match sym_exec_block(&mut arena, opt_m, opt_f, opt_b) {
        Some(res) => res,
        None => return false,
    };
    arena.nodes.len() < 0xFFFF_FFFF
        && orig_eff.len() < 0xFFFF_FFFF
        && sym_effects_eq(&orig_eff, &opt_eff)
        && canon_term_eq(&mapped_orig_term, &opt_term)
}

fn slice_contains_usize(xs: &[u32], target: usize) -> bool {
    let mut i = 0usize;
    while i < xs.len() {
        if (xs[i] as usize) == target {
            return true;
        }
        i += 1;
    }
    false
}

fn is_hop_referenced_in_live_rules(func_cert: &OptFuncCert, bi: usize) -> bool {
    let mut j = 0usize;
    while j < func_cert.blocks.len() {
        match &func_cert.blocks[j] {
            OptBlockRule::Live {
                edge1_hops,
                edge2_hops,
                ..
            } => {
                if slice_contains_usize(edge1_hops, bi) || slice_contains_usize(edge2_hops, bi) {
                    return true;
                }
            }
            _ => {}
        }
        j += 1;
    }
    false
}

fn validate_opt_block_rule(
    orig_m: &ModuleV2,
    orig_f: &FunctionV2,
    opt_m: &ModuleV2,
    opt_f: &FunctionV2,
    func_cert: &OptFuncCert,
    bi: usize,
    rule: &OptBlockRule,
) -> bool {
    match rule {
        OptBlockRule::Dead => bi > 0,
        OptBlockRule::FoldedTrampoline => {
            bi > 0 && is_hop_referenced_in_live_rules(func_cert, bi)
        }
        OptBlockRule::Live {
            opt_block,
            edge1_hops,
            edge2_hops,
        } => validate_opt_live_block(
            orig_m,
            orig_f,
            &orig_f.blocks[bi],
            opt_m,
            opt_f,
            func_cert,
            *opt_block,
            edge1_hops,
            edge2_hops,
        ),
    }
}

fn validate_opt_blocks_at(
    orig_m: &ModuleV2,
    orig_f: &FunctionV2,
    opt_m: &ModuleV2,
    opt_f: &FunctionV2,
    func_cert: &OptFuncCert,
    bi: usize,
) -> bool {
    if bi >= orig_f.blocks.len() {
        true
    } else if bi >= func_cert.blocks.len() {
        false
    } else if !validate_opt_block_rule(
        orig_m,
        orig_f,
        opt_m,
        opt_f,
        func_cert,
        bi,
        &func_cert.blocks[bi],
    ) {
        false
    } else {
        validate_opt_blocks_at(orig_m, orig_f, opt_m, opt_f, func_cert, bi + 1)
    }
}

fn validate_opt_funcs_at(
    orig_m: &ModuleV2,
    opt_m: &ModuleV2,
    cert: &OptCert,
    fi: usize,
) -> bool {
    if fi >= orig_m.functions.len() {
        true
    } else if fi >= opt_m.functions.len() || fi >= cert.funcs.len() {
        false
    } else {
        let orig_f = &orig_m.functions[fi];
        let opt_f = &opt_m.functions[fi];
        let fcert = &cert.funcs[fi];
        if orig_f.param_count != opt_f.param_count
            || orig_f.ret_ty != opt_f.ret_ty
            || fcert.blocks.len() != orig_f.blocks.len()
            || orig_f.blocks.is_empty()
            || opt_f.blocks.is_empty()
        {
            false
        } else if !is_entry_rule_ok(&fcert.blocks[0]) {
            false
        } else if !validate_opt_blocks_at(orig_m, orig_f, opt_m, opt_f, fcert, 0) {
            false
        } else {
            validate_opt_funcs_at(orig_m, opt_m, cert, fi + 1)
        }
    }
}

/// Gate 1 — Witness-Driven Verified MiniIR v2 IR Optimizer Translation Validator.
///
/// Validates that `opt` is a semantically equivalent optimization of `orig` witnessed by `cert`:
/// - Dead/unreachable block elimination and arbitrary block renumbering;
/// - Jump threading / effect-free trampoline folding (including value-specialized threading);
/// - Intra-block CSE (commutative + swapped-comparison canonicalization), redundant copy
///   propagation, associative constant reassociation, variable cancellation, cast collapsing,
///   constant folding, DCE, and constant/same-target branch folding.
pub fn validate_ir_opt(orig: &ModuleV2, opt: &ModuleV2, cert: &OptCert) -> bool {
    if !validate_v2_module(orig) || !validate_v2_module(opt) {
        return false;
    }
    if orig.mem_size != opt.mem_size
        || orig.entry_func != opt.entry_func
        || orig.functions.len() != opt.functions.len()
        || cert.funcs.len() != orig.functions.len()
    {
        return false;
    }
    validate_opt_funcs_at(orig, opt, cert, 0)
}

// === Target-Independent Gate 1 Branch Provenance Extraction ===

fn classify_orig_brif_cond(orig_m: &ModuleV2, orig_f: &FunctionV2, orig_b: &BlockV2) -> Option<IrBranchOutcome> {
    let (cond, then_target, then_args, else_target, else_args) = match &orig_b.term {
        TermV2::BrIf {
            cond,
            then_target,
            then_args,
            else_target,
            else_args,
        } => (*cond, *then_target, then_args, *else_target, else_args),
        _ => return None,
    };
    let mut arena = SymArena { nodes: Vec::new() };
    let n = orig_f.value_types.len();
    let mut st = IrSymState {
        val_map: vec![0u32; n],
        val_defined: vec![false; n],
        effects: Vec::new(),
    };
    if !bind_block_sym_params_at(
        &mut arena,
        orig_f,
        &orig_b.params,
        0,
        &mut st.val_map,
        &mut st.val_defined,
    ) {
        return None;
    }
    if !sym_exec_instrs_at(&mut arena, orig_m, &orig_b.instrs, 0, &mut st) {
        return None;
    }
    let c = cond as usize;
    if c >= st.val_map.len() || c >= st.val_defined.len() || !st.val_defined[c] {
        return None;
    }
    let sc = st.val_map[c];
    let sta = match map_sym_ids_at(&st.val_map, &st.val_defined, then_args, 0, Vec::new()) {
        Some(v) => v,
        None => return None,
    };
    let sea = match map_sym_ids_at(&st.val_map, &st.val_defined, else_args, 0, Vec::new()) {
        Some(v) => v,
        None => return None,
    };
    if arena.nodes.len() >= 0xFFFF_FFFF || st.effects.len() >= 0xFFFF_FFFF {
        return None;
    }
    match arena_get_const(&arena, sc) {
        Some((_, cv)) => Some(IrBranchOutcome::ConstantFolded { taken: cv != 0 }),
        None => {
            if then_target == else_target && vec_u32_eq(&sta, &sea) {
                Some(IrBranchOutcome::SameTargetFolded)
            } else {
                Some(IrBranchOutcome::JumpThreaded)
            }
        }
    }
}

fn is_brif_term(term: &TermV2) -> bool {
    match term {
        TermV2::BrIf { .. } => true,
        TermV2::Jump { .. } => false,
        TermV2::Return { .. } => false,
        // A trap has no successors, so it is never a conditional branch.
        TermV2::Trap => false,
    }
}

fn classify_block_brif_rule(
    orig: &ModuleV2,
    orig_f: &FunctionV2,
    orig_b: &BlockV2,
    opt_f: &FunctionV2,
    rule: &OptBlockRule,
) -> Option<IrBranchOutcome> {
    match rule {
        OptBlockRule::Dead => Some(IrBranchOutcome::DeadBlock),
        OptBlockRule::FoldedTrampoline => classify_orig_brif_cond(orig, orig_f, orig_b),
        OptBlockRule::Live { opt_block, .. } => {
            let ob = *opt_block as usize;
            if ob >= opt_f.blocks.len() {
                None
            } else if is_brif_term(&opt_f.blocks[ob].term) {
                Some(IrBranchOutcome::Surviving {
                    opt_block: *opt_block,
                })
            } else {
                match classify_orig_brif_cond(orig, orig_f, orig_b) {
                    Some(IrBranchOutcome::ConstantFolded { taken }) => {
                        Some(IrBranchOutcome::ConstantFolded { taken })
                    }
                    Some(_) => Some(IrBranchOutcome::SameTargetFolded),
                    None => None,
                }
            }
        }
    }
}

fn extract_ir_branches_blocks_at(
    orig: &ModuleV2,
    opt: &ModuleV2,
    fcert: &OptFuncCert,
    fi: usize,
    bi: usize,
    mut out: Vec<IrBranchProvenance>,
) -> Option<Vec<IrBranchProvenance>> {
    let orig_f = &orig.functions[fi];
    let opt_f = &opt.functions[fi];
    if orig_f.blocks.len() >= 0xFFFF_FFFF {
        return None;
    }
    if bi >= orig_f.blocks.len() {
        Some(out)
    } else {
        let orig_b = &orig_f.blocks[bi];
        if !is_brif_term(&orig_b.term) {
            extract_ir_branches_blocks_at(orig, opt, fcert, fi, bi + 1, out)
        } else if bi >= fcert.blocks.len() {
            None
        } else {
            match classify_block_brif_rule(orig, orig_f, orig_b, opt_f, &fcert.blocks[bi]) {
                Some(outcome) => {
                    out.push(IrBranchProvenance {
                        func_idx: fi as u32,
                        orig_block: bi as u32,
                        outcome,
                    });
                    extract_ir_branches_blocks_at(orig, opt, fcert, fi, bi + 1, out)
                }
                None => None,
            }
        }
    }
}

fn extract_ir_branches_funcs_at(
    orig: &ModuleV2,
    opt: &ModuleV2,
    cert: &OptCert,
    fi: usize,
    out: Vec<IrBranchProvenance>,
) -> Option<Vec<IrBranchProvenance>> {
    if fi >= orig.functions.len() {
        Some(out)
    } else if fi >= opt.functions.len() || fi >= cert.funcs.len() {
        None
    } else {
        match extract_ir_branches_blocks_at(orig, opt, &cert.funcs[fi], fi, 0, out) {
            Some(next_out) => extract_ir_branches_funcs_at(orig, opt, cert, fi + 1, next_out),
            None => None,
        }
    }
}

/// Extract the total, verified target-independent Gate 1 branch provenance table covering
/// every `TermV2::BrIf` in `orig` (fail-closed: returns `None` unless `validate_ir_opt` accepts).
pub fn extract_ir_branch_provenance(
    orig: &ModuleV2,
    opt: &ModuleV2,
    cert: &OptCert,
) -> Option<Vec<IrBranchProvenance>> {
    if !validate_ir_opt(orig, opt, cert) || orig.functions.len() >= 0xFFFF_FFFF {
        return None;
    }
    extract_ir_branches_funcs_at(orig, opt, cert, 0, Vec::new())
}
