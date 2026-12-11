use alloc::vec;
use alloc::vec::Vec;
use magnetite_ir_v2::{
    eval_binop_v2, eval_cast_v2, mask_val, validate_v2_module, BinOpV2, BlockV2, CastOp,
    FunctionV2, InstrV2, IntTy, MemWidth, ModuleV2, TermV2,
};

/// Canonical hash-consed symbolic expression node for Gate 1 IR translation validation.
#[derive(Clone, Debug, PartialEq, Eq)]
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

fn arena_get_const(arena: &SymArena, id: u32) -> Option<(IntTy, u64)> {
    let i = id as usize;
    if i >= arena.nodes.len() {
        None
    } else {
        match &arena.nodes[i] {
            SymNode::Const { ty, val } => Some((*ty, *val)),
            _ => None,
        }
    }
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

enum SymBinPlan {
    Existing(u32),
    Const { ty: IntTy, val: u64 },
    Node { op: BinOpV2, op_ty: IntTy, lhs: u32, rhs: u32 },
}

fn plan_sym_binary(
    nodes: &[SymNode],
    op: BinOpV2,
    op_ty: IntTy,
    lhs: u32,
    rhs: u32,
) -> SymBinPlan {
    let lc = if (lhs as usize) < nodes.len() {
        match &nodes[lhs as usize] {
            SymNode::Const { ty, val } => Some((*ty, *val)),
            _ => None,
        }
    } else {
        None
    };
    let rc = if (rhs as usize) < nodes.len() {
        match &nodes[rhs as usize] {
            SymNode::Const { ty, val } => Some((*ty, *val)),
            _ => None,
        }
    } else {
        None
    };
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

    let (nl, nr, nlc, nrc) = if is_comm_binop(op) && lc.is_some() && rc.is_none() {
        (rhs, lhs, rc, lc)
    } else {
        (lhs, rhs, lc, rc)
    };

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

    SymBinPlan::Node {
        op,
        op_ty,
        lhs: nl,
        rhs: nr,
    }
}

/// Canonicalize and intern a binary operation, validating constant folding,
/// algebraic identities, commutativity-with-constant normalization, and self-comparisons.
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

/// Canonicalize and intern an integer conversion (constant folding + identity elimination).
pub fn mk_sym_cast(
    arena: &mut SymArena,
    op: CastOp,
    src_ty: IntTy,
    dst_ty: IntTy,
    src: u32,
) -> u32 {
    if let Some((_, v)) = arena_get_const(arena, src) {
        let folded = eval_cast_v2(op, src_ty, dst_ty, v);
        return arena_intern(
            arena,
            SymNode::Const {
                ty: dst_ty,
                val: mask_val(dst_ty, folded),
            },
        );
    }
    if op == CastOp::Bitcast && src_ty == dst_ty {
        return src;
    }
    // Trunc(ZExt(x : T -> U) : U -> T) == x, and Trunc(SExt(x : T -> U) : U -> T) == x
    if op == CastOp::Trunc {
        let si = src as usize;
        if si < arena.nodes.len() {
            if let SymNode::Cast {
                op: inner_op,
                src_ty: inner_src_ty,
                src: inner_src,
                ..
            } = arena.nodes[si]
            {
                if (inner_op == CastOp::ZExt || inner_op == CastOp::SExt)
                    && inner_src_ty == dst_ty
                {
                    return inner_src;
                }
            }
        }
    }
    arena_intern(
        arena,
        SymNode::Cast {
            op,
            src_ty,
            dst_ty,
            src,
        },
    )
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
    if !sym_exec_instrs_at(arena, m, &block.instrs, 0, &mut st) {
        return None;
    }
    let term = match &block.term {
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

fn validate_opt_block_pair(
    orig_m: &ModuleV2,
    orig_f: &FunctionV2,
    orig_b: &BlockV2,
    opt_m: &ModuleV2,
    opt_f: &FunctionV2,
    opt_b: &BlockV2,
) -> bool {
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
    let (opt_eff, opt_term) = match sym_exec_block(&mut arena, opt_m, opt_f, opt_b) {
        Some(res) => res,
        None => return false,
    };
    arena.nodes.len() < 0xFFFF_FFFF
        && orig_eff.len() < 0xFFFF_FFFF
        && sym_effects_eq(&orig_eff, &opt_eff)
        && canon_term_eq(&orig_term, &opt_term)
}

fn validate_opt_blocks_at(
    orig_m: &ModuleV2,
    orig_f: &FunctionV2,
    opt_m: &ModuleV2,
    opt_f: &FunctionV2,
    bi: usize,
) -> bool {
    if bi >= orig_f.blocks.len() {
        true
    } else if bi >= opt_f.blocks.len() {
        false
    } else if !validate_opt_block_pair(
        orig_m,
        orig_f,
        &orig_f.blocks[bi],
        opt_m,
        opt_f,
        &opt_f.blocks[bi],
    ) {
        false
    } else {
        validate_opt_blocks_at(orig_m, orig_f, opt_m, opt_f, bi + 1)
    }
}

fn validate_opt_funcs_at(orig_m: &ModuleV2, opt_m: &ModuleV2, fi: usize) -> bool {
    if fi >= orig_m.functions.len() {
        true
    } else if fi >= opt_m.functions.len() {
        false
    } else {
        let orig_f = &orig_m.functions[fi];
        let opt_f = &opt_m.functions[fi];
        if orig_f.param_count != opt_f.param_count
            || orig_f.ret_ty != opt_f.ret_ty
            || orig_f.blocks.len() != opt_f.blocks.len()
        {
            false
        } else if !validate_opt_blocks_at(orig_m, orig_f, opt_m, opt_f, 0) {
            false
        } else {
            validate_opt_funcs_at(orig_m, opt_m, fi + 1)
        }
    }
}

/// Gate 1 — Verified MiniIR v2 IR Optimizer Translation Validator.
///
/// Validates that `opt` is a semantically equivalent optimization of `orig`
/// (constant folding, algebraic simplifications, copy propagation, CSE, DCE,
/// cast simplification, and constant/same-target branch folding) across all
/// functions, loops, calls, linear memory accesses, and integer widths.
pub fn validate_ir_opt(orig: &ModuleV2, opt: &ModuleV2) -> bool {
    if !validate_v2_module(orig) || !validate_v2_module(opt) {
        return false;
    }
    if orig.mem_size != opt.mem_size
        || orig.entry_func != opt.entry_func
        || orig.functions.len() != opt.functions.len()
    {
        return false;
    }
    validate_opt_funcs_at(orig, opt, 0)
}
