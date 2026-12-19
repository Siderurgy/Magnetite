use std::collections::{HashMap, HashSet, VecDeque};

use magnetite_ir_v2::{
    eval_binop_v2, eval_cast_v2, mask_val, BinOpV2, BlockV2, CastOp, FunctionV2, InstrV2, IntTy,
    ModuleV2, TermV2,
};
use magnetite_v2_validator::{OptBlockRule, OptCert, OptFuncCert};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum PureKey {
    Binary(u8, u8, u32, u32),
    Cast(u8, u8, u8, u32),
}

#[derive(Clone, Copy, Debug)]
struct BinOrigin {
    op: BinOpV2,
    op_ty: IntTy,
    lhs: u32,
    rhs: u32,
}

#[derive(Clone, Copy, Debug)]
struct CastOrigin {
    op: CastOp,
    src_ty: IntTy,
    dst_ty: IntTy,
    src: u32,
}

fn ty_tag(ty: IntTy) -> u8 {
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

fn binop_tag(op: BinOpV2) -> u8 {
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

fn cast_tag(op: CastOp) -> u8 {
    match op {
        CastOp::ZExt => 0,
        CastOp::SExt => 1,
        CastOp::Trunc => 2,
        CastOp::Bitcast => 3,
    }
}

fn is_comm(op: BinOpV2) -> bool {
    matches!(
        op,
        BinOpV2::Add | BinOpV2::And | BinOpV2::Or | BinOpV2::Xor | BinOpV2::Eq | BinOpV2::Ne
    )
}

fn canonicalize_cmp(op: BinOpV2, lhs: u32, rhs: u32) -> (BinOpV2, u32, u32) {
    match op {
        BinOpV2::GtU => (BinOpV2::LtU, rhs, lhs),
        BinOpV2::GeU => (BinOpV2::LeU, rhs, lhs),
        BinOpV2::GtS => (BinOpV2::LtS, rhs, lhs),
        BinOpV2::GeS => (BinOpV2::LeS, rhs, lhs),
        _ => (op, lhs, rhs),
    }
}

fn resolve(alias: &HashMap<u32, u32>, mut v: u32) -> u32 {
    while let Some(&next) = alias.get(&v) {
        if next == v {
            break;
        }
        v = next;
    }
    v
}

/// Untrusted per-block optimizer:
/// - Copy propagation, constant folding, self-identities;
/// - Swapped-comparison canonicalization (`Gt* -> Lt*`, `Ge* -> Le*`) + commutative
///   operand-order canonicalization for local CSE (`a + b` == `b + a`, `x > y` == `y < x`);
/// - Associative constant reassociation (`(x + c1) + c2`, `(x ^ c1) ^ c2`, `(x & c1) & c2`,
///   `(x | c1) | c2`, `(x + c1) - c2`, `(x - c1) - c2`, `(x - c1) + c2`);
/// - Algebraic variable cancellation (`(x + y) - y -> x`, `(x - y) + y -> x`,
///   `(x ^ y) ^ y -> x`, `(x & y) & y -> x & y`, `(x | y) | y -> x | y`);
/// - Cast collapsing (`Bitcast(Bitcast)`, `Trunc(ZExt/SExt)`, `Trunc(Trunc)`,
///   `ZExt(ZExt)`, `SExt(SExt)`);
/// - Constant-condition & same-target branch folding + backward dead pure code elimination.
///
/// Every transformation produced here is strictly checked by the Lean-verified
/// Gate 1 translation validator (`magnetite_v2_validator::validate_ir_opt`).
fn optimize_block(value_types: &mut Vec<IntTy>, block: &BlockV2) -> BlockV2 {
    let mut alias: HashMap<u32, u32> = HashMap::new();
    let mut consts: HashMap<u32, (IntTy, u64)> = HashMap::new();
    let mut bin_origin: HashMap<u32, BinOrigin> = HashMap::new();
    let mut cast_origin: HashMap<u32, CastOrigin> = HashMap::new();
    let mut cse: HashMap<PureKey, u32> = HashMap::new();
    let mut const_cse: HashMap<(u8, u64), u32> = HashMap::new();
    let mut out_instrs: Vec<InstrV2> = Vec::with_capacity(block.instrs.len());

    let emit_const =
        |dst: u32,
         ty: IntTy,
         val: u64,
         consts: &mut HashMap<u32, (IntTy, u64)>,
         const_cse: &mut HashMap<(u8, u64), u32>,
         alias: &mut HashMap<u32, u32>,
         out_instrs: &mut Vec<InstrV2>| {
            let m = mask_val(ty, val);
            consts.insert(dst, (ty, m));
            if let Some(&prev) = const_cse.get(&(ty_tag(ty), m)) {
                alias.insert(dst, prev);
            } else {
                const_cse.insert((ty_tag(ty), m), dst);
                out_instrs.push(InstrV2::Const { dst, ty, val: m });
            }
        };

    let alloc_const =
        |ty: IntTy,
         val: u64,
         value_types: &mut Vec<IntTy>,
         consts: &mut HashMap<u32, (IntTy, u64)>,
         const_cse: &mut HashMap<(u8, u64), u32>,
         out_instrs: &mut Vec<InstrV2>| -> u32 {
            let m = mask_val(ty, val);
            if let Some(&prev) = const_cse.get(&(ty_tag(ty), m)) {
                return prev;
            }
            let id = value_types.len() as u32;
            value_types.push(ty);
            consts.insert(id, (ty, m));
            const_cse.insert((ty_tag(ty), m), id);
            out_instrs.push(InstrV2::Const {
                dst: id,
                ty,
                val: m,
            });
            id
        };

    for instr in &block.instrs {
        match instr {
            InstrV2::Const { dst, ty, val } => {
                emit_const(
                    *dst,
                    *ty,
                    *val,
                    &mut consts,
                    &mut const_cse,
                    &mut alias,
                    &mut out_instrs,
                );
            }
            InstrV2::Copy { dst, src } => {
                let r = resolve(&alias, *src);
                alias.insert(*dst, r);
                if let Some(&c) = consts.get(&r) {
                    consts.insert(*dst, c);
                }
                if let Some(&bo) = bin_origin.get(&r) {
                    bin_origin.insert(*dst, bo);
                }
                if let Some(&co) = cast_origin.get(&r) {
                    cast_origin.insert(*dst, co);
                }
            }
            InstrV2::Binary {
                dst,
                op: raw_op,
                op_ty,
                lhs: raw_lhs,
                rhs: raw_rhs,
            } => {
                let rl = resolve(&alias, *raw_lhs);
                let rr = resolve(&alias, *raw_rhs);
                let (op, mut l, mut r) = canonicalize_cmp(*raw_op, rl, rr);
                let lc = consts.get(&l).copied();
                let rc = consts.get(&r).copied();
                let res_ty = op.result_ty(*op_ty);

                // 1. Constant folding
                if let (Some((_, a)), Some((_, b))) = (lc, rc) {
                    let folded = mask_val(res_ty, eval_binop_v2(op, *op_ty, a, b));
                    emit_const(
                        *dst,
                        res_ty,
                        folded,
                        &mut consts,
                        &mut const_cse,
                        &mut alias,
                        &mut out_instrs,
                    );
                    continue;
                }

                // 2. Self-identities
                if l == r {
                    match op {
                        BinOpV2::Sub | BinOpV2::Xor => {
                            emit_const(
                                *dst,
                                *op_ty,
                                0,
                                &mut consts,
                                &mut const_cse,
                                &mut alias,
                                &mut out_instrs,
                            );
                            continue;
                        }
                        BinOpV2::And | BinOpV2::Or => {
                            alias.insert(*dst, l);
                            continue;
                        }
                        BinOpV2::Eq
                        | BinOpV2::LeU
                        | BinOpV2::GeU
                        | BinOpV2::LeS
                        | BinOpV2::GeS => {
                            emit_const(
                                *dst,
                                IntTy::U32,
                                1,
                                &mut consts,
                                &mut const_cse,
                                &mut alias,
                                &mut out_instrs,
                            );
                            continue;
                        }
                        BinOpV2::Ne
                        | BinOpV2::LtU
                        | BinOpV2::GtU
                        | BinOpV2::LtS
                        | BinOpV2::GtS => {
                            emit_const(
                                *dst,
                                IntTy::U32,
                                0,
                                &mut consts,
                                &mut const_cse,
                                &mut alias,
                                &mut out_instrs,
                            );
                            continue;
                        }
                        _ => {}
                    }
                }

                // 3. Commutative canonicalization (constant on rhs, else smaller SSA id on lhs)
                let do_swap = is_comm(op)
                    && ((lc.is_some() && rc.is_none()) || (lc.is_none() && rc.is_none() && l > r));
                let (nlc, nrc) = if do_swap {
                    std::mem::swap(&mut l, &mut r);
                    (rc, lc)
                } else {
                    (lc, rc)
                };

                // 4. Algebraic identities + associative constant reassociation with right constant
                if let Some((_, c_raw)) = nrc {
                    let c = mask_val(*op_ty, c_raw);
                    let all_ones = op_ty.mask();
                    let sh = (c as u32) & op_ty.shift_mask();
                    match op {
                        BinOpV2::Add | BinOpV2::Sub | BinOpV2::Xor if c == 0 => {
                            alias.insert(*dst, l);
                            continue;
                        }
                        BinOpV2::Or if c == 0 => {
                            alias.insert(*dst, l);
                            continue;
                        }
                        BinOpV2::Or if c == all_ones => {
                            emit_const(
                                *dst,
                                *op_ty,
                                all_ones,
                                &mut consts,
                                &mut const_cse,
                                &mut alias,
                                &mut out_instrs,
                            );
                            continue;
                        }
                        BinOpV2::And if c == 0 => {
                            emit_const(
                                *dst,
                                *op_ty,
                                0,
                                &mut consts,
                                &mut const_cse,
                                &mut alias,
                                &mut out_instrs,
                            );
                            continue;
                        }
                        BinOpV2::And if c == all_ones => {
                            alias.insert(*dst, l);
                            continue;
                        }
                        BinOpV2::Shl | BinOpV2::ShrU | BinOpV2::ShrS if sh == 0 => {
                            alias.insert(*dst, l);
                            continue;
                        }
                        _ => {}
                    }

                    // Associative constant reassociation: `(x op c1) op c2 -> x op (c1 op c2)`
                    if let Some(bo) = bin_origin.get(&l).copied() {
                        if bo.op_ty == *op_ty {
                            if let Some((_, c1_raw)) = consts.get(&bo.rhs).copied() {
                                let c1 = mask_val(*op_ty, c1_raw);
                                let reassoc: Option<(BinOpV2, u64)> = match (op, bo.op) {
                                    (BinOpV2::Add, BinOpV2::Add) => Some((
                                        BinOpV2::Add,
                                        mask_val(*op_ty, eval_binop_v2(BinOpV2::Add, *op_ty, c1, c)),
                                    )),
                                    (BinOpV2::Xor, BinOpV2::Xor) => Some((
                                        BinOpV2::Xor,
                                        mask_val(*op_ty, eval_binop_v2(BinOpV2::Xor, *op_ty, c1, c)),
                                    )),
                                    (BinOpV2::And, BinOpV2::And) => Some((
                                        BinOpV2::And,
                                        mask_val(*op_ty, eval_binop_v2(BinOpV2::And, *op_ty, c1, c)),
                                    )),
                                    (BinOpV2::Or, BinOpV2::Or) => Some((
                                        BinOpV2::Or,
                                        mask_val(*op_ty, eval_binop_v2(BinOpV2::Or, *op_ty, c1, c)),
                                    )),
                                    (BinOpV2::Sub, BinOpV2::Add) => Some((
                                        BinOpV2::Add,
                                        mask_val(*op_ty, eval_binop_v2(BinOpV2::Sub, *op_ty, c1, c)),
                                    )),
                                    (BinOpV2::Sub, BinOpV2::Sub) => Some((
                                        BinOpV2::Sub,
                                        mask_val(*op_ty, eval_binop_v2(BinOpV2::Add, *op_ty, c1, c)),
                                    )),
                                    (BinOpV2::Add, BinOpV2::Sub) => Some((
                                        BinOpV2::Add,
                                        mask_val(*op_ty, eval_binop_v2(BinOpV2::Sub, *op_ty, c, c1)),
                                    )),
                                    _ => None,
                                };
                                if let Some((new_op, comb)) = reassoc {
                                    if matches!(
                                        new_op,
                                        BinOpV2::Add | BinOpV2::Sub | BinOpV2::Xor | BinOpV2::Or
                                    ) && comb == 0
                                    {
                                        alias.insert(*dst, bo.lhs);
                                        continue;
                                    }
                                    if new_op == BinOpV2::And && comb == 0 {
                                        emit_const(
                                            *dst,
                                            *op_ty,
                                            0,
                                            &mut consts,
                                            &mut const_cse,
                                            &mut alias,
                                            &mut out_instrs,
                                        );
                                        continue;
                                    }
                                    if new_op == BinOpV2::And && comb == all_ones {
                                        alias.insert(*dst, bo.lhs);
                                        continue;
                                    }
                                    if new_op == BinOpV2::Or && comb == all_ones {
                                        emit_const(
                                            *dst,
                                            *op_ty,
                                            all_ones,
                                            &mut consts,
                                            &mut const_cse,
                                            &mut alias,
                                            &mut out_instrs,
                                        );
                                        continue;
                                    }
                                    let cid = alloc_const(
                                        *op_ty,
                                        comb,
                                        value_types,
                                        &mut consts,
                                        &mut const_cse,
                                        &mut out_instrs,
                                    );
                                    let key = PureKey::Binary(
                                        binop_tag(new_op),
                                        ty_tag(*op_ty),
                                        bo.lhs,
                                        cid,
                                    );
                                    if let Some(&prev) = cse.get(&key) {
                                        alias.insert(*dst, prev);
                                        continue;
                                    }
                                    cse.insert(key, *dst);
                                    bin_origin.insert(
                                        *dst,
                                        BinOrigin {
                                            op: new_op,
                                            op_ty: *op_ty,
                                            lhs: bo.lhs,
                                            rhs: cid,
                                        },
                                    );
                                    out_instrs.push(InstrV2::Binary {
                                        dst: *dst,
                                        op: new_op,
                                        op_ty: *op_ty,
                                        lhs: bo.lhs,
                                        rhs: cid,
                                    });
                                    continue;
                                }
                            }
                        }
                    }
                }

                // 5. Left-zero shifts
                if let Some((_, c_raw)) = nlc {
                    if mask_val(*op_ty, c_raw) == 0
                        && matches!(op, BinOpV2::Shl | BinOpV2::ShrU | BinOpV2::ShrS)
                    {
                        emit_const(
                            *dst,
                            *op_ty,
                            0,
                            &mut consts,
                            &mut const_cse,
                            &mut alias,
                            &mut out_instrs,
                        );
                        continue;
                    }
                }

                // 6. Variable algebraic cancellation
                let mut cancelled: Option<u32> = None;
                if let Some(bo) = bin_origin.get(&l).copied() {
                    if bo.op_ty == *op_ty {
                        match (op, bo.op) {
                            (BinOpV2::Sub, BinOpV2::Add) | (BinOpV2::Xor, BinOpV2::Xor) => {
                                if r == bo.rhs {
                                    cancelled = Some(bo.lhs);
                                } else if r == bo.lhs {
                                    cancelled = Some(bo.rhs);
                                }
                            }
                            (BinOpV2::Add, BinOpV2::Sub) => {
                                if r == bo.rhs {
                                    cancelled = Some(bo.lhs);
                                }
                            }
                            (BinOpV2::And, BinOpV2::And) | (BinOpV2::Or, BinOpV2::Or) => {
                                if r == bo.rhs || r == bo.lhs {
                                    cancelled = Some(l);
                                }
                            }
                            _ => {}
                        }
                    }
                }
                if cancelled.is_none() {
                    if let Some(bo) = bin_origin.get(&r).copied() {
                        if bo.op_ty == *op_ty {
                            match (op, bo.op) {
                                (BinOpV2::Add, BinOpV2::Sub) => {
                                    if l == bo.rhs {
                                        cancelled = Some(bo.lhs);
                                    }
                                }
                                (BinOpV2::Xor, BinOpV2::Xor) => {
                                    if l == bo.rhs {
                                        cancelled = Some(bo.lhs);
                                    } else if l == bo.lhs {
                                        cancelled = Some(bo.rhs);
                                    }
                                }
                                (BinOpV2::And, BinOpV2::And) | (BinOpV2::Or, BinOpV2::Or) => {
                                    if l == bo.rhs || l == bo.lhs {
                                        cancelled = Some(r);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                if let Some(target_id) = cancelled {
                    alias.insert(*dst, target_id);
                    if let Some(&bo) = bin_origin.get(&target_id) {
                        bin_origin.insert(*dst, bo);
                    }
                    if let Some(&co) = cast_origin.get(&target_id) {
                        cast_origin.insert(*dst, co);
                    }
                    continue;
                }

                // 7. Local CSE
                let key = PureKey::Binary(binop_tag(op), ty_tag(*op_ty), l, r);
                if let Some(&prev) = cse.get(&key) {
                    alias.insert(*dst, prev);
                    continue;
                }
                cse.insert(key, *dst);
                bin_origin.insert(
                    *dst,
                    BinOrigin {
                        op,
                        op_ty: *op_ty,
                        lhs: l,
                        rhs: r,
                    },
                );
                out_instrs.push(InstrV2::Binary {
                    dst: *dst,
                    op,
                    op_ty: *op_ty,
                    lhs: l,
                    rhs: r,
                });
            }
            InstrV2::Cast {
                dst,
                op,
                src_ty,
                dst_ty,
                src,
            } => {
                let mut cur_op = *op;
                let mut cur_src_ty = *src_ty;
                let mut s = resolve(&alias, *src);
                if let Some((_, v)) = consts.get(&s).copied() {
                    let folded = mask_val(*dst_ty, eval_cast_v2(cur_op, cur_src_ty, *dst_ty, v));
                    emit_const(
                        *dst,
                        *dst_ty,
                        folded,
                        &mut consts,
                        &mut const_cse,
                        &mut alias,
                        &mut out_instrs,
                    );
                    continue;
                }
                if cur_op == CastOp::Bitcast && cur_src_ty == *dst_ty {
                    alias.insert(*dst, s);
                    continue;
                }
                if let Some(co) = cast_origin.get(&s).copied() {
                    if co.dst_ty == cur_src_ty {
                        if cur_op == CastOp::Trunc
                            && matches!(co.op, CastOp::ZExt | CastOp::SExt)
                            && co.src_ty == *dst_ty
                        {
                            alias.insert(*dst, co.src);
                            continue;
                        }
                        if cur_op == CastOp::Bitcast
                            && co.op == CastOp::Bitcast
                            && co.src_ty == *dst_ty
                        {
                            alias.insert(*dst, co.src);
                            continue;
                        }
                        if cur_op == CastOp::Trunc
                            && co.op == CastOp::Trunc
                            && dst_ty.bit_width() < cur_src_ty.bit_width()
                            && cur_src_ty.bit_width() < co.src_ty.bit_width()
                        {
                            cur_src_ty = co.src_ty;
                            s = co.src;
                        } else if cur_op == CastOp::ZExt
                            && co.op == CastOp::ZExt
                            && co.src_ty.bit_width() < cur_src_ty.bit_width()
                            && cur_src_ty.bit_width() < dst_ty.bit_width()
                        {
                            cur_src_ty = co.src_ty;
                            s = co.src;
                        } else if cur_op == CastOp::SExt
                            && co.op == CastOp::SExt
                            && co.src_ty.bit_width() < cur_src_ty.bit_width()
                            && cur_src_ty.bit_width() < dst_ty.bit_width()
                        {
                            cur_src_ty = co.src_ty;
                            s = co.src;
                        }
                        let _ = &mut cur_op;
                    }
                }
                let key = PureKey::Cast(
                    cast_tag(cur_op),
                    ty_tag(cur_src_ty),
                    ty_tag(*dst_ty),
                    s,
                );
                if let Some(&prev) = cse.get(&key) {
                    alias.insert(*dst, prev);
                    continue;
                }
                cse.insert(key, *dst);
                cast_origin.insert(
                    *dst,
                    CastOrigin {
                        op: cur_op,
                        src_ty: cur_src_ty,
                        dst_ty: *dst_ty,
                        src: s,
                    },
                );
                out_instrs.push(InstrV2::Cast {
                    dst: *dst,
                    op: cur_op,
                    src_ty: cur_src_ty,
                    dst_ty: *dst_ty,
                    src: s,
                });
            }
            InstrV2::Load {
                dst,
                width,
                signed,
                dst_ty,
                addr,
            } => {
                out_instrs.push(InstrV2::Load {
                    dst: *dst,
                    width: *width,
                    signed: *signed,
                    dst_ty: *dst_ty,
                    addr: resolve(&alias, *addr),
                });
            }
            InstrV2::Store { width, addr, val } => {
                out_instrs.push(InstrV2::Store {
                    width: *width,
                    addr: resolve(&alias, *addr),
                    val: resolve(&alias, *val),
                });
            }
            InstrV2::Call { dst, callee, args } => {
                let rargs = args.iter().map(|&a| resolve(&alias, a)).collect();
                out_instrs.push(InstrV2::Call {
                    dst: *dst,
                    callee: *callee,
                    args: rargs,
                });
            }
        }
    }

    // Rewrite & fold terminator
    let opt_term = match &block.term {
        TermV2::Jump { target, args } => TermV2::Jump {
            target: *target,
            args: args.iter().map(|&a| resolve(&alias, a)).collect(),
        },
        TermV2::BrIf {
            cond,
            then_target,
            then_args,
            else_target,
            else_args,
        } => {
            let rc = resolve(&alias, *cond);
            let rta: Vec<u32> = then_args.iter().map(|&a| resolve(&alias, a)).collect();
            let rea: Vec<u32> = else_args.iter().map(|&a| resolve(&alias, a)).collect();
            if let Some((_, cv)) = consts.get(&rc).copied() {
                if cv != 0 {
                    TermV2::Jump {
                        target: *then_target,
                        args: rta,
                    }
                } else {
                    TermV2::Jump {
                        target: *else_target,
                        args: rea,
                    }
                }
            } else if then_target == else_target && rta == rea {
                TermV2::Jump {
                    target: *then_target,
                    args: rta,
                }
            } else {
                TermV2::BrIf {
                    cond: rc,
                    then_target: *then_target,
                    then_args: rta,
                    else_target: *else_target,
                    else_args: rea,
                }
            }
        }
        // A trap has no operands and no successors, so there is nothing to rewrite or fold.
        TermV2::Trap => TermV2::Trap,
        TermV2::Return { val } => TermV2::Return {
            val: resolve(&alias, *val),
        },
    };

    // Dead pure instruction elimination (backward liveness pass over `out_instrs`)
    let mut live: HashSet<u32> = HashSet::new();
    match &opt_term {
        TermV2::Jump { args, .. } => {
            for &a in args {
                live.insert(a);
            }
        }
        TermV2::BrIf {
            cond,
            then_args,
            else_args,
            ..
        } => {
            live.insert(*cond);
            for &a in then_args {
                live.insert(a);
            }
            for &a in else_args {
                live.insert(a);
            }
        }
        TermV2::Trap => {}
        TermV2::Return { val } => {
            live.insert(*val);
        }
    }

    let mut kept_rev: Vec<InstrV2> = Vec::with_capacity(out_instrs.len());
    for instr in out_instrs.into_iter().rev() {
        match &instr {
            InstrV2::Const { dst, .. } => {
                if live.contains(dst) {
                    kept_rev.push(instr);
                }
            }
            InstrV2::Copy { dst, src } => {
                if live.contains(dst) {
                    live.insert(*src);
                    kept_rev.push(instr);
                }
            }
            InstrV2::Binary { dst, lhs, rhs, .. } => {
                if live.contains(dst) {
                    live.insert(*lhs);
                    live.insert(*rhs);
                    kept_rev.push(instr);
                }
            }
            InstrV2::Cast { dst, src, .. } => {
                if live.contains(dst) {
                    live.insert(*src);
                    kept_rev.push(instr);
                }
            }
            // Effectful instructions are always retained
            InstrV2::Load { addr, .. } => {
                live.insert(*addr);
                kept_rev.push(instr);
            }
            InstrV2::Store { addr, val, .. } => {
                live.insert(*addr);
                live.insert(*val);
                kept_rev.push(instr);
            }
            InstrV2::Call { args, .. } => {
                for &a in args {
                    live.insert(a);
                }
                kept_rev.push(instr);
            }
        }
    }
    kept_rev.reverse();

    BlockV2 {
        params: block.params.clone(),
        instrs: kept_rev,
        term: opt_term,
    }
}

/// Collect constants defined directly by `InstrV2::Const` in a block.
fn collect_block_consts(b: &BlockV2) -> HashMap<u32, (IntTy, u64)> {
    let mut map = HashMap::new();
    for ins in &b.instrs {
        if let InstrV2::Const { dst, ty, val } = ins {
            map.insert(*dst, (*ty, mask_val(*ty, *val)));
        }
    }
    map
}

/// Thread a single outgoing edge `(target, args)` through zero or more empty trampoline blocks
/// (either unconditional `Jump` trampolines or value-specialized `BrIf` trampolines whose
/// condition becomes a known constant along this edge).
///
/// Returns `(final_orig_target, final_args, hops_traversed)`.
fn thread_edge(
    opt_blocks: &[BlockV2],
    src_consts: &HashMap<u32, (IntTy, u64)>,
    mut target: u32,
    mut args: Vec<u32>,
) -> (u32, Vec<u32>, Vec<u32>) {
    let mut hops: Vec<u32> = Vec::new();
    let mut visited: HashSet<u32> = HashSet::new();
    loop {
        // Never thread through entry block 0 or form a cycle.
        if target == 0 || !visited.insert(target) {
            break;
        }
        let Some(tb) = opt_blocks.get(target as usize) else {
            break;
        };
        if !tb.instrs.is_empty() || tb.params.len() != args.len() {
            break;
        }
        let subst = |v: u32| -> Option<u32> {
            tb.params
                .iter()
                .position(|&p| p == v)
                .map(|idx| args[idx])
        };
        match &tb.term {
            TermV2::Jump {
                target: next_t,
                args: next_args,
            } => {
                let mut mapped = Vec::with_capacity(next_args.len());
                let mut ok = true;
                for &a in next_args {
                    if let Some(ma) = subst(a) {
                        mapped.push(ma);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    break;
                }
                hops.push(target);
                target = *next_t;
                args = mapped;
            }
            TermV2::BrIf {
                cond,
                then_target,
                then_args,
                else_target,
                else_args,
            } => {
                // Value-specialized jump threading: if incoming edge passes a known constant
                // for `cond`, thread straight to the statically selected successor!
                let Some(src_cond) = subst(*cond) else {
                    break;
                };
                let Some(&(_, cv)) = src_consts.get(&src_cond) else {
                    break;
                };
                let (chosen_t, chosen_args) = if cv != 0 {
                    (*then_target, then_args)
                } else {
                    (*else_target, else_args)
                };
                let mut mapped = Vec::with_capacity(chosen_args.len());
                let mut ok = true;
                for &a in chosen_args {
                    if let Some(ma) = subst(a) {
                        mapped.push(ma);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    break;
                }
                hops.push(target);
                target = chosen_t;
                args = mapped;
            }
            // Nothing to thread through: a trap block never continues to a successor.
            TermV2::Trap => break,
            TermV2::Return { .. } => break,
        }
    }
    (target, args, hops)
}

/// Optimize a single function:
///   1. Per-block intra-block CSE / copy / algebraic / reassociation / cast / constant-branch pass.
///   2. Jump threading through empty and value-specialized trampoline blocks.
///   3. Reachability analysis from block 0, dead-block & folded-trampoline elimination, and dense
///      block renumbering, producing the exact `OptFuncCert` witness for Gate 1.
fn optimize_function_with_cert(orig_f: &FunctionV2) -> (FunctionV2, OptFuncCert) {
    let mut value_types = orig_f.value_types.clone();

    // Pass 1: per-block algebraic/CSE/DCE/const-branch optimization
    let pre_blocks: Vec<BlockV2> = orig_f
        .blocks
        .iter()
        .map(|b| optimize_block(&mut value_types, b))
        .collect();

    // Pass 2: jump threading on outgoing edges of every block
    let mut threaded_blocks: Vec<BlockV2> = Vec::with_capacity(pre_blocks.len());
    let mut edge1_hops_all: Vec<Vec<u32>> = vec![Vec::new(); pre_blocks.len()];
    let mut edge2_hops_all: Vec<Vec<u32>> = vec![Vec::new(); pre_blocks.len()];

    for (bi, b) in pre_blocks.iter().enumerate() {
        let src_consts = collect_block_consts(b);
        let new_term = match &b.term {
            TermV2::Trap => TermV2::Trap,
            TermV2::Return { val } => TermV2::Return { val: *val },
            TermV2::Jump { target, args } => {
                let (dest, dargs, hops) = thread_edge(&pre_blocks, &src_consts, *target, args.clone());
                edge1_hops_all[bi] = hops;
                TermV2::Jump {
                    target: dest,
                    args: dargs,
                }
            }
            TermV2::BrIf {
                cond,
                then_target,
                then_args,
                else_target,
                else_args,
            } => {
                let (tt, ta, h1) =
                    thread_edge(&pre_blocks, &src_consts, *then_target, then_args.clone());
                let (et, ea, h2) =
                    thread_edge(&pre_blocks, &src_consts, *else_target, else_args.clone());
                edge1_hops_all[bi] = h1;
                edge2_hops_all[bi] = h2;
                if tt == et && ta == ea {
                    TermV2::Jump {
                        target: tt,
                        args: ta,
                    }
                } else {
                    TermV2::BrIf {
                        cond: *cond,
                        then_target: tt,
                        then_args: ta,
                        else_target: et,
                        else_args: ea,
                    }
                }
            }
        };
        // Re-run local DCE if a BrIf folded to Jump (e.g. its condition became dead!).
        let mut updated = BlockV2 {
            params: b.params.clone(),
            instrs: b.instrs.clone(),
            term: new_term,
        };
        if (matches!(b.term, TermV2::BrIf { .. }) && matches!(updated.term, TermV2::Jump { .. }))
            || !edge1_hops_all[bi].is_empty()
            || !edge2_hops_all[bi].is_empty()
        {
            updated = optimize_block(&mut value_types, &updated);
        }
        threaded_blocks.push(updated);
    }

    // Pass 3: reachability from block 0 on the post-threading CFG
    let n_blocks = threaded_blocks.len();
    let mut reachable = vec![false; n_blocks];
    let mut queue = VecDeque::new();
    if n_blocks > 0 {
        reachable[0] = true;
        queue.push_back(0usize);
    }
    while let Some(u) = queue.pop_front() {
        match &threaded_blocks[u].term {
            TermV2::Jump { target, .. } => {
                let t = *target as usize;
                if t < n_blocks && !reachable[t] {
                    reachable[t] = true;
                    queue.push_back(t);
                }
            }
            TermV2::BrIf {
                then_target,
                else_target,
                ..
            } => {
                let t1 = *then_target as usize;
                let t2 = *else_target as usize;
                if t1 < n_blocks && !reachable[t1] {
                    reachable[t1] = true;
                    queue.push_back(t1);
                }
                if t2 < n_blocks && !reachable[t2] {
                    reachable[t2] = true;
                    queue.push_back(t2);
                }
            }
            TermV2::Trap => {}
            TermV2::Return { .. } => {}
        }
    }

    // Track which unreachable blocks were traversed as trampolines by reachable blocks.
    let mut used_as_hop = vec![false; n_blocks];
    for bi in 0..n_blocks {
        if reachable[bi] {
            for &h in &edge1_hops_all[bi] {
                if (h as usize) < n_blocks {
                    used_as_hop[h as usize] = true;
                }
            }
            for &h in &edge2_hops_all[bi] {
                if (h as usize) < n_blocks {
                    used_as_hop[h as usize] = true;
                }
            }
        }
    }

    // Dense renumbering of reachable blocks (`0 -> 0` preserved).
    let mut orig_to_opt: Vec<Option<u32>> = vec![None; n_blocks];
    let mut next_opt_idx: u32 = 0;
    for bi in 0..n_blocks {
        if reachable[bi] {
            orig_to_opt[bi] = Some(next_opt_idx);
            next_opt_idx += 1;
        }
    }

    let mut opt_blocks: Vec<BlockV2> = Vec::with_capacity(next_opt_idx as usize);
    let mut rules: Vec<OptBlockRule> = Vec::with_capacity(n_blocks);

    for bi in 0..n_blocks {
        if let Some(opt_idx) = orig_to_opt[bi] {
            let tb = &threaded_blocks[bi];
            let remapped_term = match &tb.term {
                TermV2::Trap => TermV2::Trap,
                TermV2::Return { val } => TermV2::Return { val: *val },
                TermV2::Jump { target, args } => TermV2::Jump {
                    target: orig_to_opt[*target as usize].unwrap_or(0),
                    args: args.clone(),
                },
                TermV2::BrIf {
                    cond,
                    then_target,
                    then_args,
                    else_target,
                    else_args,
                } => TermV2::BrIf {
                    cond: *cond,
                    then_target: orig_to_opt[*then_target as usize].unwrap_or(0),
                    then_args: then_args.clone(),
                    else_target: orig_to_opt[*else_target as usize].unwrap_or(0),
                    else_args: else_args.clone(),
                },
            };
            opt_blocks.push(BlockV2 {
                params: tb.params.clone(),
                instrs: tb.instrs.clone(),
                term: remapped_term,
            });
            rules.push(OptBlockRule::Live {
                opt_block: opt_idx,
                edge1_hops: edge1_hops_all[bi].clone(),
                edge2_hops: edge2_hops_all[bi].clone(),
            });
        } else if used_as_hop[bi] {
            rules.push(OptBlockRule::FoldedTrampoline);
        } else {
            rules.push(OptBlockRule::Dead);
        }
    }

    (
        FunctionV2 {
            name: orig_f.name.clone(),
            value_types,
            param_count: orig_f.param_count,
            ret_ty: orig_f.ret_ty,
            blocks: opt_blocks,
        },
        OptFuncCert { blocks: rules },
    )
}

/// Run untrusted IR + CFG optimization passes across all functions in `m`, producing both
/// the optimized `ModuleV2` and its untrusted Gate 1 witness `OptCert`.
pub fn optimize_v2_module_with_cert(m: &ModuleV2) -> (ModuleV2, OptCert) {
    let mut opt_funcs = Vec::with_capacity(m.functions.len());
    let mut cert_funcs = Vec::with_capacity(m.functions.len());
    for f in &m.functions {
        let (of, fc) = optimize_function_with_cert(f);
        opt_funcs.push(of);
        cert_funcs.push(fc);
    }
    (
        ModuleV2 {
            version: m.version,
            feature_flags: m.feature_flags,
            mem_size: m.mem_size,
            entry_func: m.entry_func,
            functions: opt_funcs,
        },
        OptCert { funcs: cert_funcs },
    )
}

/// Convenience wrapper returning only the optimized `ModuleV2`.
pub fn optimize_v2_module(m: &ModuleV2) -> ModuleV2 {
    optimize_v2_module_with_cert(m).0
}
