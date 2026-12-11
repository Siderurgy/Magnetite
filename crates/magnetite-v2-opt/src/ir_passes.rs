use std::collections::{HashMap, HashSet};

use magnetite_ir_v2::{
    eval_binop_v2, eval_cast_v2, mask_val, BinOpV2, BlockV2, CastOp, FunctionV2, InstrV2, IntTy,
    ModuleV2, TermV2,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum PureKey {
    Binary(u8, u8, u32, u32),
    Cast(u8, u8, u8, u32),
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

fn resolve(alias: &HashMap<u32, u32>, mut v: u32) -> u32 {
    while let Some(&next) = alias.get(&v) {
        if next == v {
            break;
        }
        v = next;
    }
    v
}

/// Untrusted per-block optimizer: copy propagation, constant folding, algebraic
/// identities, CSE, constant-condition branch folding, and dead pure code elimination.
///
/// Every transformation produced here is subsequently checked by the Lean-verified
/// Gate 1 translation validator (`magnetite_v2_validator::validate_ir_opt`).
fn optimize_block(f: &FunctionV2, block: &BlockV2) -> BlockV2 {
    let mut alias: HashMap<u32, u32> = HashMap::new();
    let mut consts: HashMap<u32, (IntTy, u64)> = HashMap::new();
    let mut cast_origin: HashMap<u32, (CastOp, IntTy, u32)> = HashMap::new();
    let mut cse: HashMap<PureKey, u32> = HashMap::new();
    let mut out_instrs: Vec<InstrV2> = Vec::with_capacity(block.instrs.len());

    for instr in &block.instrs {
        match instr {
            InstrV2::Const { dst, ty, val } => {
                let m = mask_val(*ty, *val);
                consts.insert(*dst, (*ty, m));
                out_instrs.push(InstrV2::Const {
                    dst: *dst,
                    ty: *ty,
                    val: m,
                });
            }
            InstrV2::Copy { dst, src } => {
                let r = resolve(&alias, *src);
                alias.insert(*dst, r);
                if let Some(&c) = consts.get(&r) {
                    consts.insert(*dst, c);
                }
                if let Some(&co) = cast_origin.get(&r) {
                    cast_origin.insert(*dst, co);
                }
            }
            InstrV2::Binary {
                dst,
                op,
                op_ty,
                lhs,
                rhs,
            } => {
                let mut l = resolve(&alias, *lhs);
                let mut r = resolve(&alias, *rhs);
                let lc = consts.get(&l).copied();
                let rc = consts.get(&r).copied();
                let res_ty = op.result_ty(*op_ty);

                // 1. Constant folding
                if let (Some((_, a)), Some((_, b))) = (lc, rc) {
                    let folded = mask_val(res_ty, eval_binop_v2(*op, *op_ty, a, b));
                    consts.insert(*dst, (res_ty, folded));
                    out_instrs.push(InstrV2::Const {
                        dst: *dst,
                        ty: res_ty,
                        val: folded,
                    });
                    continue;
                }

                // 2. Self-identities
                if l == r {
                    match op {
                        BinOpV2::Sub | BinOpV2::Xor => {
                            consts.insert(*dst, (*op_ty, 0));
                            out_instrs.push(InstrV2::Const {
                                dst: *dst,
                                ty: *op_ty,
                                val: 0,
                            });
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
                            consts.insert(*dst, (IntTy::U32, 1));
                            out_instrs.push(InstrV2::Const {
                                dst: *dst,
                                ty: IntTy::U32,
                                val: 1,
                            });
                            continue;
                        }
                        BinOpV2::Ne
                        | BinOpV2::LtU
                        | BinOpV2::GtU
                        | BinOpV2::LtS
                        | BinOpV2::GtS => {
                            consts.insert(*dst, (IntTy::U32, 0));
                            out_instrs.push(InstrV2::Const {
                                dst: *dst,
                                ty: IntTy::U32,
                                val: 0,
                            });
                            continue;
                        }
                        _ => {}
                    }
                }

                // 3. Commutative canonicalization (constant on rhs)
                let (nlc, nrc) = if is_comm(*op) && lc.is_some() && rc.is_none() {
                    std::mem::swap(&mut l, &mut r);
                    (rc, lc)
                } else {
                    (lc, rc)
                };

                // 4. Algebraic identities with right constant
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
                            consts.insert(*dst, (*op_ty, all_ones));
                            out_instrs.push(InstrV2::Const {
                                dst: *dst,
                                ty: *op_ty,
                                val: all_ones,
                            });
                            continue;
                        }
                        BinOpV2::And if c == 0 => {
                            consts.insert(*dst, (*op_ty, 0));
                            out_instrs.push(InstrV2::Const {
                                dst: *dst,
                                ty: *op_ty,
                                val: 0,
                            });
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
                }

                // 5. Left-zero shifts
                if let Some((_, c_raw)) = nlc {
                    if mask_val(*op_ty, c_raw) == 0
                        && matches!(op, BinOpV2::Shl | BinOpV2::ShrU | BinOpV2::ShrS)
                    {
                        consts.insert(*dst, (*op_ty, 0));
                        out_instrs.push(InstrV2::Const {
                            dst: *dst,
                            ty: *op_ty,
                            val: 0,
                        });
                        continue;
                    }
                }

                // 6. Local CSE
                let key = PureKey::Binary(binop_tag(*op), ty_tag(*op_ty), l, r);
                if let Some(&prev) = cse.get(&key) {
                    alias.insert(*dst, prev);
                    continue;
                }
                cse.insert(key, *dst);
                out_instrs.push(InstrV2::Binary {
                    dst: *dst,
                    op: *op,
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
                let s = resolve(&alias, *src);
                if let Some((_, v)) = consts.get(&s).copied() {
                    let folded = mask_val(*dst_ty, eval_cast_v2(*op, *src_ty, *dst_ty, v));
                    consts.insert(*dst, (*dst_ty, folded));
                    out_instrs.push(InstrV2::Const {
                        dst: *dst,
                        ty: *dst_ty,
                        val: folded,
                    });
                    continue;
                }
                if *op == CastOp::Bitcast && *src_ty == *dst_ty {
                    alias.insert(*dst, s);
                    continue;
                }
                if *op == CastOp::Trunc {
                    if let Some(&(inner_op, inner_src_ty, inner_src)) = cast_origin.get(&s) {
                        if matches!(inner_op, CastOp::ZExt | CastOp::SExt)
                            && inner_src_ty == *dst_ty
                        {
                            alias.insert(*dst, inner_src);
                            continue;
                        }
                    }
                }
                let key = PureKey::Cast(cast_tag(*op), ty_tag(*src_ty), ty_tag(*dst_ty), s);
                if let Some(&prev) = cse.get(&key) {
                    alias.insert(*dst, prev);
                    continue;
                }
                cse.insert(key, *dst);
                cast_origin.insert(*dst, (*op, *src_ty, s));
                out_instrs.push(InstrV2::Cast {
                    dst: *dst,
                    op: *op,
                    src_ty: *src_ty,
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

    let _ = f;
    BlockV2 {
        params: block.params.clone(),
        instrs: kept_rev,
        term: opt_term,
    }
}

/// Run untrusted IR optimization passes across all functions in `m`.
pub fn optimize_v2_module(m: &ModuleV2) -> ModuleV2 {
    let functions = m
        .functions
        .iter()
        .map(|f| FunctionV2 {
            name: f.name.clone(),
            value_types: f.value_types.clone(),
            param_count: f.param_count,
            ret_ty: f.ret_ty,
            blocks: f.blocks.iter().map(|b| optimize_block(f, b)).collect(),
        })
        .collect();
    ModuleV2 {
        version: m.version,
        feature_flags: m.feature_flags,
        mem_size: m.mem_size,
        entry_func: m.entry_func,
        functions,
    }
}
