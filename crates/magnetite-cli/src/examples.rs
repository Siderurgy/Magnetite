//! Curated Milestone 1 MiniIR v1 benchmark and verification modules.

use magnetite_ir::{BinOp, Expr, Function, Module, MINI_IR_VERSION};

fn bin(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    Expr::Binary {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
}

fn let_local(index: u32, value: Expr, body: Expr) -> Expr {
    Expr::LocalLet {
        index,
        value: Box::new(value),
        body: Box::new(body),
    }
}

fn if_else(cond: Expr, then_branch: Expr, else_branch: Expr) -> Expr {
    Expr::IfElse {
        cond: Box::new(cond),
        then_branch: Box::new(then_branch),
        else_branch: Box::new(else_branch),
    }
}

/// 0-parameter pure constant module exercising signed LEB128 boundary constants.
pub fn sample_const_answer() -> Module {
    Module {
        version: MINI_IR_VERSION,
        feature_flags: 0,
        functions: vec![Function {
            name: b"const_answer".to_vec(),
            param_count: 0,
            local_count: 0,
            result_count: 1,
            body: Expr::Const(0xDEAD_BEEF),
        }],
    }
}

/// 2-parameter wrapping arithmetic module (`(a + b) - 7`).
pub fn sample_add_sub() -> Module {
    Module {
        version: MINI_IR_VERSION,
        feature_flags: 0,
        functions: vec![Function {
            name: b"add_sub".to_vec(),
            param_count: 2,
            local_count: 0,
            result_count: 1,
            body: bin(
                BinOp::Sub,
                bin(BinOp::Add, Expr::LocalGet(0), Expr::LocalGet(1)),
                Expr::Const(7),
            ),
        }],
    }
}

/// 3-parameter bitwise mixing kernel exercising `And`, `Or`, `Xor`, `Shl`, `ShrU`,
/// and extra zero-initialized local slots updated with `LocalLet`.
pub fn sample_bitwise_mix() -> Module {
    // local 3 = (p0 ^ p1) << (p2 & 31)
    // local 4 = (p0 & p1) | (p2 >> 3)
    // return (local 3) + (local 4)
    let body = let_local(
        3,
        bin(
            BinOp::Shl,
            bin(BinOp::Xor, Expr::LocalGet(0), Expr::LocalGet(1)),
            bin(BinOp::And, Expr::LocalGet(2), Expr::Const(31)),
        ),
        let_local(
            4,
            bin(
                BinOp::Or,
                bin(BinOp::And, Expr::LocalGet(0), Expr::LocalGet(1)),
                bin(BinOp::ShrU, Expr::LocalGet(2), Expr::Const(3)),
            ),
            bin(BinOp::Add, Expr::LocalGet(3), Expr::LocalGet(4)),
        ),
    );
    Module {
        version: MINI_IR_VERSION,
        feature_flags: 0,
        functions: vec![Function {
            name: b"bitwise_mix".to_vec(),
            param_count: 3,
            local_count: 2,
            result_count: 1,
            body,
        }],
    }
}

/// 4-parameter unsigned clamp + tagged status function exercising all unsigned
/// comparisons, nested structured `if/else`, wrapping arithmetic, bitwise ops,
/// and extra locals.
///
/// Semantics:
/// - `p0 = x`, `p1 = lo`, `p2 = hi`, `p3 = bias`
/// - If `lo > hi`: return `0xFFFF_FFFF` (invalid bounds sentinel)
/// - Else clamp `x` into `[lo, hi]` using local 4, then add `bias` (wrapping)
///   and XOR with `(x == lo) | ((x >= hi) << 1)`.
pub fn sample_clamp_u32() -> Module {
    let clamped = if_else(
        bin(BinOp::LtU, Expr::LocalGet(0), Expr::LocalGet(1)),
        Expr::LocalGet(1),
        if_else(
            bin(BinOp::GtU, Expr::LocalGet(0), Expr::LocalGet(2)),
            Expr::LocalGet(2),
            Expr::LocalGet(0),
        ),
    );
    let flags = bin(
        BinOp::Or,
        bin(BinOp::Eq, Expr::LocalGet(0), Expr::LocalGet(1)),
        bin(
            BinOp::Shl,
            bin(BinOp::GeU, Expr::LocalGet(0), Expr::LocalGet(2)),
            Expr::Const(1),
        ),
    );
    let body = if_else(
        bin(BinOp::GtU, Expr::LocalGet(1), Expr::LocalGet(2)),
        Expr::Const(0xFFFF_FFFF),
        let_local(
            4,
            clamped,
            bin(
                BinOp::Xor,
                bin(BinOp::Add, Expr::LocalGet(4), Expr::LocalGet(3)),
                flags,
            ),
        ),
    );
    Module {
        version: MINI_IR_VERSION,
        feature_flags: 0,
        functions: vec![Function {
            name: b"clamp_u32".to_vec(),
            param_count: 4,
            local_count: 1,
            result_count: 1,
            body,
        }],
    }
}

/// 4-parameter pure Triple-Modular-Redundancy (TMR) voter with fallback value `p3`:
/// returns the majority value among `(p0, p1, p2)` if any two agree, else `p3`,
/// exercising `Eq`, `Ne`, `LeU`, `Sub`, `Add`, `ShrU`, `LocalLet`, and nested `IfElse`.
pub fn sample_tmr_voter() -> Module {
    // local 4 = (p0 == p1)
    // local 5 = (p1 == p2)
    // if local 4 != 0 then p0 else if local 5 != 0 then p1 else if p0 == p2 then p0 else p3
    let body = let_local(
        4,
        bin(BinOp::Eq, Expr::LocalGet(0), Expr::LocalGet(1)),
        let_local(
            5,
            bin(BinOp::Eq, Expr::LocalGet(1), Expr::LocalGet(2)),
            if_else(
                bin(BinOp::Ne, Expr::LocalGet(4), Expr::Const(0)),
                Expr::LocalGet(0),
                if_else(
                    bin(BinOp::Ne, Expr::LocalGet(5), Expr::Const(0)),
                    Expr::LocalGet(1),
                    if_else(
                        bin(BinOp::Eq, Expr::LocalGet(0), Expr::LocalGet(2)),
                        Expr::LocalGet(0),
                        Expr::LocalGet(3),
                    ),
                ),
            ),
        ),
    );
    Module {
        version: MINI_IR_VERSION,
        feature_flags: 0,
        functions: vec![Function {
            name: b"tmr_voter".to_vec(),
            param_count: 4,
            local_count: 2,
            result_count: 1,
            body,
        }],
    }
}

/// Returns a named list of all built-in Milestone 1 example modules.
pub fn all_examples() -> Vec<(&'static str, Module)> {
    vec![
        ("const_answer", sample_const_answer()),
        ("add_sub", sample_add_sub()),
        ("bitwise_mix", sample_bitwise_mix()),
        ("clamp_u32", sample_clamp_u32()),
        ("tmr_voter", sample_tmr_voter()),
    ]
}

pub fn find_example(name: &str) -> Option<Module> {
    all_examples()
        .into_iter()
        .find(|(n, _)| *n == name)
        .map(|(_, m)| m)
}
