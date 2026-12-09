//! Built-in `MiniIR v2` example modules for CLI compilation, artifact manifests,
//! and per-output Lean 4 proof certificates.

use magnetite_ir_v2::{
    BinOpV2, BlockV2, CastOp, FunctionV2, InstrV2, IntTy, MemWidth, ModuleV2, TermV2,
    MINI_IR_V2_VERSION,
};

/// Multi-function non-recursive `MiniIR v2` module (`caller` -> `gcd`):
/// - `gcd(a, b)` computes the Euclidean GCD via an SSA block-parameter loop and includes
///   dead/constant-foldable arithmetic in its entry block that Gate 1 actively optimizes away.
/// - `caller(a, b)` calls `gcd(a, b)` and returns `gcd(a, b) + 1`.
pub fn gcd_plus_one() -> ModuleV2 {
    let gcd = FunctionV2 {
        name: b"gcd".to_vec(),
        value_types: vec![
            IntTy::U32, // 0: entry a
            IntTy::U32, // 1: entry b
            IntTy::U32, // 2: loop a
            IntTy::U32, // 3: loop b
            IntTy::U32, // 4: zero
            IntTy::U32, // 5: b == 0
            IntTy::U32, // 6: step a
            IntTy::U32, // 7: step b
            IntTy::U32, // 8: a > b
            IntTy::U32, // 9: then a
            IntTy::U32, // 10: then b
            IntTy::U32, // 11: a - b
            IntTy::U32, // 12: else a
            IntTy::U32, // 13: else b
            IntTy::U32, // 14: b - a
            IntTy::U32, // 15: done a
            // Constant-foldable / dead instructions eliminated by Gate 1.
            IntTy::U32, // 16: dead c1 = 10
            IntTy::U32, // 17: dead c2 = 20
            IntTy::U32, // 18: dead c1 + c2
            IntTy::U32, // 19: a ^ a = 0
            IntTy::U32, // 20: a + 0 = a
        ],
        param_count: 2,
        ret_ty: IntTy::U32,
        blocks: vec![
            BlockV2 {
                params: vec![0, 1],
                instrs: vec![
                    InstrV2::Const { dst: 16, ty: IntTy::U32, val: 10 },
                    InstrV2::Const { dst: 17, ty: IntTy::U32, val: 20 },
                    InstrV2::Binary {
                        dst: 18,
                        op: BinOpV2::Add,
                        op_ty: IntTy::U32,
                        lhs: 16,
                        rhs: 17,
                    },
                    InstrV2::Binary {
                        dst: 19,
                        op: BinOpV2::Xor,
                        op_ty: IntTy::U32,
                        lhs: 0,
                        rhs: 0,
                    },
                    InstrV2::Binary {
                        dst: 20,
                        op: BinOpV2::Add,
                        op_ty: IntTy::U32,
                        lhs: 0,
                        rhs: 19,
                    },
                ],
                term: TermV2::Jump {
                    target: 1,
                    args: vec![20, 1],
                },
            },
            BlockV2 {
                params: vec![2, 3],
                instrs: vec![
                    InstrV2::Const { dst: 4, ty: IntTy::U32, val: 0 },
                    InstrV2::Binary {
                        dst: 5,
                        op: BinOpV2::Eq,
                        op_ty: IntTy::U32,
                        lhs: 3,
                        rhs: 4,
                    },
                ],
                term: TermV2::BrIf {
                    cond: 5,
                    then_target: 5,
                    then_args: vec![2],
                    else_target: 2,
                    else_args: vec![2, 3],
                },
            },
            BlockV2 {
                params: vec![6, 7],
                instrs: vec![InstrV2::Binary {
                    dst: 8,
                    op: BinOpV2::GtU,
                    op_ty: IntTy::U32,
                    lhs: 6,
                    rhs: 7,
                }],
                term: TermV2::BrIf {
                    cond: 8,
                    then_target: 3,
                    then_args: vec![6, 7],
                    else_target: 4,
                    else_args: vec![6, 7],
                },
            },
            BlockV2 {
                params: vec![9, 10],
                instrs: vec![InstrV2::Binary {
                    dst: 11,
                    op: BinOpV2::Sub,
                    op_ty: IntTy::U32,
                    lhs: 9,
                    rhs: 10,
                }],
                term: TermV2::Jump {
                    target: 1,
                    args: vec![11, 10],
                },
            },
            BlockV2 {
                params: vec![12, 13],
                instrs: vec![InstrV2::Binary {
                    dst: 14,
                    op: BinOpV2::Sub,
                    op_ty: IntTy::U32,
                    lhs: 13,
                    rhs: 12,
                }],
                term: TermV2::Jump {
                    target: 1,
                    args: vec![12, 14],
                },
            },
            BlockV2 {
                params: vec![15],
                instrs: vec![],
                term: TermV2::Return { val: 15 },
            },
        ],
    };

    let caller = FunctionV2 {
        name: b"gcd_plus_one".to_vec(),
        value_types: vec![IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32],
        param_count: 2,
        ret_ty: IntTy::U32,
        blocks: vec![BlockV2 {
            params: vec![0, 1],
            instrs: vec![
                InstrV2::Call {
                    dst: 2,
                    callee: 0,
                    args: vec![0, 1],
                },
                InstrV2::Const {
                    dst: 3,
                    ty: IntTy::U32,
                    val: 1,
                },
                InstrV2::Binary {
                    dst: 4,
                    op: BinOpV2::Add,
                    op_ty: IntTy::U32,
                    lhs: 2,
                    rhs: 3,
                },
            ],
            term: TermV2::Return { val: 4 },
        }],
    };

    ModuleV2 {
        version: MINI_IR_V2_VERSION,
        feature_flags: 0,
        mem_size: 0,
        entry_func: 1,
        functions: vec![gcd, caller],
    }
}

/// Linear-memory + 64-bit / sub-word cast example (`mem_size = 16`).
pub fn u64_mem_mix() -> ModuleV2 {
    let f = FunctionV2 {
        name: b"u64_mem_mix".to_vec(),
        value_types: vec![
            IntTy::U64, // 0: param a
            IntTy::U64, // 1: param sh
            IntTy::U32, // 2: addr 0
            IntTy::U64, // 3: load u64 from 0
            IntTy::U64, // 4: a + loaded
            IntTy::U64, // 5: (a + loaded) << sh
            IntTy::U32, // 6: addr 8
            IntTy::I8,  // 7: load i8 from 8
            IntTy::I64, // 8: sext i8 -> i64
            IntTy::U64, // 9: bitcast i64 -> u64
            IntTy::U64, // 10: res ^ sext
        ],
        param_count: 2,
        ret_ty: IntTy::U64,
        blocks: vec![BlockV2 {
            params: vec![0, 1],
            instrs: vec![
                InstrV2::Const { dst: 2, ty: IntTy::U32, val: 0 },
                InstrV2::Load {
                    dst: 3,
                    width: MemWidth::DWord,
                    signed: false,
                    dst_ty: IntTy::U64,
                    addr: 2,
                },
                InstrV2::Binary {
                    dst: 4,
                    op: BinOpV2::Add,
                    op_ty: IntTy::U64,
                    lhs: 0,
                    rhs: 3,
                },
                InstrV2::Binary {
                    dst: 5,
                    op: BinOpV2::Shl,
                    op_ty: IntTy::U64,
                    lhs: 4,
                    rhs: 1,
                },
                InstrV2::Const { dst: 6, ty: IntTy::U32, val: 8 },
                InstrV2::Load {
                    dst: 7,
                    width: MemWidth::Byte,
                    signed: true,
                    dst_ty: IntTy::I8,
                    addr: 6,
                },
                InstrV2::Cast {
                    dst: 8,
                    op: CastOp::SExt,
                    src_ty: IntTy::I8,
                    dst_ty: IntTy::I64,
                    src: 7,
                },
                InstrV2::Cast {
                    dst: 9,
                    op: CastOp::Bitcast,
                    src_ty: IntTy::I64,
                    dst_ty: IntTy::U64,
                    src: 8,
                },
                InstrV2::Binary {
                    dst: 10,
                    op: BinOpV2::Xor,
                    op_ty: IntTy::U64,
                    lhs: 5,
                    rhs: 9,
                },
                InstrV2::Store {
                    width: MemWidth::DWord,
                    addr: 2,
                    val: 10,
                },
            ],
            term: TermV2::Return { val: 10 },
        }],
    };
    ModuleV2 {
        version: MINI_IR_V2_VERSION,
        feature_flags: 0,
        mem_size: 16,
        entry_func: 0,
        functions: vec![f],
    }
}

/// Recursive Fibonacci (`fib_rec(n)`): exercises recursive self-calls and conditional
/// call-depth stack-bound certificates (`evalModuleV2CallDepth * maxFrameBytes ≤ stackBudget`).
pub fn fib_rec() -> ModuleV2 {
    let fib = FunctionV2 {
        name: b"fib_rec".to_vec(),
        value_types: vec![
            IntTy::U32, // 0: n
            IntTy::U32, // 1: 2
            IntTy::U32, // 2: n < 2
            IntTy::U32, // 3: base n
            IntTy::U32, // 4: rec n
            IntTy::U32, // 5: 1
            IntTy::U32, // 6: n - 1
            IntTy::U32, // 7: fib(n - 1)
            IntTy::U32, // 8: 2
            IntTy::U32, // 9: n - 2
            IntTy::U32, // 10: fib(n - 2)
            IntTy::U32, // 11: fib(n - 1) + fib(n - 2)
        ],
        param_count: 1,
        ret_ty: IntTy::U32,
        blocks: vec![
            BlockV2 {
                params: vec![0],
                instrs: vec![
                    InstrV2::Const { dst: 1, ty: IntTy::U32, val: 2 },
                    InstrV2::Binary {
                        dst: 2,
                        op: BinOpV2::LtU,
                        op_ty: IntTy::U32,
                        lhs: 0,
                        rhs: 1,
                    },
                ],
                term: TermV2::BrIf {
                    cond: 2,
                    then_target: 1,
                    then_args: vec![0],
                    else_target: 2,
                    else_args: vec![0],
                },
            },
            BlockV2 {
                params: vec![3],
                instrs: vec![],
                term: TermV2::Return { val: 3 },
            },
            BlockV2 {
                params: vec![4],
                instrs: vec![
                    InstrV2::Const { dst: 5, ty: IntTy::U32, val: 1 },
                    InstrV2::Binary {
                        dst: 6,
                        op: BinOpV2::Sub,
                        op_ty: IntTy::U32,
                        lhs: 4,
                        rhs: 5,
                    },
                    InstrV2::Call {
                        dst: 7,
                        callee: 0,
                        args: vec![6],
                    },
                    InstrV2::Const { dst: 8, ty: IntTy::U32, val: 2 },
                    InstrV2::Binary {
                        dst: 9,
                        op: BinOpV2::Sub,
                        op_ty: IntTy::U32,
                        lhs: 4,
                        rhs: 8,
                    },
                    InstrV2::Call {
                        dst: 10,
                        callee: 0,
                        args: vec![9],
                    },
                    InstrV2::Binary {
                        dst: 11,
                        op: BinOpV2::Add,
                        op_ty: IntTy::U32,
                        lhs: 7,
                        rhs: 10,
                    },
                ],
                term: TermV2::Return { val: 11 },
            },
        ],
    };
    ModuleV2 {
        version: MINI_IR_V2_VERSION,
        feature_flags: 0,
        mem_size: 0,
        entry_func: 0,
        functions: vec![fib],
    }
}

pub fn all_examples_v2() -> Vec<(&'static str, ModuleV2)> {
    vec![
        ("gcd_plus_one", gcd_plus_one()),
        ("u64_mem_mix", u64_mem_mix()),
        ("fib_rec", fib_rec()),
    ]
}

pub fn find_example_v2(name: &str) -> Option<ModuleV2> {
    all_examples_v2()
        .into_iter()
        .find(|(n, _)| *n == name)
        .map(|(_, m)| m)
}
