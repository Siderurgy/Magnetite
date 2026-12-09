pub mod ir_passes;
pub mod rv32i_regalloc;

use magnetite_ir_v2::{validate_v2_module, ModuleV2};
use magnetite_v2_validator::{
    validate_ir_opt, validate_rv32i_v2, validate_v2_pipeline, Rv32iPlan,
};

pub use ir_passes::optimize_v2_module;
pub use rv32i_regalloc::{codegen_rv32i_v2, CodegenOpts};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompileV2Error {
    InvalidInputModule,
    Gate1IrOptRejected,
    CodegenFailed(String),
    Gate2Rv32iBytesRejected,
}

#[derive(Clone, Debug)]
pub struct CompileV2Stats {
    pub orig_ir_instrs: usize,
    pub opt_ir_instrs: usize,
    pub rv32i_instrs: usize,
    pub rv32i_bytes: usize,
}

#[derive(Clone, Debug)]
pub struct VerifiedRv32iV2Artifact {
    pub opt_module: ModuleV2,
    pub plan: Rv32iPlan,
    pub code_bytes: Vec<u8>,
    pub stats: CompileV2Stats,
}

fn count_ir_instrs(m: &ModuleV2) -> usize {
    m.functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .map(|b| b.instrs.len())
        .sum()
}

/// Verified MiniIR v2 -> RV32I compilation pipeline:
///   1. Validate input `MiniIR v2` module.
///   2. Run untrusted IR optimization passes (`optimize_v2_module`).
///   3. Gate 1 (Lean-verified): `validate_ir_opt(orig, &opt)`.
///   4. Run untrusted RV32I register allocator + peephole codegen (`codegen_rv32i_v2`).
///   5. Gate 2 (Lean-verified): `validate_rv32i_v2(&opt, &plan, &code_bytes)` (and combined `validate_v2_pipeline`).
///
/// No output can ever be returned unless both Lean-verified Rust translation validators accept it.
pub fn compile_v2_verified(orig: &ModuleV2) -> Result<VerifiedRv32iV2Artifact, CompileV2Error> {
    if !validate_v2_module(orig) {
        return Err(CompileV2Error::InvalidInputModule);
    }
    let opt = optimize_v2_module(orig);
    if !validate_ir_opt(orig, &opt) {
        return Err(CompileV2Error::Gate1IrOptRejected);
    }
    let (plan, code_bytes) = codegen_rv32i_v2(&opt, CodegenOpts::default())
        .map_err(CompileV2Error::CodegenFailed)?;
    if !validate_rv32i_v2(&opt, &plan, &code_bytes)
        || !validate_v2_pipeline(orig, &opt, &plan, &code_bytes)
    {
        return Err(CompileV2Error::Gate2Rv32iBytesRejected);
    }
    let stats = CompileV2Stats {
        orig_ir_instrs: count_ir_instrs(orig),
        opt_ir_instrs: count_ir_instrs(&opt),
        rv32i_instrs: code_bytes.len() / 4,
        rv32i_bytes: code_bytes.len(),
    };
    Ok(VerifiedRv32iV2Artifact {
        opt_module: opt,
        plan,
        code_bytes,
        stats,
    })
}

/// Unoptimized baseline (no IR opt, no register allocation, no peephole) — still validated by Gate 2!
/// Useful for measuring exact code-size / instruction-count improvements from validated optimizations.
pub fn compile_v2_baseline(orig: &ModuleV2) -> Result<VerifiedRv32iV2Artifact, CompileV2Error> {
    if !validate_v2_module(orig) {
        return Err(CompileV2Error::InvalidInputModule);
    }
    let (plan, code_bytes) = codegen_rv32i_v2(
        orig,
        CodegenOpts {
            enable_regalloc: false,
            enable_peephole: false,
        },
    )
    .map_err(CompileV2Error::CodegenFailed)?;
    if !validate_rv32i_v2(orig, &plan, &code_bytes) {
        return Err(CompileV2Error::Gate2Rv32iBytesRejected);
    }
    let stats = CompileV2Stats {
        orig_ir_instrs: count_ir_instrs(orig),
        opt_ir_instrs: count_ir_instrs(orig),
        rv32i_instrs: code_bytes.len() / 4,
        rv32i_bytes: code_bytes.len(),
    };
    Ok(VerifiedRv32iV2Artifact {
        opt_module: orig.clone(),
        plan,
        code_bytes,
        stats,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use magnetite_ir_v2::{
        eval_v2_module, BinOpV2, BlockV2, CastOp, FunctionV2, InstrV2, IntTy, MemWidth,
        MINI_IR_V2_VERSION, TermV2,
    };

    fn sample_gcd_module() -> ModuleV2 {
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
                // Dead / constant-foldable noise to exercise Gate 1!
                IntTy::U32, // 16: dead c1 = 10
                IntTy::U32, // 17: dead c2 = 20
                IntTy::U32, // 18: dead c1 + c2 = 30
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
                        InstrV2::Binary { dst: 18, op: BinOpV2::Add, op_ty: IntTy::U32, lhs: 16, rhs: 17 },
                        InstrV2::Binary { dst: 19, op: BinOpV2::Xor, op_ty: IntTy::U32, lhs: 0, rhs: 0 },
                        InstrV2::Binary { dst: 20, op: BinOpV2::Add, op_ty: IntTy::U32, lhs: 0, rhs: 19 },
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
                        InstrV2::Binary { dst: 5, op: BinOpV2::Eq, op_ty: IntTy::U32, lhs: 3, rhs: 4 },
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
            name: b"caller".to_vec(),
            value_types: vec![IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32],
            param_count: 2,
            ret_ty: IntTy::U32,
            blocks: vec![BlockV2 {
                params: vec![0, 1],
                instrs: vec![
                    InstrV2::Call { dst: 2, callee: 0, args: vec![0, 1] },
                    InstrV2::Const { dst: 3, ty: IntTy::U32, val: 1 },
                    InstrV2::Binary { dst: 4, op: BinOpV2::Add, op_ty: IntTy::U32, lhs: 2, rhs: 3 },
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

    #[test]
    fn verified_pipeline_passes_and_shrinks_code() {
        let orig = sample_gcd_module();
        let base = compile_v2_baseline(&orig).expect("baseline must pass Gate 2");
        let opt = compile_v2_verified(&orig).expect("optimized must pass Gate 1 + Gate 2");

        // Gate 1 eliminated all 5 redundant/dead IR instructions in gcd's entry block
        assert!(opt.stats.opt_ir_instrs < opt.stats.orig_ir_instrs);
        // Register allocation + peephole significantly shrank final RV32I machine code!
        assert!(
            opt.stats.rv32i_instrs < base.stats.rv32i_instrs,
            "expected fewer RV32I instrs: opt={} vs base={}",
            opt.stats.rv32i_instrs,
            base.stats.rv32i_instrs
        );
        // Semantic check on evaluator
        let r_orig = eval_v2_module(&orig, 1, &[1071, 462], &[], 200).unwrap();
        let r_opt = eval_v2_module(&opt.opt_module, 1, &[1071, 462], &[], 200).unwrap();
        assert_eq!(r_orig, r_opt);
        assert_eq!(r_opt.value, 22);
    }

    #[test]
    fn gate1_and_gate2_actively_reject_injected_bugs() {
        let orig = sample_gcd_module();
        let art = compile_v2_verified(&orig).unwrap();

        // 1. Inject an IR optimizer bug: change `+ 1` to `+ 2` in caller -> Gate 1 MUST reject!
        let mut buggy_opt = art.opt_module.clone();
        if let InstrV2::Const { val, .. } = &mut buggy_opt.functions[1].blocks[0].instrs[1] {
            *val = 2;
        }
        assert!(
            !validate_ir_opt(&orig, &buggy_opt),
            "Gate 1 must reject buggy constant change!"
        );

        // 2. Inject a machine-code peephole/regalloc bug: flip a bit in emitted .text bytes -> Gate 2 MUST reject!
        let mut buggy_bytes = art.code_bytes.clone();
        let last_word_byte = buggy_bytes.len() - 8;
        buggy_bytes[last_word_byte] ^= 0x10;
        assert!(
            !validate_rv32i_v2(&art.opt_module, &art.plan, &buggy_bytes),
            "Gate 2 must reject corrupted RV32I binary bytes!"
        );
    }

    #[test]
    fn verified_pipeline_handles_u64_and_linear_memory() {
        let f = FunctionV2 {
            name: b"u64_mem".to_vec(),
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
                    InstrV2::Load { dst: 3, width: MemWidth::DWord, signed: false, dst_ty: IntTy::U64, addr: 2 },
                    InstrV2::Binary { dst: 4, op: BinOpV2::Add, op_ty: IntTy::U64, lhs: 0, rhs: 3 },
                    InstrV2::Binary { dst: 5, op: BinOpV2::Shl, op_ty: IntTy::U64, lhs: 4, rhs: 1 },
                    InstrV2::Const { dst: 6, ty: IntTy::U32, val: 8 },
                    InstrV2::Load { dst: 7, width: MemWidth::Byte, signed: true, dst_ty: IntTy::I8, addr: 6 },
                    InstrV2::Cast { dst: 8, op: CastOp::SExt, src_ty: IntTy::I8, dst_ty: IntTy::I64, src: 7 },
                    InstrV2::Cast { dst: 9, op: CastOp::Bitcast, src_ty: IntTy::I64, dst_ty: IntTy::U64, src: 8 },
                    InstrV2::Binary { dst: 10, op: BinOpV2::Xor, op_ty: IntTy::U64, lhs: 5, rhs: 9 },
                    InstrV2::Store { width: MemWidth::DWord, addr: 2, val: 10 },
                ],
                term: TermV2::Return { val: 10 },
            }],
        };
        let m = ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: 0,
            mem_size: 16,
            entry_func: 0,
            functions: vec![f],
        };
        let art = compile_v2_verified(&m).expect("u64 + linear memory must pass Gate 1 & Gate 2");
        assert!(art.stats.rv32i_bytes > 0);
    }
}
