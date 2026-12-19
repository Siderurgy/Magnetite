pub mod ir_passes;
pub mod rv32i_regalloc;
pub mod wasm_codegen;

use magnetite_ir_v2::{validate_v2_module, ModuleV2};
use magnetite_v2_validator::{
    extract_rv32i_v2_branch_trace, identity_opt_cert, validate_ir_opt, validate_rv32i_v2,
    validate_v2_pipeline, validate_v2_wasm_pipeline, validate_wasm_v2, OptCert,
    Rv32iBranchTraceEntry, Rv32iPlan, WasmV2Plan,
};

pub use ir_passes::{optimize_v2_module, optimize_v2_module_with_cert};
pub use rv32i_regalloc::{codegen_rv32i_v2, CodegenOpts};
pub use wasm_codegen::codegen_wasm_v2;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompileV2Error {
    InvalidInputModule,
    Gate1IrOptRejected,
    CodegenFailed(String),
    Gate2Rv32iBytesRejected,
    BranchTraceExtractionFailed,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompileWasmV2Error {
    InvalidInputModule,
    Gate1IrOptRejected,
    CodegenFailed(String),
    Gate2WasmBytesRejected,
}

#[derive(Clone, Debug)]
pub struct VerifiedWasmV2Artifact {
    pub opt_module: ModuleV2,
    pub opt_cert: OptCert,
    pub plan: WasmV2Plan,
    pub wasm_bytes: Vec<u8>,
}

/// Verified MiniIR v2 -> WebAssembly Core 1.0 MVP compilation pipeline:
///   1. Validate input `MiniIR v2` module.
///   2. Run untrusted IR + CFG optimization passes (`optimize_v2_module_with_cert`).
///   3. Gate 1 (Lean-verified): `validate_ir_opt(orig, &opt, &opt_cert)`.
///   4. Run untrusted WebAssembly Core 1.0 codegen (`codegen_wasm_v2`).
///   5. Gate 2 (Lean-verified): `validate_wasm_v2(&opt, &plan, &wasm_bytes)` and combined
///      `validate_v2_wasm_pipeline(orig, &opt, &opt_cert, &plan, &wasm_bytes)`.
///
/// No output can ever be returned unless both Gate 1 and Gate 2 accept it.
pub fn compile_v2_wasm_verified(orig: &ModuleV2) -> Result<VerifiedWasmV2Artifact, CompileWasmV2Error> {
    if !validate_v2_module(orig) {
        return Err(CompileWasmV2Error::InvalidInputModule);
    }
    let (opt, opt_cert) = optimize_v2_module_with_cert(orig);
    if !validate_ir_opt(orig, &opt, &opt_cert) {
        return Err(CompileWasmV2Error::Gate1IrOptRejected);
    }
    let (plan, wasm_bytes) = codegen_wasm_v2(&opt).map_err(CompileWasmV2Error::CodegenFailed)?;
    if !validate_wasm_v2(&opt, &plan, &wasm_bytes)
        || !validate_v2_wasm_pipeline(orig, &opt, &opt_cert, &plan, &wasm_bytes)
    {
        return Err(CompileWasmV2Error::Gate2WasmBytesRejected);
    }
    Ok(VerifiedWasmV2Artifact {
        opt_module: opt,
        opt_cert,
        plan,
        wasm_bytes,
    })
}

#[derive(Clone, Debug)]
pub struct CompileV2Stats {
    pub orig_ir_instrs: usize,
    pub opt_ir_instrs: usize,
    pub orig_ir_blocks: usize,
    pub opt_ir_blocks: usize,
    pub rv32i_instrs: usize,
    pub rv32i_bytes: usize,
}

#[derive(Clone, Debug)]
pub struct VerifiedRv32iV2Artifact {
    pub opt_module: ModuleV2,
    pub opt_cert: OptCert,
    pub plan: Rv32iPlan,
    pub code_bytes: Vec<u8>,
    pub branch_trace: Vec<Rv32iBranchTraceEntry>,
    pub stats: CompileV2Stats,
}

fn count_ir_instrs(m: &ModuleV2) -> usize {
    m.functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .map(|b| b.instrs.len())
        .sum()
}

fn count_ir_blocks(m: &ModuleV2) -> usize {
    m.functions.iter().map(|f| f.blocks.len()).sum()
}

/// Verified MiniIR v2 -> RV32I compilation pipeline:
///   1. Validate input `MiniIR v2` module.
///   2. Run untrusted IR + CFG optimization passes (`optimize_v2_module_with_cert`).
///   3. Gate 1 (Lean-verified): `validate_ir_opt(orig, &opt, &opt_cert)`.
///   4. Run untrusted RV32I register allocator + peephole codegen (`codegen_rv32i_v2`).
///   5. Gate 2 (Lean-verified): `validate_rv32i_v2(&opt, &plan, &code_bytes)` and combined
///      `validate_v2_pipeline(orig, &opt, &opt_cert, &plan, &code_bytes)`.
///   6. Extract verified branch traceability table (`extract_rv32i_v2_branch_trace`).
///
/// No output can ever be returned unless both Lean-verified Rust translation validators accept it.
pub fn compile_v2_verified(orig: &ModuleV2) -> Result<VerifiedRv32iV2Artifact, CompileV2Error> {
    if !validate_v2_module(orig) {
        return Err(CompileV2Error::InvalidInputModule);
    }
    let (opt, opt_cert) = optimize_v2_module_with_cert(orig);
    if !validate_ir_opt(orig, &opt, &opt_cert) {
        return Err(CompileV2Error::Gate1IrOptRejected);
    }
    let (plan, code_bytes) = codegen_rv32i_v2(&opt, CodegenOpts::default())
        .map_err(CompileV2Error::CodegenFailed)?;
    if !validate_rv32i_v2(&opt, &plan, &code_bytes)
        || !validate_v2_pipeline(orig, &opt, &opt_cert, &plan, &code_bytes)
    {
        return Err(CompileV2Error::Gate2Rv32iBytesRejected);
    }
    let branch_trace = extract_rv32i_v2_branch_trace(orig, &opt, &opt_cert, &plan, &code_bytes)
        .ok_or(CompileV2Error::BranchTraceExtractionFailed)?;
    let stats = CompileV2Stats {
        orig_ir_instrs: count_ir_instrs(orig),
        opt_ir_instrs: count_ir_instrs(&opt),
        orig_ir_blocks: count_ir_blocks(orig),
        opt_ir_blocks: count_ir_blocks(&opt),
        rv32i_instrs: code_bytes.len() / 4,
        rv32i_bytes: code_bytes.len(),
    };
    Ok(VerifiedRv32iV2Artifact {
        opt_module: opt,
        opt_cert,
        plan,
        code_bytes,
        branch_trace,
        stats,
    })
}

/// Unoptimized baseline (no IR opt, no register allocation, no peephole) — still validated by Gate 2!
/// Useful for measuring exact code-size / instruction-count improvements from validated optimizations.
pub fn compile_v2_baseline(orig: &ModuleV2) -> Result<VerifiedRv32iV2Artifact, CompileV2Error> {
    if !validate_v2_module(orig) {
        return Err(CompileV2Error::InvalidInputModule);
    }
    let opt_cert = identity_opt_cert(orig);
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
    let branch_trace = extract_rv32i_v2_branch_trace(orig, orig, &opt_cert, &plan, &code_bytes)
        .ok_or(CompileV2Error::BranchTraceExtractionFailed)?;
    let stats = CompileV2Stats {
        orig_ir_instrs: count_ir_instrs(orig),
        opt_ir_instrs: count_ir_instrs(orig),
        orig_ir_blocks: count_ir_blocks(orig),
        opt_ir_blocks: count_ir_blocks(orig),
        rv32i_instrs: code_bytes.len() / 4,
        rv32i_bytes: code_bytes.len(),
    };
    Ok(VerifiedRv32iV2Artifact {
        opt_module: orig.clone(),
        opt_cert,
        plan,
        code_bytes,
        branch_trace,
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
            !validate_ir_opt(&orig, &buggy_opt, &art.opt_cert),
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

    fn sample_u64_mem_module() -> ModuleV2 {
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
        ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: 0,
            mem_size: 16,
            entry_func: 0,
            functions: vec![f],
        }
    }

    #[test]
    fn gate1_rejects_diverse_ir_mutations() {
        let orig = sample_gcd_module();
        let art = compile_v2_verified(&orig).unwrap();
        assert!(validate_ir_opt(&orig, &art.opt_module, &art.opt_cert));

        // 1. Mutated constant (`+ 1` -> `+ 2`).
        let mut m = art.opt_module.clone();
        match &mut m.functions[1].blocks[0].instrs[1] {
            InstrV2::Const { val, .. } => *val = 2,
            other => panic!("expected Const, got {other:?}"),
        }
        assert!(!validate_ir_opt(&orig, &m, &art.opt_cert), "mutated constant must fail Gate 1");
        assert!(!validate_v2_pipeline(&orig, &m, &art.opt_cert, &art.plan, &art.code_bytes));

        // 2. Mutated binary opcode (`Add` -> `Sub` in caller).
        let mut m = art.opt_module.clone();
        match &mut m.functions[1].blocks[0].instrs[2] {
            InstrV2::Binary { op, .. } => *op = BinOpV2::Sub,
            other => panic!("expected Binary, got {other:?}"),
        }
        assert!(!validate_ir_opt(&orig, &m, &art.opt_cert), "mutated opcode must fail Gate 1");

        // 3. Swapped non-commutative binary operands (`a - b` -> `b - a` in gcd block 3).
        let mut m = art.opt_module.clone();
        match &mut m.functions[0].blocks[3].instrs[0] {
            InstrV2::Binary { lhs, rhs, .. } => core::mem::swap(lhs, rhs),
            other => panic!("expected Sub, got {other:?}"),
        }
        assert!(!validate_ir_opt(&orig, &m, &art.opt_cert), "swapped Sub operands must fail Gate 1");

        // 4. Swapped BrIf targets (`then_target` <-> `else_target` in gcd block 2).
        let mut m = art.opt_module.clone();
        match &mut m.functions[0].blocks[2].term {
            TermV2::BrIf { then_target, else_target, .. } => core::mem::swap(then_target, else_target),
            other => panic!("expected BrIf, got {other:?}"),
        }
        assert!(!validate_ir_opt(&orig, &m, &art.opt_cert), "swapped BrIf targets must fail Gate 1");

        // 5. Swapped jump arguments (`[11, 10]` -> `[10, 11]` in gcd block 3).
        let mut m = art.opt_module.clone();
        match &mut m.functions[0].blocks[3].term {
            TermV2::Jump { args, .. } => args.swap(0, 1),
            other => panic!("expected Jump, got {other:?}"),
        }
        assert!(!validate_ir_opt(&orig, &m, &art.opt_cert), "swapped Jump args must fail Gate 1");

        // 6. Dropped Call instruction in caller (replace with Const 0).
        let mut m = art.opt_module.clone();
        m.functions[1].blocks[0].instrs[0] = InstrV2::Const { dst: 2, ty: IntTy::U32, val: 0 };
        assert!(!validate_ir_opt(&orig, &m, &art.opt_cert), "dropped Call must fail Gate 1");

        // 7. Changed Call callee (`0` -> `1`, turning call into self-recursion).
        let mut m = art.opt_module.clone();
        match &mut m.functions[1].blocks[0].instrs[0] {
            InstrV2::Call { callee, .. } => *callee = 1,
            other => panic!("expected Call, got {other:?}"),
        }
        assert!(!validate_ir_opt(&orig, &m, &art.opt_cert), "changed Call callee must fail Gate 1");

        // 8. Changed mem_size mismatch.
        let mut m = art.opt_module.clone();
        m.mem_size = 16;
        assert!(!validate_ir_opt(&orig, &m, &art.opt_cert), "mem_size mismatch must fail Gate 1");

        // 9. Missing block (CFG shape mismatch).
        let mut m = art.opt_module.clone();
        m.functions[0].blocks.pop();
        assert!(!validate_ir_opt(&orig, &m, &art.opt_cert), "missing block must fail Gate 1");

        // 10. Memory effect mutations on u64_mem: dropped Store, mutated Store width, mutated Load signedness, mutated Cast.
        let mem_orig = sample_u64_mem_module();
        let mem_art = compile_v2_verified(&mem_orig).unwrap();
        assert!(validate_ir_opt(&mem_orig, &mem_art.opt_module, &mem_art.opt_cert));

        // 10a. Dropped trailing Store.
        let mut mm = mem_art.opt_module.clone();
        mm.functions[0].blocks[0].instrs.pop();
        assert!(!validate_ir_opt(&mem_orig, &mm, &mem_art.opt_cert), "dropped Store must fail Gate 1");

        // 10b. Mutated Store width (DWord -> Word).
        let mut mm = mem_art.opt_module.clone();
        match mm.functions[0].blocks[0].instrs.last_mut().unwrap() {
            InstrV2::Store { width, .. } => *width = MemWidth::Word,
            other => panic!("expected Store, got {other:?}"),
        }
        assert!(!validate_ir_opt(&mem_orig, &mm, &mem_art.opt_cert), "mutated Store width must fail Gate 1");

        // 10c. Reordered Load before earlier Load (swapped effect order).
        let mut mm = mem_art.opt_module.clone();
        let load0_pos = mm.functions[0].blocks[0]
            .instrs
            .iter()
            .position(|i| matches!(i, InstrV2::Load { dst: 3, .. }))
            .unwrap();
        let load1_pos = mm.functions[0].blocks[0]
            .instrs
            .iter()
            .position(|i| matches!(i, InstrV2::Load { dst: 7, .. }))
            .unwrap();
        // Move second Load (and its const addr 6) ahead of first Load.
        let load1 = mm.functions[0].blocks[0].instrs.remove(load1_pos);
        let const6 = mm.functions[0].blocks[0].instrs.remove(load1_pos - 1);
        mm.functions[0].blocks[0].instrs.insert(load0_pos, load1);
        mm.functions[0].blocks[0].instrs.insert(load0_pos, const6);
        assert!(!validate_ir_opt(&mem_orig, &mm, &mem_art.opt_cert), "reordered Loads must fail Gate 1");

        // 10d. Mutated Cast (SExt -> ZExt).
        let mut mm = mem_art.opt_module.clone();
        for ins in &mut mm.functions[0].blocks[0].instrs {
            if let InstrV2::Cast { op, .. } = ins {
                if *op == CastOp::SExt {
                    *op = CastOp::ZExt;
                    break;
                }
            }
        }
        assert!(!validate_ir_opt(&mem_orig, &mm, &mem_art.opt_cert), "mutated SExt -> ZExt must fail Gate 1");
    }

    #[test]
    fn gate2_rejects_diverse_binary_and_plan_mutations() {
        use magnetite_v2_validator::ValLoc;

        let orig = sample_gcd_module();
        let art = compile_v2_verified(&orig).unwrap();
        assert!(validate_rv32i_v2(&art.opt_module, &art.plan, &art.code_bytes));
        assert!(validate_v2_pipeline(&orig, &art.opt_module, &art.opt_cert, &art.plan, &art.code_bytes));

        // 1. Empty code bytes.
        assert!(!validate_rv32i_v2(&art.opt_module, &art.plan, &[]));

        // 2. Non-4-byte-aligned (truncated) code bytes.
        let mut trunc = art.code_bytes.clone();
        trunc.pop();
        assert!(!validate_rv32i_v2(&art.opt_module, &art.plan, &trunc));

        // 3. Corrupted prologue instruction word (`addi sp, sp, -frame` at entry of gcd).
        let mut bad_pro = art.code_bytes.clone();
        let entry_byte = (art.plan.funcs[0].entry_idx as usize) * 4;
        bad_pro[entry_byte + 3] ^= 0x01;
        assert!(!validate_rv32i_v2(&art.opt_module, &art.plan, &bad_pro));
        assert!(!validate_v2_pipeline(&orig, &art.opt_module, &art.opt_cert, &art.plan, &bad_pro));

        // 4. Corrupted epilogue `ret` instruction word (last 4 bytes of caller).
        let mut bad_epi = art.code_bytes.clone();
        let len = bad_epi.len();
        bad_epi[len - 4] ^= 0x04;
        assert!(!validate_rv32i_v2(&art.opt_module, &art.plan, &bad_epi));

        // 5. Corrupted branch instruction in gcd block 1 (`br_idx`).
        let mut bad_br = art.code_bytes.clone();
        let br_byte = (art.plan.funcs[0].blocks[1].br_idx as usize) * 4;
        bad_br[br_byte + 1] ^= 0x10; // flip funct3 bit (beq <-> bne)
        assert!(!validate_rv32i_v2(&art.opt_module, &art.plan, &bad_br));

        // 6. Corrupted illegal/unrecognized RV32I opcode word (0xFFFFFFFF).
        let mut bad_illegal = art.code_bytes.clone();
        bad_illegal[entry_byte..entry_byte + 4].copy_from_slice(&0xFFFF_FFFFu32.to_le_bytes());
        assert!(!validate_rv32i_v2(&art.opt_module, &art.plan, &bad_illegal));

        // 7. Plan mutation: misaligned frame_bytes (not multiple of 16).
        let mut p = art.plan.clone();
        p.funcs[0].frame_bytes += 4;
        assert!(!validate_rv32i_v2(&art.opt_module, &p, &art.code_bytes));

        // 8. Plan mutation: oversized frame_bytes (> 1024).
        let mut p = art.plan.clone();
        p.funcs[0].frame_bytes = 1040;
        assert!(!validate_rv32i_v2(&art.opt_module, &p, &art.code_bytes));

        // 9. Plan mutation: wrong entry_idx.
        let mut p = art.plan.clone();
        p.funcs[1].entry_idx += 1;
        assert!(!validate_rv32i_v2(&art.opt_module, &p, &art.code_bytes));

        // 10. Plan mutation: corrupted block end_idx.
        let mut p = art.plan.clone();
        p.funcs[0].blocks[1].end_idx -= 1;
        assert!(!validate_rv32i_v2(&art.opt_module, &p, &art.code_bytes));

        // 11. Plan mutation: corrupted block br_idx.
        let mut p = art.plan.clone();
        p.funcs[0].blocks[1].br_idx = p.funcs[0].blocks[1].start_idx;
        assert!(!validate_rv32i_v2(&art.opt_module, &p, &art.code_bytes));

        // 12. Plan mutation: illegal x0 assignment in block param_locs.
        let mut p = art.plan.clone();
        p.funcs[0].blocks[1].param_locs[0] = ValLoc::Reg32(0);
        assert!(!validate_rv32i_v2(&art.opt_module, &p, &art.code_bytes));

        // 13. Plan mutation: swapped block param_locs in gcd loop header.
        let mut p = art.plan.clone();
        p.funcs[0].blocks[1].param_locs.swap(0, 1);
        assert!(!validate_rv32i_v2(&art.opt_module, &p, &art.code_bytes));

        // 14. Plan mutation: duplicate callee-saved register in saved_regs.
        let mut p = art.plan.clone();
        if let Some(&first_saved) = p.funcs[0].saved_regs.first() {
            p.funcs[0].saved_regs.push(first_saved);
            assert!(!validate_rv32i_v2(&art.opt_module, &p, &art.code_bytes));
        }

        // 15. Plan mutation on linear-memory module: drop s11 from saved_regs when mem_size > 0.
        let mem_orig = sample_u64_mem_module();
        let mem_art = compile_v2_verified(&mem_orig).unwrap();
        assert!(validate_rv32i_v2(&mem_art.opt_module, &mem_art.plan, &mem_art.code_bytes));

        let mut mp = mem_art.plan.clone();
        mp.funcs[0].saved_regs.retain(|&r| r != 27); // drop s11
        assert!(
            !validate_rv32i_v2(&mem_art.opt_module, &mp, &mem_art.code_bytes),
            "dropping s11 with mem_size > 0 must fail Gate 2"
        );

        // 16. Binary mutation on linear-memory module: mutate every load/store opcode bit in body.
        let body_start = (mem_art.plan.funcs[0].blocks[0].start_idx as usize) * 4;
        let body_end = (mem_art.plan.funcs[0].blocks[0].end_idx as usize) * 4;
        let mut mutated_loads = 0usize;
        for off in (body_start..body_end).step_by(4) {
            let word = u32::from_le_bytes([
                mem_art.code_bytes[off],
                mem_art.code_bytes[off + 1],
                mem_art.code_bytes[off + 2],
                mem_art.code_bytes[off + 3],
            ]);
            let opcode = word & 0x7F;
            if opcode == 0x03 {
                // Flip bit 14 (funct3 signed/unsigned bit on lb/lh) or bit 12 (width bit on lw).
                let mut mutated = mem_art.code_bytes.clone();
                let new_word = word ^ (1 << 14);
                mutated[off..off + 4].copy_from_slice(&new_word.to_le_bytes());
                assert!(
                    !validate_rv32i_v2(&mem_art.opt_module, &mem_art.plan, &mutated),
                    "mutated load instruction at offset {off} must fail Gate 2"
                );
                mutated_loads += 1;
            }
        }
        assert!(mutated_loads >= 3, "expected at least 3 load words in u64_mem body");
    }

    #[test]
    fn verified_pipeline_handles_u64_and_linear_memory() {
        let m = sample_u64_mem_module();
        let art = compile_v2_verified(&m).expect("u64 + linear memory must pass Gate 1 & Gate 2");
        assert!(art.stats.rv32i_bytes > 0);
    }

    #[test]
    fn cfg_opt_dead_blocks_jump_threading_cse_and_witness_rejection() {
        use magnetite_v2_validator::{OptBlockRule, Rv32iBranchTraceKind};

        // Module exercising:
        //  - Block 0: commutative CSE (`a+b` == `b+a`), swapped-cmp CSE (`a>b` == `b<a`),
        //    associative reassociation (`((x+3)+5)-8 == x`, `(x^7)^7 == x`),
        //    variable cancellation (`(a+b)-b == a`), constant-folded BrIf (`1 != 0 -> block 2`),
        //    making block 1 completely DEAD (containing a DeadBlock BrIf!).
        //  - Block 1 (Dead): unreachable block with a BrIf.
        //  - Block 2: real surviving BrIf (`a > b`) -> block 3 (trampoline -> block 5) / block 4 (value-specialized trampoline -> block 6).
        //  - Block 3 (FoldedTrampoline): empty trampoline forwarding to block 5.
        //  - Block 4 (FoldedTrampoline): value-specialized BrIf trampoline (`flag` passed as constant 0 from block 2 -> jumps to block 6!).
        //  - Block 5: return `x + 10`.
        //  - Block 6: return `x + 20`.
        let f = FunctionV2 {
            name: b"cfg_showcase".to_vec(),
            value_types: vec![
                IntTy::U32, // 0: b0 param a
                IntTy::U32, // 1: b0 param b
                IntTy::U32, // 2: c1 = 1
                IntTy::U32, // 3: c3 = 3
                IntTy::U32, // 4: c5 = 5
                IntTy::U32, // 5: c8 = 8
                IntTy::U32, // 6: c7 = 7
                IntTy::U32, // 7: a + b
                IntTy::U32, // 8: b + a (CSE with 7!)
                IntTy::U32, // 9: (a + b) - b (cancels to a!)
                IntTy::U32, // 10: a + 3
                IntTy::U32, // 11: (a + 3) + 5
                IntTy::U32, // 12: ((a + 3) + 5) - 8 (cancels to a!)
                IntTy::U32, // 13: b ^ 7
                IntTy::U32, // 14: (b ^ 7) ^ 7 (cancels to b!)
                IntTy::U32, // 15: s = v7 + v8
                // b1 (dead)
                IntTy::U32, // 16: b1 param p
                // b2
                IntTy::U32, // 17: b2 param x
                IntTy::U32, // 18: b2 param y
                IntTy::U32, // 19: b2 param s2
                IntTy::U32, // 20: cmp1 = x >u y
                IntTy::U32, // 21: cmp2 = y <u x (swapped-cmp CSE with 20!)
                IntTy::U32, // 22: zero = 0 (const flag passed to b4)
                IntTy::U32, // 23: c_or = cmp1 | cmp2 (simplifies to cmp1!)
                // b3 (empty trampoline)
                IntTy::U32, // 24: b3 param t
                // b4 (value-specialized BrIf trampoline)
                IntTy::U32, // 25: b4 param flag
                IntTy::U32, // 26: b4 param val
                // b5
                IntTy::U32, // 27: b5 param r1
                IntTy::U32, // 28: c10 = 10
                IntTy::U32, // 29: r1 + 10
                // b6
                IntTy::U32, // 30: b6 param r2
                IntTy::U32, // 31: c20 = 20
                IntTy::U32, // 32: r2 + 20
            ],
            param_count: 2,
            ret_ty: IntTy::U32,
            blocks: vec![
                // Block 0
                BlockV2 {
                    params: vec![0, 1],
                    instrs: vec![
                        InstrV2::Const { dst: 2, ty: IntTy::U32, val: 1 },
                        InstrV2::Const { dst: 3, ty: IntTy::U32, val: 3 },
                        InstrV2::Const { dst: 4, ty: IntTy::U32, val: 5 },
                        InstrV2::Const { dst: 5, ty: IntTy::U32, val: 8 },
                        InstrV2::Const { dst: 6, ty: IntTy::U32, val: 7 },
                        InstrV2::Binary { dst: 7, op: BinOpV2::Add, op_ty: IntTy::U32, lhs: 0, rhs: 1 },
                        InstrV2::Binary { dst: 8, op: BinOpV2::Add, op_ty: IntTy::U32, lhs: 1, rhs: 0 },
                        InstrV2::Binary { dst: 9, op: BinOpV2::Sub, op_ty: IntTy::U32, lhs: 7, rhs: 1 },
                        InstrV2::Binary { dst: 10, op: BinOpV2::Add, op_ty: IntTy::U32, lhs: 9, rhs: 3 },
                        InstrV2::Binary { dst: 11, op: BinOpV2::Add, op_ty: IntTy::U32, lhs: 10, rhs: 4 },
                        InstrV2::Binary { dst: 12, op: BinOpV2::Sub, op_ty: IntTy::U32, lhs: 11, rhs: 5 },
                        InstrV2::Binary { dst: 13, op: BinOpV2::Xor, op_ty: IntTy::U32, lhs: 1, rhs: 6 },
                        InstrV2::Binary { dst: 14, op: BinOpV2::Xor, op_ty: IntTy::U32, lhs: 13, rhs: 6 },
                        InstrV2::Binary { dst: 15, op: BinOpV2::Add, op_ty: IntTy::U32, lhs: 7, rhs: 8 },
                    ],
                    term: TermV2::BrIf {
                        cond: 2,
                        then_target: 2,
                        then_args: vec![12, 14, 15],
                        else_target: 1,
                        else_args: vec![15],
                    },
                },
                // Block 1 (dead because block 0's BrIf always takes then!)
                BlockV2 {
                    params: vec![16],
                    instrs: vec![],
                    term: TermV2::BrIf {
                        cond: 16,
                        then_target: 5,
                        then_args: vec![16],
                        else_target: 6,
                        else_args: vec![16],
                    },
                },
                // Block 2 (surviving branch)
                BlockV2 {
                    params: vec![17, 18, 19],
                    instrs: vec![
                        InstrV2::Binary { dst: 20, op: BinOpV2::GtU, op_ty: IntTy::U32, lhs: 17, rhs: 18 },
                        InstrV2::Binary { dst: 21, op: BinOpV2::LtU, op_ty: IntTy::U32, lhs: 18, rhs: 17 },
                        InstrV2::Const { dst: 22, ty: IntTy::U32, val: 0 },
                        InstrV2::Binary { dst: 23, op: BinOpV2::Or, op_ty: IntTy::U32, lhs: 20, rhs: 21 },
                    ],
                    term: TermV2::BrIf {
                        cond: 23,
                        then_target: 3,
                        then_args: vec![19],
                        else_target: 4,
                        else_args: vec![22, 19],
                    },
                },
                // Block 3 (empty trampoline -> block 5)
                BlockV2 {
                    params: vec![24],
                    instrs: vec![],
                    term: TermV2::Jump { target: 5, args: vec![24] },
                },
                // Block 4 (value-specialized BrIf trampoline -> block 6 when flag == 0)
                BlockV2 {
                    params: vec![25, 26],
                    instrs: vec![],
                    term: TermV2::BrIf {
                        cond: 25,
                        then_target: 5,
                        then_args: vec![26],
                        else_target: 6,
                        else_args: vec![26],
                    },
                },
                // Block 5
                BlockV2 {
                    params: vec![27],
                    instrs: vec![
                        InstrV2::Const { dst: 28, ty: IntTy::U32, val: 10 },
                        InstrV2::Binary { dst: 29, op: BinOpV2::Add, op_ty: IntTy::U32, lhs: 27, rhs: 28 },
                    ],
                    term: TermV2::Return { val: 29 },
                },
                // Block 6
                BlockV2 {
                    params: vec![30],
                    instrs: vec![
                        InstrV2::Const { dst: 31, ty: IntTy::U32, val: 20 },
                        InstrV2::Binary { dst: 32, op: BinOpV2::Add, op_ty: IntTy::U32, lhs: 30, rhs: 31 },
                    ],
                    term: TermV2::Return { val: 32 },
                },
            ],
        };
        let orig = ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: 0,
            mem_size: 0,
            entry_func: 0,
            functions: vec![f],
        };

        let art = compile_v2_verified(&orig).expect("CFG + CSE showcase must pass Gate 1 + Gate 2");
        // Dead block 1 + trampolines 3 & 4 eliminated: 7 blocks -> 4 blocks!
        assert_eq!(art.stats.orig_ir_blocks, 7);
        assert_eq!(art.stats.opt_ir_blocks, 4);
        assert!(art.stats.opt_ir_instrs < art.stats.orig_ir_instrs);

        // Verify OptCert recorded Dead (1) and FoldedTrampoline (3, 4) and hops [3]/[4] on block 2!
        assert_eq!(art.opt_cert.funcs[0].blocks[1], OptBlockRule::Dead);
        assert_eq!(art.opt_cert.funcs[0].blocks[3], OptBlockRule::FoldedTrampoline);
        assert_eq!(art.opt_cert.funcs[0].blocks[4], OptBlockRule::FoldedTrampoline);
        assert_eq!(
            art.opt_cert.funcs[0].blocks[2],
            OptBlockRule::Live {
                opt_block: 1,
                edge1_hops: vec![3],
                edge2_hops: vec![4],
            }
        );

        // Verify branch trace covers ALL 4 orig BrIf blocks:
        //  block 0 -> ConstantFolded { taken: true }
        //  block 1 -> DeadBlock
        //  block 2 -> Emitted { opt_block: 1, ... }
        //  block 4 -> JumpThreaded
        assert_eq!(art.branch_trace.len(), 4);
        assert_eq!(art.branch_trace[0].orig_block, 0);
        assert_eq!(art.branch_trace[0].kind, Rv32iBranchTraceKind::ConstantFolded { taken: true });
        assert_eq!(art.branch_trace[1].orig_block, 1);
        assert_eq!(art.branch_trace[1].kind, Rv32iBranchTraceKind::DeadBlock);
        assert_eq!(art.branch_trace[2].orig_block, 2);
        assert!(matches!(
            art.branch_trace[2].kind,
            Rv32iBranchTraceKind::Emitted { opt_block: 1, .. }
        ));
        assert_eq!(art.branch_trace[3].orig_block, 4);
        assert_eq!(art.branch_trace[3].kind, Rv32iBranchTraceKind::JumpThreaded);

        // Semantic agreement on both branches
        for (a, b, expect) in [(10u64, 3u64, 36u64), (3, 10, 46), (5, 5, 40)] {
            let r_orig = eval_v2_module(&orig, 0, &[a, b], &[], 50).unwrap();
            let r_opt = eval_v2_module(&art.opt_module, 0, &[a, b], &[], 50).unwrap();
            assert_eq!(r_orig.value, expect);
            assert_eq!(r_opt.value, expect);
        }

        // Negative witness tests: corrupted OptCert MUST be rejected by Gate 1!
        // N1: Mark entry block 0 as Dead
        let mut bad_cert = art.opt_cert.clone();
        bad_cert.funcs[0].blocks[0] = OptBlockRule::Dead;
        assert!(!validate_ir_opt(&orig, &art.opt_module, &bad_cert));

        // N2: Mark trampoline hop 3 as Dead (live block 2 threads through 3 -> must reject!)
        let mut bad_cert = art.opt_cert.clone();
        bad_cert.funcs[0].blocks[3] = OptBlockRule::Dead;
        assert!(!validate_ir_opt(&orig, &art.opt_module, &bad_cert));

        // N3: Drop hop [3] from block 2's edge1_hops
        let mut bad_cert = art.opt_cert.clone();
        bad_cert.funcs[0].blocks[2] = OptBlockRule::Live {
            opt_block: 1,
            edge1_hops: vec![],
            edge2_hops: vec![4],
        };
        assert!(!validate_ir_opt(&orig, &art.opt_module, &bad_cert));

        // N4: Wrong opt_block renumbering (swap opt_block 2 and 3 for orig blocks 5 and 6)
        let mut bad_cert = art.opt_cert.clone();
        bad_cert.funcs[0].blocks[5] = OptBlockRule::Live {
            opt_block: 3,
            edge1_hops: vec![],
            edge2_hops: vec![],
        };
        bad_cert.funcs[0].blocks[6] = OptBlockRule::Live {
            opt_block: 2,
            edge1_hops: vec![],
            edge2_hops: vec![],
        };
        assert!(!validate_ir_opt(&orig, &art.opt_module, &bad_cert));

        // N5: Mark live target block 5 as FoldedTrampoline
        let mut bad_cert = art.opt_cert.clone();
        bad_cert.funcs[0].blocks[5] = OptBlockRule::FoldedTrampoline;
        assert!(!validate_ir_opt(&orig, &art.opt_module, &bad_cert));

        // N6: Corrupt entry opt_block to 1 instead of 0
        let mut bad_cert = art.opt_cert.clone();
        bad_cert.funcs[0].blocks[0] = OptBlockRule::Live {
            opt_block: 1,
            edge1_hops: vec![],
            edge2_hops: vec![],
        };
        assert!(!validate_ir_opt(&orig, &art.opt_module, &bad_cert));

        // N7: Disguise unreferenced dead BrIf block 1 as FoldedTrampoline -> must reject!
        let mut bad_cert = art.opt_cert.clone();
        bad_cert.funcs[0].blocks[1] = OptBlockRule::FoldedTrampoline;
        assert!(!validate_ir_opt(&orig, &art.opt_module, &bad_cert));
    }

    /// Trap-bearing MiniIR v2 modules compile and validate through Gate 1, Gate 2, and
    /// branch traceability, and both validators fail closed on tampered trap certificates/bytes.
    #[test]
    fn verified_pipeline_supports_and_validates_trap_ir() {
        use magnetite_v2_validator::{
            encode_instr, OptBlockRule, Rv32iBranchTraceKind, Rv32iInstr, REG_RA, REG_ZERO,
        };

        let trap_fn = FunctionV2 {
            name: b"trap_probe".to_vec(),
            value_types: vec![IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32],
            param_count: 1,
            ret_ty: IntTy::U32,
            blocks: vec![
                BlockV2 {
                    params: vec![0],
                    instrs: vec![InstrV2::Const {
                        dst: 1,
                        ty: IntTy::U32,
                        val: 0,
                    }],
                    term: TermV2::BrIf {
                        cond: 0,
                        then_target: 1,
                        then_args: vec![1],
                        else_target: 2,
                        else_args: vec![1],
                    },
                },
                BlockV2 {
                    params: vec![2],
                    instrs: Vec::new(),
                    term: TermV2::Trap,
                },
                BlockV2 {
                    params: vec![3],
                    instrs: Vec::new(),
                    term: TermV2::Return { val: 3 },
                },
            ],
        };
        let trap_module = ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: magnetite_ir_v2::MINI_IR_V2_FEATURE_TRAP,
            mem_size: 0,
            entry_func: 0,
            functions: vec![trap_fn],
        };
        assert!(magnetite_ir_v2::validate_v2_module(&trap_module));

        let opt_art = compile_v2_verified(&trap_module).expect("verified trap compile");
        let base_art = compile_v2_baseline(&trap_module).expect("baseline trap compile");
        assert_eq!(opt_art.branch_trace.len(), 1);
        assert_eq!(base_art.branch_trace.len(), 1);
        assert!(matches!(
            opt_art.branch_trace[0].kind,
            Rv32iBranchTraceKind::Emitted { .. }
        ));
        assert!(matches!(
            base_art.branch_trace[0].kind,
            Rv32iBranchTraceKind::Emitted { .. }
        ));

        // The trap block must end in inline `jal x0, 0` (`0x0000_006F`) with no epilogue.
        let trap_bplan = &base_art.plan.funcs[0].blocks[1];
        assert!(trap_bplan.end_idx > trap_bplan.start_idx);
        let trap_word_idx = (trap_bplan.end_idx - 1) as usize;
        let jal_self = encode_instr(Rv32iInstr::Jal {
            rd: REG_ZERO,
            imm21: 0,
        });
        assert_eq!(jal_self, 0x0000_006F);
        let emitted_word = u32::from_le_bytes([
            base_art.code_bytes[trap_word_idx * 4],
            base_art.code_bytes[trap_word_idx * 4 + 1],
            base_art.code_bytes[trap_word_idx * 4 + 2],
            base_art.code_bytes[trap_word_idx * 4 + 3],
        ]);
        assert_eq!(emitted_word, jal_self);

        // --- Gate 1 negative tests ---
        let id_cert = identity_opt_cert(&trap_module);
        assert!(validate_ir_opt(&trap_module, &trap_module, &id_cert));

        // G1-1: Turning a trap block into a return must be rejected.
        let mut trap_to_ret = trap_module.clone();
        trap_to_ret.functions[0].blocks[1].term = TermV2::Return { val: 2 };
        assert!(!validate_ir_opt(&trap_module, &trap_to_ret, &id_cert));

        // G1-2: Turning a return block into a trap must be rejected.
        let mut ret_to_trap = trap_module.clone();
        ret_to_trap.functions[0].blocks[2].term = TermV2::Trap;
        assert!(!validate_ir_opt(&trap_module, &ret_to_trap, &id_cert));

        // G1-3: Turning a trap block into a jump to return must be rejected.
        let mut trap_to_jump = trap_module.clone();
        trap_to_jump.functions[0].blocks[1].term = TermV2::Jump {
            target: 2,
            args: vec![2],
        };
        assert!(!validate_ir_opt(&trap_module, &trap_to_jump, &id_cert));

        // G1-4: Marking a reachable trap block as Dead or FoldedTrampoline must be rejected.
        let mut dead_trap = id_cert.clone();
        dead_trap.funcs[0].blocks[1] = OptBlockRule::Dead;
        assert!(!validate_ir_opt(&trap_module, &trap_module, &dead_trap));
        let mut folded_trap = id_cert.clone();
        folded_trap.funcs[0].blocks[1] = OptBlockRule::FoldedTrampoline;
        assert!(!validate_ir_opt(&trap_module, &trap_module, &folded_trap));

        // G1-5: Non-empty edge1_hops or edge2_hops on a Trap block must be rejected.
        let mut hops1_trap = id_cert.clone();
        hops1_trap.funcs[0].blocks[1] = OptBlockRule::Live {
            opt_block: 1,
            edge1_hops: vec![2],
            edge2_hops: vec![],
        };
        assert!(!validate_ir_opt(&trap_module, &trap_module, &hops1_trap));
        let mut hops2_trap = id_cert.clone();
        hops2_trap.funcs[0].blocks[1] = OptBlockRule::Live {
            opt_block: 1,
            edge1_hops: vec![],
            edge2_hops: vec![2],
        };
        assert!(!validate_ir_opt(&trap_module, &trap_module, &hops2_trap));

        // --- Gate 2 negative tests ---
        assert!(validate_rv32i_v2(
            &trap_module,
            &base_art.plan,
            &base_art.code_bytes
        ));

        // G2-1: Replacing `jal x0, 0` with `ret` (`jalr x0, ra, 0`) must be rejected.
        let mut bytes_ret = base_art.code_bytes.clone();
        let ret_word = encode_instr(Rv32iInstr::Jalr {
            rd: REG_ZERO,
            rs1: REG_RA,
            imm12: 0,
        })
        .to_le_bytes();
        bytes_ret[trap_word_idx * 4..trap_word_idx * 4 + 4].copy_from_slice(&ret_word);
        assert!(!validate_rv32i_v2(&trap_module, &base_art.plan, &bytes_ret));

        // G2-2: Replacing `jal x0, 0` with non-zero offset `jal x0, 4` must be rejected.
        let mut bytes_nz = base_art.code_bytes.clone();
        let nz_word = encode_instr(Rv32iInstr::Jal {
            rd: REG_ZERO,
            imm21: 4,
        })
        .to_le_bytes();
        bytes_nz[trap_word_idx * 4..trap_word_idx * 4 + 4].copy_from_slice(&nz_word);
        assert!(!validate_rv32i_v2(&trap_module, &base_art.plan, &bytes_nz));

        // G2-3: Empty trap block slice (`end_idx == start_idx`) must be rejected.
        let mut bad_plan = base_art.plan.clone();
        bad_plan.funcs[0].blocks[1].end_idx = bad_plan.funcs[0].blocks[1].start_idx;
        assert!(!validate_rv32i_v2(
            &trap_module,
            &bad_plan,
            &base_art.code_bytes
        ));

        // --- Pre-trap observable effect preservation ---
        let trap_mem_mod = ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: magnetite_ir_v2::MINI_IR_V2_FEATURE_TRAP,
            mem_size: 16,
            entry_func: 0,
            functions: vec![FunctionV2 {
                name: b"trap_store".to_vec(),
                value_types: vec![IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32],
                param_count: 2,
                ret_ty: IntTy::U32,
                blocks: vec![
                    BlockV2 {
                        params: vec![0, 1],
                        instrs: vec![],
                        term: TermV2::BrIf {
                            cond: 0,
                            then_target: 1,
                            then_args: vec![1],
                            else_target: 2,
                            else_args: vec![1],
                        },
                    },
                    BlockV2 {
                        params: vec![2],
                        instrs: vec![
                            InstrV2::Const {
                                dst: 4,
                                ty: IntTy::U32,
                                val: 0,
                            },
                            InstrV2::Store {
                                width: MemWidth::Word,
                                addr: 4,
                                val: 2,
                            },
                        ],
                        term: TermV2::Trap,
                    },
                    BlockV2 {
                        params: vec![3],
                        instrs: vec![],
                        term: TermV2::Return { val: 3 },
                    },
                ],
            }],
        };
        assert!(magnetite_ir_v2::validate_v2_module(&trap_mem_mod));
        let mem_opt = compile_v2_verified(&trap_mem_mod).expect("verified trap+store compile");
        let mem_base = compile_v2_baseline(&trap_mem_mod).expect("baseline trap+store compile");
        assert!(validate_rv32i_v2(
            &mem_opt.opt_module,
            &mem_opt.plan,
            &mem_opt.code_bytes
        ));
        // Gate 1 rejects dropping the Store before Trap.
        let mut dropped_store = trap_mem_mod.clone();
        dropped_store.functions[0].blocks[1].instrs.clear();
        assert!(!validate_ir_opt(
            &trap_mem_mod,
            &dropped_store,
            &identity_opt_cert(&trap_mem_mod)
        ));
        // Gate 2 rejects truncating the trap block to skip the Store.
        let mut skip_store_plan = mem_base.plan.clone();
        let mem_trap_end = skip_store_plan.funcs[0].blocks[1].end_idx;
        skip_store_plan.funcs[0].blocks[1].start_idx = mem_trap_end - 1;
        assert!(!validate_rv32i_v2(
            &trap_mem_mod,
            &skip_store_plan,
            &mem_base.code_bytes
        ));

        // Declaring trap capability without using a trap remains compilable.
        let mut flag_only = sample_gcd_module();
        flag_only.feature_flags = magnetite_ir_v2::MINI_IR_V2_FEATURE_TRAP;
        assert!(compile_v2_verified(&flag_only).is_ok());
    }

    fn sample_narrow_all_ops_module() -> ModuleV2 {
        let f = FunctionV2 {
            name: b"narrow_mix".to_vec(),
            value_types: vec![
                IntTy::I8,  // 0: param a
                IntTy::I8,  // 1: param b
                IntTy::I8,  // 2: a + b
                IntTy::I8,  // 3: a << b
                IntTy::I8,  // 4: a >>s b
                IntTy::U32, // 5: a <s b
                IntTy::I16, // 6: sext i8 -> i16
                IntTy::U16, // 7: bitcast i16 -> u16
                IntTy::U64, // 8: zext u16 -> u64
                IntTy::I32, // 9: trunc u64 -> i32
                IntTy::U8,  // 10: trunc i32 -> u8
                IntTy::U8,  // 11: shr_u u8
            ],
            param_count: 2,
            ret_ty: IntTy::U8,
            blocks: vec![BlockV2 {
                params: vec![0, 1],
                instrs: vec![
                    InstrV2::Binary { dst: 2, op: BinOpV2::Add, op_ty: IntTy::I8, lhs: 0, rhs: 1 },
                    InstrV2::Binary { dst: 3, op: BinOpV2::Shl, op_ty: IntTy::I8, lhs: 2, rhs: 1 },
                    InstrV2::Binary { dst: 4, op: BinOpV2::ShrS, op_ty: IntTy::I8, lhs: 3, rhs: 1 },
                    InstrV2::Binary { dst: 5, op: BinOpV2::LtS, op_ty: IntTy::I8, lhs: 4, rhs: 1 },
                    InstrV2::Cast { dst: 6, op: CastOp::SExt, src_ty: IntTy::I8, dst_ty: IntTy::I16, src: 4 },
                    InstrV2::Cast { dst: 7, op: CastOp::Bitcast, src_ty: IntTy::I16, dst_ty: IntTy::U16, src: 6 },
                    InstrV2::Cast { dst: 8, op: CastOp::ZExt, src_ty: IntTy::U16, dst_ty: IntTy::U64, src: 7 },
                    InstrV2::Cast { dst: 9, op: CastOp::Trunc, src_ty: IntTy::U64, dst_ty: IntTy::I32, src: 8 },
                    InstrV2::Cast { dst: 10, op: CastOp::Trunc, src_ty: IntTy::I32, dst_ty: IntTy::U8, src: 9 },
                    InstrV2::Binary { dst: 11, op: BinOpV2::ShrU, op_ty: IntTy::U8, lhs: 10, rhs: 10 },
                ],
                term: TermV2::Return { val: 11 },
            }],
        };
        ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: 0,
            mem_size: 0,
            entry_func: 0,
            functions: vec![f],
        }
    }

    #[test]
    fn wasm_v2_verified_pipeline_accepts_gcd_mem_narrow_and_trap() {
        use magnetite_v2_validator::decode_wasm_v2_module;

        let gcd = sample_gcd_module();
        let gcd_art = compile_v2_wasm_verified(&gcd).expect("gcd Wasm v2 must pass Gate 1 + Gate 2");
        let gcd_dec = decode_wasm_v2_module(&gcd_art.wasm_bytes).expect("must decode");
        assert!(gcd_dec.memories.is_empty());
        assert_eq!(gcd_dec.exports.len(), 1);
        assert!(validate_v2_wasm_pipeline(
            &gcd,
            &gcd_art.opt_module,
            &gcd_art.opt_cert,
            &gcd_art.plan,
            &gcd_art.wasm_bytes
        ));

        let mem = sample_u64_mem_module();
        let mem_art = compile_v2_wasm_verified(&mem).expect("u64_mem Wasm v2 must pass Gate 1 + Gate 2");
        let mem_dec = decode_wasm_v2_module(&mem_art.wasm_bytes).expect("must decode");
        assert_eq!(mem_dec.memories.len(), 1);
        assert_eq!(mem_dec.memories[0].min, 1);
        assert_eq!(mem_dec.memories[0].max, Some(1));
        assert_eq!(mem_dec.exports.len(), 2);

        let narrow = sample_narrow_all_ops_module();
        assert!(compile_v2_wasm_verified(&narrow).is_ok());

        let trap_mod = ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: magnetite_ir_v2::MINI_IR_V2_FEATURE_TRAP,
            mem_size: 16,
            entry_func: 0,
            functions: vec![FunctionV2 {
                name: b"trap_mem".to_vec(),
                value_types: vec![IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32],
                param_count: 2,
                ret_ty: IntTy::U32,
                blocks: vec![
                    BlockV2 {
                        params: vec![0, 1],
                        instrs: vec![],
                        term: TermV2::BrIf {
                            cond: 0,
                            then_target: 1,
                            then_args: vec![1],
                            else_target: 2,
                            else_args: vec![1],
                        },
                    },
                    BlockV2 {
                        params: vec![2],
                        instrs: vec![
                            InstrV2::Const { dst: 4, ty: IntTy::U32, val: 0 },
                            InstrV2::Store { width: MemWidth::Word, addr: 4, val: 2 },
                        ],
                        term: TermV2::Trap,
                    },
                    BlockV2 {
                        params: vec![3],
                        instrs: vec![],
                        term: TermV2::Return { val: 3 },
                    },
                ],
            }],
        };
        assert!(compile_v2_wasm_verified(&trap_mod).is_ok());
    }

    #[test]
    fn wasm_v2_gate2_rejects_opcode_mask_br_brtable_store_trap_local_byte_and_memory_mutations() {
        use magnetite_v2_validator::wasm_bin::{
            OP_I32_ADD, OP_I32_AND, OP_I32_STORE, OP_I32_SUB, OP_I64_STORE, OP_RETURN,
            OP_UNREACHABLE, WASM_LIMITS_MIN_MAX, WASM_SECTION_MEMORY,
        };

        let gcd = sample_gcd_module();
        let gcd_art = compile_v2_wasm_verified(&gcd).unwrap();
        assert!(validate_wasm_v2(&gcd_art.opt_module, &gcd_art.plan, &gcd_art.wasm_bytes));

        // Helper: find first occurrence of opcode byte inside code section payload.
        let find_in_bytes = |bytes: &[u8], start: usize, needle: u8| -> usize {
            bytes[start..].iter().position(|&b| b == needle).unwrap() + start
        };
        let code_sec_off = find_in_bytes(&gcd_art.wasm_bytes, 8, 0x0A);

        // 1. Wrong opcode (`i32.add` -> `i32.sub`).
        let mut bad_op = gcd_art.wasm_bytes.clone();
        let add_pos = find_in_bytes(&bad_op, code_sec_off, OP_I32_ADD);
        bad_op[add_pos] = OP_I32_SUB;
        assert!(!validate_wasm_v2(&gcd_art.opt_module, &gcd_art.plan, &bad_op), "wrong opcode must fail");

        // 2. Dropped narrow mask (`i32.and` -> `i32.or` in narrow_mix).
        let narrow = sample_narrow_all_ops_module();
        let narrow_art = compile_v2_wasm_verified(&narrow).unwrap();
        let n_code_off = find_in_bytes(&narrow_art.wasm_bytes, 8, 0x0A);
        let and_pos = find_in_bytes(&narrow_art.wasm_bytes, n_code_off, OP_I32_AND);
        let mut bad_mask = narrow_art.wasm_bytes.clone();
        bad_mask[and_pos] = 0x72; // OP_I32_OR
        assert!(!validate_wasm_v2(&narrow_art.opt_module, &narrow_art.plan, &bad_mask), "mutated mask must fail");

        // 3. Wrong `br` depth (mutate immediate of first `0x0C` inside code section).
        let mut bad_br = gcd_art.wasm_bytes.clone();
        let br_pos = find_in_bytes(&bad_br, code_sec_off, 0x0C);
        bad_br[br_pos + 1] = bad_br[br_pos + 1].wrapping_add(1);
        assert!(!validate_wasm_v2(&gcd_art.opt_module, &gcd_art.plan, &bad_br), "wrong br depth must fail");

        // 4. Wrong `br_table` entry (mutate first label entry of first `0x0E`).
        let mut bad_bt = gcd_art.wasm_bytes.clone();
        let bt_pos = find_in_bytes(&bad_bt, code_sec_off, 0x0E);
        bad_bt[bt_pos + 2] = 1; // label 0 -> 1 instead of 0
        assert!(!validate_wasm_v2(&gcd_art.opt_module, &gcd_art.plan, &bad_bt), "wrong br_table entry must fail");

        // 5. Dropped store (`i64.store` -> `i32.store` in u64_mem).
        let mem = sample_u64_mem_module();
        let mem_art = compile_v2_wasm_verified(&mem).unwrap();
        let m_code_off = find_in_bytes(&mem_art.wasm_bytes, 8, 0x0A);
        let mut bad_store = mem_art.wasm_bytes.clone();
        let st_pos = find_in_bytes(&bad_store, m_code_off, OP_I64_STORE);
        bad_store[st_pos] = OP_I32_STORE;
        assert!(!validate_wasm_v2(&mem_art.opt_module, &mem_art.plan, &bad_store), "mutated store must fail");

        // 6. Dropped trap/`unreachable` (replace `unreachable` with `return` in trap block).
        let trap_mod = ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: magnetite_ir_v2::MINI_IR_V2_FEATURE_TRAP,
            mem_size: 0,
            entry_func: 0,
            functions: vec![FunctionV2 {
                name: b"t".to_vec(),
                value_types: vec![IntTy::U32],
                param_count: 1,
                ret_ty: IntTy::U32,
                blocks: vec![BlockV2 {
                    params: vec![0],
                    instrs: vec![],
                    term: TermV2::Trap,
                }],
            }],
        };
        let trap_art = compile_v2_wasm_verified(&trap_mod).unwrap();
        let t_code_off = find_in_bytes(&trap_art.wasm_bytes, 8, 0x0A);
        let mut bad_trap = trap_art.wasm_bytes.clone();
        let unreach_pos = find_in_bytes(&bad_trap, t_code_off, OP_UNREACHABLE);
        bad_trap[unreach_pos] = OP_RETURN;
        assert!(!validate_wasm_v2(&trap_art.opt_module, &trap_art.plan, &bad_trap), "dropped trap must fail");

        // 7. Wrong local index (plan mutation).
        let mut bad_plan = gcd_art.plan.clone();
        bad_plan.funcs[0].val_locals[2] = bad_plan.funcs[0].val_locals[3];
        assert!(!validate_wasm_v2(&gcd_art.opt_module, &bad_plan, &gcd_art.wasm_bytes), "wrong local index must fail");

        // 8. Mutated `.wasm` header magic byte.
        let mut bad_hdr = gcd_art.wasm_bytes.clone();
        bad_hdr[0] ^= 0x01;
        assert!(!validate_wasm_v2(&gcd_art.opt_module, &gcd_art.plan, &bad_hdr), "mutated header byte must fail");

        // 9a. Missing memory section when mem_size > 0 (use gcd bytes for mem module, and change mem_size).
        let mut mem_missing_sec = gcd_art.opt_module.clone();
        mem_missing_sec.mem_size = 16;
        assert!(!validate_wasm_v2(&mem_missing_sec, &gcd_art.plan, &gcd_art.wasm_bytes), "missing memory section must fail");

        // 9b. Extra memory section when mem_size == 0 (inject a minimal Memory section before Export).
        let exp_pos = find_in_bytes(&gcd_art.wasm_bytes, 8, 0x07);
        let mut extra_mem_bytes = Vec::new();
        extra_mem_bytes.extend_from_slice(&gcd_art.wasm_bytes[..exp_pos]);
        extra_mem_bytes.extend_from_slice(&[WASM_SECTION_MEMORY, 4, 1, WASM_LIMITS_MIN_MAX, 1, 1]);
        extra_mem_bytes.extend_from_slice(&gcd_art.wasm_bytes[exp_pos..]);
        assert!(!validate_wasm_v2(&gcd_art.opt_module, &gcd_art.plan, &extra_mem_bytes), "extra memory section must fail");

        // 10. Aliasing live block params in plan must fail; trailing garbage byte must fail.
        let mut bad_trailing = gcd_art.wasm_bytes.clone();
        bad_trailing.push(0x00);
        assert!(!validate_wasm_v2(&gcd_art.opt_module, &gcd_art.plan, &bad_trailing), "trailing byte must fail");

        // 11. Wrong `memarg.align` must fail.
        let mut bad_align = mem_art.wasm_bytes.clone();
        bad_align[st_pos + 1] = 0; // align=0 instead of 3 for i64.store
        assert!(!validate_wasm_v2(&mem_art.opt_module, &mem_art.plan, &bad_align), "wrong memarg align must fail");
    }

    #[test]
    fn wasm_v2_brif_i64_cond_accepted_and_missing_ne_rejected() {
        use magnetite_v2_validator::wasm_bin::{OP_I64_CONST, OP_I64_NE, OP_IF};

        let m = ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: 0,
            mem_size: 0,
            entry_func: 0,
            functions: vec![FunctionV2 {
                name: b"brif_u64".to_vec(),
                value_types: vec![IntTy::U64, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32],
                param_count: 1,
                ret_ty: IntTy::U32,
                blocks: vec![
                    BlockV2 {
                        params: vec![0],
                        instrs: vec![],
                        term: TermV2::BrIf {
                            cond: 0,
                            then_target: 1,
                            then_args: vec![],
                            else_target: 2,
                            else_args: vec![],
                        },
                    },
                    BlockV2 {
                        params: vec![],
                        instrs: vec![InstrV2::Const { dst: 1, ty: IntTy::U32, val: 11 }],
                        term: TermV2::Return { val: 1 },
                    },
                    BlockV2 {
                        params: vec![],
                        instrs: vec![InstrV2::Const { dst: 2, ty: IntTy::U32, val: 22 }],
                        term: TermV2::Return { val: 2 },
                    },
                ],
            }],
        };

        let art = compile_v2_wasm_verified(&m).expect("u64 BrIf cond must pass Gate 1 + Gate 2");
        assert!(validate_wasm_v2(&art.opt_module, &art.plan, &art.wasm_bytes));

        // Verify emitted sequence contains `i64.const 0; i64.ne; if (empty)` inside code section.
        let code_off = art.wasm_bytes[8..].iter().position(|&b| b == 0x0A).unwrap() + 8;
        let pat = [OP_I64_CONST, 0x00, OP_I64_NE, OP_IF, 0x40];
        let pat_pos = art.wasm_bytes[code_off..]
            .windows(pat.len())
            .position(|w| w == pat)
            .expect("must emit i64.const 0; i64.ne; if (empty)")
            + code_off;

        // Mutating `i64.ne` to `i64.eq` must fail Gate 2.
        let mut bad_eq = art.wasm_bytes.clone();
        bad_eq[pat_pos + 2] = 0x51; // OP_I64_EQ
        assert!(!validate_wasm_v2(&art.opt_module, &art.plan, &bad_eq));

        // Dropping `i64.const 0; i64.ne` (shrinking code body + code section size by 3 bytes) must fail Gate 2.
        let mut dropped_ne = Vec::new();
        dropped_ne.extend_from_slice(&art.wasm_bytes[..pat_pos]);
        dropped_ne.extend_from_slice(&art.wasm_bytes[pat_pos + 3..]);
        // Adjust 1-byte LEB section size and body size (both < 128 here).
        dropped_ne[code_off + 1] = art.wasm_bytes[code_off + 1] - 3;
        dropped_ne[code_off + 3] = art.wasm_bytes[code_off + 3] - 3;
        assert!(!validate_wasm_v2(&art.opt_module, &art.plan, &dropped_ne));
    }
}
