//! Cross-engine compatibility and execution tests for Magnetite Milestone 1.
//!
//! Runs the **exact same emitted `.wasm` bytes** produced by `magnetite-wasm-core`
//! (with zero post-processing) through:
//! 1. `magnetite_ir::eval_module` (backend-independent MiniIR v1 reference semantics),
//! 2. `wasmparser` (`=0.264.0`) with strict WebAssembly Core 1.0 MVP features only,
//! 3. NASA `spacewasm` (`v0.7.1`, rev `3351f27b35c1082e99ce34cf1ddec6c0d460b62a`,
//!    with `strict-assertions` and zero-allocation execution-phase checking),
//! 4. `wasmi` (`=2.0.5`), an independently implemented WebAssembly interpreter.
//!
//! NOTE: Passing tests on SpaceWasm and Wasmi provide runtime integration evidence only;
//! they do NOT replace the formal Lean 4 semantic preservation and implementation
//! refinement proofs, nor do they prove runtime/host/hardware correctness, WCET, or
//! flight certification.

use std::alloc::Layout;
use std::cell::RefCell;
use std::ptr::NonNull;

use magnetite_cli::cert::{render_lean_certificate, render_manifest_json};
use magnetite_cli::examples::{
    sample_add_sub, sample_bitwise_mix, sample_clamp_u32, sample_const_answer, sample_tmr_voter,
};
use magnetite_ir::{
    eval_module, BinOp, Expr, Function, Module as IrModule, FEATURE_CALLS, FEATURE_EXCEPTIONS,
    FEATURE_FLOATS, FEATURE_GC, FEATURE_GLOBALS, FEATURE_IMPORTS, FEATURE_LOOPS, FEATURE_MEMORY,
    FEATURE_SIMD, FEATURE_START, FEATURE_TABLES, FEATURE_THREADS, FEATURE_WASI, MINI_IR_VERSION,
};
use magnetite_wasm_core::{
    compile_module_with_config, CompileConfig, CompileError, MAX_CONTROL_DEPTH,
    MAX_EXPORT_NAME_LEN, MAX_EXPR_NODES, MAX_EXTRA_LOCALS, MAX_PARAMS, MAX_STACK_DEPTH,
};
use spacewasm::{
    global_allocator, AllocError, Allocator, CodeBuilder, CompilerOptions, Engine as SpaceEngine,
    ExportDesc, InnerVec, Interpreter, InterpreterResult, InterpreterRunner, Module as SpaceModule,
    Ref as SpaceRef, ValType as SpaceValType, Value as SpaceValue, WasmMemoryAllocator, WasmRef,
    WasmStream,
};

// ============================================================================
// SpaceWasm Global Allocator & Stream Harness (Zero-Allocation Execution Guard)
// ============================================================================

#[derive(Clone, Copy)]
enum AllocPhase {
    Unchecked,
    Locked,
}

thread_local! {
    static ALLOC_PHASE: RefCell<AllocPhase> = const { RefCell::new(AllocPhase::Unchecked) };
}

struct PhaseGuard(AllocPhase);
impl Drop for PhaseGuard {
    fn drop(&mut self) {
        ALLOC_PHASE.with(|p| p.replace(self.0));
    }
}

fn enter_locked_execution() -> PhaseGuard {
    let prev = ALLOC_PHASE.with(|p| p.replace(AllocPhase::Locked));
    PhaseGuard(prev)
}

struct SpaceTestAllocator;

unsafe impl Allocator for SpaceTestAllocator {
    unsafe fn alloc(&self, layout: Layout) -> Result<*mut u8, AllocError> {
        ALLOC_PHASE.with(|p| {
            if matches!(*p.borrow(), AllocPhase::Locked) {
                panic!("SpaceWasm unexpectedly allocated heap memory during pure execution");
            }
        });
        let ptr = unsafe { std::alloc::alloc(layout) };
        if ptr.is_null() {
            Err(AllocError::AllocationFailed)
        } else {
            Ok(ptr)
        }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        ALLOC_PHASE.with(|p| {
            if matches!(*p.borrow(), AllocPhase::Locked) {
                panic!("SpaceWasm unexpectedly deallocated heap memory during pure execution");
            }
        });
        unsafe { std::alloc::dealloc(ptr, layout) }
    }
}

global_allocator!(SpaceTestAllocator, SpaceTestAllocator);

struct SpaceMemAllocator;
impl WasmMemoryAllocator for SpaceMemAllocator {
    fn allocate(&self, layout: Layout) -> Result<NonNull<u8>, AllocError> {
        unsafe { NonNull::new(std::alloc::alloc(layout)).ok_or(AllocError::AllocationFailed) }
    }

    fn reallocate(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        layout: Layout,
    ) -> Result<NonNull<u8>, AllocError> {
        unsafe {
            NonNull::new(std::alloc::realloc(ptr.as_ptr(), old_layout, layout.size()))
                .ok_or(AllocError::AllocationFailed)
        }
    }

    fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        unsafe { std::alloc::dealloc(ptr.as_ptr(), layout) }
    }
}

struct SliceStream {
    buf: Vec<u8>,
    consumed: bool,
}

impl SliceStream {
    fn new(bytes: &[u8]) -> Self {
        Self {
            buf: bytes.to_vec(),
            consumed: false,
        }
    }
}

impl WasmStream for SliceStream {
    fn read(&mut self) -> Result<Option<InnerVec<u8>>, u8> {
        if self.consumed {
            return Ok(None);
        }
        self.consumed = true;
        let inner = unsafe {
            InnerVec::from_raw_parts(self.buf.as_mut_ptr(), self.buf.len(), self.buf.len())
        };
        Ok(Some(inner))
    }

    fn return_(&mut self, _chunk: InnerVec<u8>) {}
}

// ============================================================================
// Engine Runners
// ============================================================================

/// Strictly validate `.wasm` bytes against WebAssembly Core 1.0 (MVP) only —
/// rejecting every post-1.0 proposal (multi-value, sign-ext, bulk-memory, SIMD, etc.).
fn validate_strict_wasm_core_1_0(wasm_bytes: &[u8]) {
    let mut validator = wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::WASM1);
    validator
        .validate_all(wasm_bytes)
        .expect("wasmparser strict WebAssembly Core 1.0 validation must succeed");
}

/// Load, check pure profile invariants, and execute `export_name` on pinned NASA SpaceWasm v0.7.1.
fn exec_spacewasm(wasm_bytes: &[u8], export_name: &str, args: &[u32]) -> u32 {
    const MAX_CTRL: usize = 64;
    const MAX_STACK: usize = 128;

    let mut engine = SpaceEngine::new(256, 64, spacewasm::vec![]).expect("SpaceWasm Engine::new");
    let mut code_builder = CodeBuilder::new(CompilerOptions {
        allow_memory_grow: false,
        max_backpatch_iterations: None,
        max_code_pages: 16,
    })
    .expect("SpaceWasm CodeBuilder::new");

    let mut stream = SliceStream::new(wasm_bytes);
    let mem_alloc = spacewasm::Rc::new(SpaceMemAllocator)
        .expect("SpaceMemAllocator Rc")
        .into_wasm_memory_allocator();

    let module = SpaceModule::new::<MAX_CTRL, MAX_STACK>(
        "",
        &mut stream,
        &mut engine.store,
        &mut code_builder,
        mem_alloc,
    )
    .expect("SpaceWasm Module::new must decode and validate cleanly");

    // Verify restricted profile structural properties inside SpaceWasm's decoded module.
    assert!(module.imports.is_empty(), "must have zero imports");
    assert!(module.memory.is_none(), "must have zero memories");
    assert!(module.table.is_none(), "must have zero tables");
    assert!(module.globals.is_empty(), "must have zero globals");
    assert!(module.start.is_none(), "must have no start function");
    assert_eq!(module.exports.len(), 1, "must have exactly one export");

    let module_ref = engine
        .push_module(module)
        .expect("SpaceWasm push_module must succeed");

    let func_ref = {
        let loaded = &engine.store.modules()[module_ref.0 as usize];
        let export = loaded
            .exports
            .iter()
            .find(|e| e.name == export_name)
            .expect("export must exist in SpaceWasm module");
        let func_idx = match export.desc {
            ExportDesc::Func(idx) => idx,
            _ => panic!("export must be a function"),
        };
        match loaded
            .get_func_ref(func_idx)
            .expect("function ref must exist")
        {
            SpaceRef::Module(idx) => WasmRef {
                module: module_ref,
                index: idx,
            },
            _ => panic!("expected module function ref"),
        }
    };

    let sw_args: Vec<SpaceValue> = args.iter().map(|&v| SpaceValue::I32(v as i32)).collect();

    // Pure execution: assert zero heap allocation/deallocation inside SpaceWasm!
    let run_res = {
        let _locked = enter_locked_execution();
        engine
            .invoke(func_ref, &sw_args)
            .expect("SpaceWasm invoke must succeed");
        Interpreter.run(code_builder.pages(), &mut engine, 100_000)
    };

    assert!(
        matches!(run_res, InterpreterResult::Finished),
        "SpaceWasm must finish without trapping or running out of fuel, got {run_res:?}"
    );
    let val = engine
        .result
        .expect("SpaceWasm must produce an i32 result")
        .to_value(SpaceValType::I32);
    match val {
        SpaceValue::I32(i) => i as u32,
        other => panic!("expected SpaceWasm Value::I32, got {other:?}"),
    }
}

/// Load and execute `export_name` on pinned `wasmi` (`=2.0.5`).
fn exec_wasmi(wasm_bytes: &[u8], export_name: &str, args: &[u32]) -> u32 {
    let mut config = wasmi::Config::default();
    config.wasm_mutable_global(false);
    config.wasm_multi_value(false);
    config.wasm_saturating_float_to_int(false);
    config.wasm_sign_extension(false);
    config.wasm_bulk_memory(false);
    config.wasm_reference_types(false);
    config.wasm_tail_call(false);
    config.wasm_extended_const(false);
    config.wasm_multi_memory(false);
    config.wasm_memory64(false);

    let engine = wasmi::Engine::new(&config);
    let module = wasmi::Module::new(&engine, wasm_bytes)
        .expect("wasmi Module::new must decode and validate cleanly");
    let mut store = wasmi::Store::new(&engine, ());
    let linker = wasmi::Linker::<()>::new(&engine);
    let instance = linker
        .instantiate_and_start(&mut store, &module)
        .expect("wasmi instantiation in empty environment must succeed");

    let func = instance
        .get_func(&store, export_name)
        .expect("export must exist in wasmi instance");

    let wi_args: Vec<wasmi::Val> = args.iter().map(|&v| wasmi::Val::I32(v as i32)).collect();
    let mut results = [wasmi::Val::I32(0)];
    func.call(&mut store, &wi_args, &mut results)
        .expect("wasmi invocation must succeed without trapping");

    match results[0] {
        wasmi::Val::I32(i) => i as u32,
        ref other => panic!("expected wasmi Val::I32, got {other:?}"),
    }
}

/// Compile `module` directly to `.wasm` bytes once and verify that:
/// - strict WebAssembly Core 1.0 `wasmparser` validation accepts the bytes,
/// - NASA SpaceWasm v0.7.1, Wasmi 2.0.5, and `magnetite_ir::eval_module` agree
///   bit-for-bit on every input vector.
fn assert_all_engines_agree(module: &IrModule, vectors: &[&[u32]]) {
    let wasm_bytes = compile_module_with_config(module, &CompileConfig::milestone1())
        .expect("supported MiniIR module must compile cleanly");
    assert!(wasm_bytes.len() < 8192, "artifact must satisfy size bound");
    validate_strict_wasm_core_1_0(&wasm_bytes);

    let export_name = std::str::from_utf8(&module.functions[0].name).expect("ASCII export name");
    for &args in vectors {
        let ir_out = eval_module(module, args).expect("MiniIR evaluation must succeed");
        let sw_out = exec_spacewasm(&wasm_bytes, export_name, args);
        let wi_out = exec_wasmi(&wasm_bytes, export_name, args);
        assert_eq!(
            sw_out, ir_out,
            "SpaceWasm disagreed with MiniIR on `{export_name}` args={args:?}: got {sw_out:#x}, expected {ir_out:#x}"
        );
        assert_eq!(
            wi_out, ir_out,
            "Wasmi disagreed with MiniIR on `{export_name}` args={args:?}: got {wi_out:#x}, expected {ir_out:#x}"
        );
    }
}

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

// ============================================================================
// Runtime Integration Test Suite
// ============================================================================

#[test]
fn test_cli_examples_on_spacewasm_and_wasmi() {
    assert_all_engines_agree(&sample_const_answer(), &[&[]]);

    assert_all_engines_agree(
        &sample_add_sub(),
        &[
            &[0, 0],
            &[7, 0],
            &[10, 20],
            &[u32::MAX, 1],
            &[u32::MAX, u32::MAX],
            &[0x8000_0000, 0x8000_0000],
            &[0x7FFF_FFFF, 1],
        ],
    );

    assert_all_engines_agree(
        &sample_bitwise_mix(),
        &[
            &[0, 0, 0],
            &[0xAAAA_5555, 0x5555_AAAA, 5],
            &[0xFFFF_FFFF, 0x1234_5678, 31],
            &[0x8000_0001, 0x7FFF_FFFE, 63],
            &[0xDEAD_BEEF, 0xCAFE_BABE, 0xFFFF_FFFF],
        ],
    );

    assert_all_engines_agree(
        &sample_clamp_u32(),
        &[
            &[50, 10, 100, 3],
            &[5, 10, 100, 3],
            &[150, 10, 100, 3],
            &[10, 10, 100, 0],
            &[100, 10, 100, u32::MAX],
            &[50, 100, 10, 7], // lo > hi sentinel branch
            &[0x8000_0000, 0x7FFF_FFFF, 0xFFFF_FFFF, 1],
            &[0xFFFF_FFFF, 0x8000_0000, 0xFFFF_FFFF, 42],
        ],
    );

    assert_all_engines_agree(
        &sample_tmr_voter(),
        &[
            &[11, 11, 99, 0],
            &[99, 22, 22, 0],
            &[33, 99, 33, 0],
            &[1, 2, 3, 0xABCD_EF01],
            &[u32::MAX, u32::MAX, 0, 7],
            &[0x8000_0000, 0x7FFF_FFFF, 0x8000_0000, 0],
        ],
    );
}

#[test]
fn test_sleb128_boundary_constants() {
    let constants: &[i32] = &[
        0,
        1,
        -1,
        63,
        64,
        -64,
        -65,
        8191,
        8192,
        -8192,
        -8193,
        1_048_575,
        1_048_576,
        -1_048_576,
        -1_048_577,
        134_217_727,
        134_217_728,
        -134_217_728,
        -134_217_729,
        i32::MAX,
        i32::MIN,
    ];

    for &c in constants {
        let m = IrModule {
            version: MINI_IR_VERSION,
            feature_flags: 0,
            functions: vec![Function {
                name: b"k".to_vec(),
                param_count: 0,
                local_count: 0,
                result_count: 1,
                body: Expr::Const(c as u32),
            }],
        };
        assert_all_engines_agree(&m, &[&[]]);
    }
}

#[test]
fn test_all_13_supported_binops_and_shift_masking() {
    let ops = [
        BinOp::Add,
        BinOp::Sub,
        BinOp::And,
        BinOp::Or,
        BinOp::Xor,
        BinOp::Shl,
        BinOp::ShrU,
        BinOp::Eq,
        BinOp::Ne,
        BinOp::LtU,
        BinOp::LeU,
        BinOp::GtU,
        BinOp::GeU,
    ];

    let vectors: &[&[u32]] = &[
        &[0, 0],
        &[0, 1],
        &[1, 0],
        &[1, 1],
        &[0x7FFF_FFFF, 0x8000_0000],
        &[0x8000_0000, 0x7FFF_FFFF],
        &[0xFFFF_FFFF, 0],
        &[0, 0xFFFF_FFFF],
        &[0xDEAD_BEEF, 31],
        &[0xDEAD_BEEF, 32],
        &[0xDEAD_BEEF, 33],
        &[0xDEAD_BEEF, 63],
        &[0xDEAD_BEEF, 0xFFFF_FFFF],
    ];

    for op in ops {
        let m = IrModule {
            version: MINI_IR_VERSION,
            feature_flags: 0,
            functions: vec![Function {
                name: b"op_fn".to_vec(),
                param_count: 2,
                local_count: 0,
                result_count: 1,
                body: bin(op, Expr::LocalGet(0), Expr::LocalGet(1)),
            }],
        };
        assert_all_engines_agree(&m, vectors);
    }
}

#[test]
fn test_max_locals_deep_if_else_and_multibyte_code_section() {
    // 4 params + 16 extra locals (maximum 20 locals), with a >127-byte code section
    // exercising multi-byte u32 LEB128 section & body size encodings plus nested
    // LocalLet mutations inside if/else conditions and branches.
    let mut expr = Expr::LocalGet(19);
    // Build a chain of 40 operations touching locals 0..19 so code body > 150 bytes
    for i in 0..16u32 {
        let slot = 4 + i;
        let prev = if i == 0 {
            bin(BinOp::Add, Expr::LocalGet(0), Expr::LocalGet(1))
        } else {
            Expr::LocalGet(slot - 1)
        };
        let rhs = Expr::LocalGet(i % 4);
        let computed = if_else(
            bin(BinOp::LtU, prev.clone(), rhs.clone()),
            bin(BinOp::Xor, prev.clone(), Expr::Const(0x1357_9BDF ^ i)),
            bin(BinOp::Sub, prev, rhs),
        );
        expr = let_local(slot, computed, expr);
    }

    let m = IrModule {
        version: MINI_IR_VERSION,
        feature_flags: 0,
        functions: vec![Function {
            name: b"max_locals_and_multibyte_section".to_vec(),
            param_count: MAX_PARAMS,
            local_count: MAX_EXTRA_LOCALS,
            result_count: 1,
            body: expr,
        }],
    };

    let bytes = compile_module_with_config(&m, &CompileConfig::milestone1())
        .expect("max-locals multi-byte module must compile cleanly");
    assert!(
        bytes.len() > 200,
        "expected multi-byte code section length > 127, got {} bytes",
        bytes.len()
    );

    assert_all_engines_agree(
        &m,
        &[
            &[0, 0, 0, 0],
            &[1, 2, 3, 4],
            &[u32::MAX, 0x8000_0000, 0x7FFF_FFFF, 1],
            &[0x1234_5678, 0x9ABC_DEF0, 0x0FED_CBA9, 0x8765_4321],
        ],
    );
}

#[test]
fn test_explicit_rejection_of_all_unsupported_inputs() {
    let base = sample_add_sub();

    // 1. Bad config
    let mut bad_cfg = CompileConfig::milestone1();
    bad_cfg.max_params = 5;
    assert_eq!(
        compile_module_with_config(&base, &bad_cfg),
        Err(CompileError::UnsupportedConfig)
    );

    // 2. Bad IR version
    let mut bad_ver = base.clone();
    bad_ver.version = 2;
    assert_eq!(
        compile_module_with_config(&bad_ver, &CompileConfig::milestone1()),
        Err(CompileError::UnsupportedIrVersion)
    );

    // 3. Every forbidden feature flag
    for flag in [
        FEATURE_IMPORTS,
        FEATURE_WASI,
        FEATURE_MEMORY,
        FEATURE_TABLES,
        FEATURE_GLOBALS,
        FEATURE_START,
        FEATURE_CALLS,
        FEATURE_LOOPS,
        FEATURE_FLOATS,
        FEATURE_SIMD,
        FEATURE_THREADS,
        FEATURE_EXCEPTIONS,
        FEATURE_GC,
    ] {
        let mut m = base.clone();
        m.feature_flags = flag;
        assert_eq!(
            compile_module_with_config(&m, &CompileConfig::milestone1()),
            Err(CompileError::UnsupportedModuleFeatures)
        );
    }

    // 4. Function count != 1
    let mut no_fns = base.clone();
    no_fns.functions.clear();
    assert_eq!(
        compile_module_with_config(&no_fns, &CompileConfig::milestone1()),
        Err(CompileError::InvalidFunctionCount)
    );
    let mut two_fns = base.clone();
    two_fns.functions.push(base.functions[0].clone());
    assert_eq!(
        compile_module_with_config(&two_fns, &CompileConfig::milestone1()),
        Err(CompileError::InvalidFunctionCount)
    );

    // 5. Invalid export names
    for bad_name in [
        vec![],
        b"bad name".to_vec(),
        vec![0x7F],
        vec![b'a'; (MAX_EXPORT_NAME_LEN + 1) as usize],
    ] {
        let mut m = base.clone();
        m.functions[0].name = bad_name;
        assert_eq!(
            compile_module_with_config(&m, &CompileConfig::milestone1()),
            Err(CompileError::InvalidExportName)
        );
    }

    // 6. Too many params / extra locals / wrong result count
    let mut m_par = base.clone();
    m_par.functions[0].param_count = MAX_PARAMS + 1;
    assert_eq!(
        compile_module_with_config(&m_par, &CompileConfig::milestone1()),
        Err(CompileError::TooManyParams)
    );

    let mut m_loc = base.clone();
    m_loc.functions[0].local_count = MAX_EXTRA_LOCALS + 1;
    assert_eq!(
        compile_module_with_config(&m_loc, &CompileConfig::milestone1()),
        Err(CompileError::TooManyLocals)
    );

    for rc in [0, 2] {
        let mut m_res = base.clone();
        m_res.functions[0].result_count = rc;
        assert_eq!(
            compile_module_with_config(&m_res, &CompileConfig::milestone1()),
            Err(CompileError::UnsupportedResultCount)
        );
    }

    // 7. Out-of-bounds local
    let mut m_oob = base.clone();
    m_oob.functions[0].body = Expr::LocalGet(2); // param_count=2, local_count=0
    assert_eq!(
        compile_module_with_config(&m_oob, &CompileConfig::milestone1()),
        Err(CompileError::LocalIndexOutOfBounds)
    );

    // 8. Unsupported BinOp (DivS) & Unsupported Expr
    let mut m_div = base.clone();
    m_div.functions[0].body = bin(BinOp::DivS, Expr::LocalGet(0), Expr::LocalGet(1));
    assert_eq!(
        compile_module_with_config(&m_div, &CompileConfig::milestone1()),
        Err(CompileError::UnsupportedBinOp)
    );

    let mut m_unsupp = base.clone();
    m_unsupp.functions[0].body = Expr::Unsupported(42);
    assert_eq!(
        compile_module_with_config(&m_unsupp, &CompileConfig::milestone1()),
        Err(CompileError::UnsupportedExpr)
    );

    // 9. Expr node limit exceeded (> 1024)
    let mut big_nodes = Expr::Const(0);
    for _ in 0..(MAX_EXPR_NODES / 2 + 2) {
        big_nodes = bin(BinOp::Add, big_nodes, Expr::Const(1));
    }
    let mut m_nodes = base.clone();
    m_nodes.functions[0].body = big_nodes;
    assert_eq!(
        compile_module_with_config(&m_nodes, &CompileConfig::milestone1()),
        Err(CompileError::ExprNodeLimitExceeded)
    );

    // 10. Stack depth limit exceeded (> 64, right-nested binary adds have stackDepth = k + 1)
    let mut deep_stack = Expr::Const(1);
    for _ in 0..MAX_STACK_DEPTH {
        deep_stack = bin(BinOp::Add, Expr::Const(1), deep_stack);
    }
    let mut m_stack = base.clone();
    m_stack.functions[0].body = deep_stack;
    assert_eq!(
        compile_module_with_config(&m_stack, &CompileConfig::milestone1()),
        Err(CompileError::StackDepthLimitExceeded)
    );

    // 11. Control nesting limit exceeded (> 32 nested if/else)
    let mut deep_ctrl = Expr::Const(1);
    for _ in 0..(MAX_CONTROL_DEPTH + 1) {
        deep_ctrl = if_else(Expr::Const(1), deep_ctrl, Expr::Const(0));
    }
    let mut m_ctrl = base.clone();
    m_ctrl.functions[0].body = deep_ctrl;
    assert_eq!(
        compile_module_with_config(&m_ctrl, &CompileConfig::milestone1()),
        Err(CompileError::ControlDepthLimitExceeded)
    );
}

#[test]
fn test_manifest_and_certificate_generation_deterministic() {
    let m = sample_clamp_u32();
    let cfg = CompileConfig::milestone1();
    let bytes = compile_module_with_config(&m, &cfg).expect("compile clamp_u32");
    let man1 = render_manifest_json("clamp_u32", &m, cfg, &bytes);
    let man2 = render_manifest_json("clamp_u32", &m, cfg, &bytes);
    assert_eq!(man1, man2, "manifest generation must be deterministic");
    assert!(man1.contains("\"post_processing\": \"none"));

    let cert = render_lean_certificate("Magnetite.Certificates.SampleCert", &m, cfg, &bytes);
    assert!(cert.contains("rust_backend_concrete_artifact_correct"));
    assert!(cert.contains("cert_artifact_verified"));
}
