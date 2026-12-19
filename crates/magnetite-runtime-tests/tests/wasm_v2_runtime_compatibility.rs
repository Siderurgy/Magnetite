//! Cross-engine compatibility and execution tests for MiniIR v2 -> WebAssembly Core 1.0 MVP
//! (two-gate translation-validated pipeline).
//!
//! Runs the **exact same emitted `.wasm` bytes** produced by `compile_v2_wasm_verified`
//! (zero post-processing) through:
//! 1. `magnetite_ir_v2::eval_v2_module` (backend-independent MiniIR v2 reference semantics),
//! 2. `wasmparser` (`=0.264.0`) with strict WebAssembly Core 1.0 MVP features only (`WASM1`),
//! 3. NASA `spacewasm` (`v0.7.1`, rev `3351f27b35c1082e99ce34cf1ddec6c0d460b62a`,
//!    with `strict-assertions` and zero-allocation execution-phase checking),
//! 4. `wasmi` (`=2.0.5`), with all post-1.0 proposals explicitly disabled.
//!
//! Also exercises **4-engine cross-backend equivalence** by compiling real `#![no_std]` Rust
//! fixture `.mni2` outputs from `rustc_codegen_magnetite` through BOTH:
//! - RV32I Gate 1+2 (`compile_v2_verified`) on official Sail RISC-V v0.17 + `rrs-lib`, AND
//! - Wasm v2 Gate 1+2 (`compile_v2_wasm_verified`) on SpaceWasm + `wasmi`,
//! confirming identical return values, linear memory bytes, and traps across all 4 engines.

use std::alloc::Layout;
use std::cell::RefCell;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::ptr::NonNull;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

use magnetite_cli::examples_v2::{fib_rec, gcd_plus_one, u64_mem_mix};
use magnetite_ir_v2::{
    decode_module_v2, encode_module_v2, eval_v2_module, mask_val, BinOpV2, BlockV2, CastOp,
    EvalErrorV2, FunctionV2, InstrV2, IntTy, MemWidth, ModuleV2, TermV2,
    MINI_IR_V2_FEATURE_TRAP, MINI_IR_V2_VERSION,
};
use magnetite_v2_opt::{compile_v2_verified, compile_v2_wasm_verified};
use magnetite_v2_validator::{wasm_mem_pages, OptBlockRule};
use rrs_lib::instruction_executor::InstructionExecutor;
use rrs_lib::{HartState, MemAccessSize, Memory as RrsMemory};
use spacewasm::{
    global_allocator, AllocError, Allocator, CodeBuilder, CompilerOptions, Engine as SpaceEngine,
    ExportDesc, InnerVec, Interpreter, InterpreterResult, InterpreterRunner, Module as SpaceModule,
    Ref as SpaceRef, TrapReason, ValType as SpaceValType, Value as SpaceValue,
    WasmMemoryAllocator, WasmRef, WasmStream,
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
                panic!("SpaceWasm unexpectedly allocated heap memory during execution");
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
                panic!("SpaceWasm unexpectedly deallocated heap memory during execution");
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
// Wasm Core 1.0 MVP Validation & Dual-Engine Runners
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum WasmExecOutcome {
    Ok { value: u64, mem: Vec<u8> },
    TrappedUnreachable { mem: Vec<u8> },
}

fn validate_strict_wasm_core_1_0(wasm_bytes: &[u8]) {
    let mut validator = wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::WASM1);
    validator
        .validate_all(wasm_bytes)
        .expect("wasmparser strict WebAssembly Core 1.0 MVP validation must succeed");
}

fn validate_strict_wasm_core_1_0_labeled(label: &str, wasm_bytes: &[u8]) {
    let mut validator = wasmparser::Validator::new_with_features(wasmparser::WasmFeatures::WASM1);
    if let Err(e) = validator.validate_all(wasm_bytes) {
        let off = e.offset() as usize;
        let lo = off.saturating_sub(16);
        let hi = (off + 16).min(wasm_bytes.len());
        panic!(
            "wasmparser rejected {label} (len={}) at offset {off}: {e}\ncontext bytes [{lo}..{hi}]: {:02x?}",
            wasm_bytes.len(),
            &wasm_bytes[lo..hi]
        );
    }
}

fn exec_spacewasm_v2(
    wasm_bytes: &[u8],
    param_types: &[IntTy],
    ret_ty: IntTy,
    mem_size: u32,
    args: &[u64],
    init_mem: &[u8],
) -> WasmExecOutcome {
    const MAX_CTRL: usize = 128;
    const MAX_STACK: usize = 256;

    assert_eq!(param_types.len(), args.len());
    assert_eq!(init_mem.len(), mem_size as usize);

    let mut engine = SpaceEngine::new(1024, 256, spacewasm::vec![]).expect("SpaceWasm Engine::new");
    let mut code_builder = CodeBuilder::new(CompilerOptions {
        allow_memory_grow: false,
        max_backpatch_iterations: None,
        max_code_pages: 64,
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

    assert!(module.imports.is_empty(), "must have zero imports");
    assert!(module.table.is_none(), "must have zero tables");
    assert!(module.globals.is_empty(), "must have zero globals");
    assert!(module.start.is_none(), "must have no start function");
    if mem_size > 0 {
        let mem_ty = match module.memory.as_ref().expect("must have memory 0") {
            spacewasm::MemoryKind::Owned(m) => m.mem_type(),
            other => panic!("expected owned memory 0, got {other:?}"),
        };
        let expected_pages = wasm_mem_pages(mem_size);
        assert_eq!(mem_ty.initial_pages, expected_pages);
        assert_eq!(mem_ty.max_pages, Some(expected_pages));
        assert_eq!(module.exports.len(), 2, "must export main + memory");
        assert!(module.exports.iter().any(|e| e.name == "memory"));
    } else {
        assert!(module.memory.is_none(), "must have zero memories when mem_size == 0");
        assert_eq!(module.exports.len(), 1, "must export only main when mem_size == 0");
    }

    let module_ref = engine
        .push_module(module)
        .expect("SpaceWasm push_module must succeed");

    if mem_size > 0 {
        engine
            .store
            .get_memory(module_ref)
            .store(0, init_mem)
            .expect("initialize SpaceWasm linear memory");
    }

    let func_ref = {
        let loaded = &engine.store.modules()[module_ref.0 as usize];
        let export = loaded
            .exports
            .iter()
            .find(|e| e.name == "main")
            .expect("export \"main\" must exist in SpaceWasm module");
        let func_idx = match export.desc {
            ExportDesc::Func(idx) => idx,
            _ => panic!("export \"main\" must be a function"),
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

    let sw_args: Vec<SpaceValue> = param_types
        .iter()
        .zip(args.iter())
        .map(|(&ty, &v)| {
            let masked = mask_val(ty, v);
            if ty.is_64() {
                SpaceValue::I64(masked as i64)
            } else {
                SpaceValue::I32(masked as u32 as i32)
            }
        })
        .collect();

    // Pure execution: assert zero heap allocation/deallocation inside SpaceWasm!
    let run_res = {
        let _locked = enter_locked_execution();
        engine
            .invoke(func_ref, &sw_args)
            .expect("SpaceWasm invoke must succeed");
        Interpreter.run(code_builder.pages(), &mut engine, 2_000_000)
    };

    let out_mem = if mem_size > 0 {
        engine
            .store
            .get_memory(module_ref)
            .load(0, mem_size as usize)
            .expect("read SpaceWasm linear memory")
            .to_vec()
    } else {
        Vec::new()
    };

    match run_res {
        InterpreterResult::Finished => {
            let val = engine.result.expect("SpaceWasm must produce a result");
            let value = if ret_ty.is_64() {
                match val.to_value(SpaceValType::I64) {
                    SpaceValue::I64(i) => i as u64,
                    other => panic!("expected SpaceWasm Value::I64, got {other:?}"),
                }
            } else {
                match val.to_value(SpaceValType::I32) {
                    SpaceValue::I32(i) => i as u32 as u64,
                    other => panic!("expected SpaceWasm Value::I32, got {other:?}"),
                }
            };
            WasmExecOutcome::Ok {
                value,
                mem: out_mem,
            }
        }
        InterpreterResult::Trap(TrapReason::Unreachable) => {
            WasmExecOutcome::TrappedUnreachable { mem: out_mem }
        }
        other => panic!("unexpected SpaceWasm outcome: {other:?}"),
    }
}

fn exec_wasmi_v2(
    wasm_bytes: &[u8],
    param_types: &[IntTy],
    ret_ty: IntTy,
    mem_size: u32,
    args: &[u64],
    init_mem: &[u8],
) -> WasmExecOutcome {
    assert_eq!(param_types.len(), args.len());
    assert_eq!(init_mem.len(), mem_size as usize);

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

    let memory = if mem_size > 0 {
        let m = instance
            .get_memory(&store, "memory")
            .expect("export \"memory\" must exist when mem_size > 0");
        m.write(&mut store, 0, init_mem)
            .expect("initialize wasmi linear memory");
        Some(m)
    } else {
        assert!(
            instance.get_memory(&store, "memory").is_none(),
            "must not export memory when mem_size == 0"
        );
        None
    };

    let func = instance
        .get_func(&store, "main")
        .expect("export \"main\" must exist in wasmi instance");

    let wi_args: Vec<wasmi::Val> = param_types
        .iter()
        .zip(args.iter())
        .map(|(&ty, &v)| {
            let masked = mask_val(ty, v);
            if ty.is_64() {
                wasmi::Val::I64(masked as i64)
            } else {
                wasmi::Val::I32(masked as u32 as i32)
            }
        })
        .collect();

    let mut results = [if ret_ty.is_64() {
        wasmi::Val::I64(0)
    } else {
        wasmi::Val::I32(0)
    }];

    let call_res = func.call(&mut store, &wi_args, &mut results);
    let out_mem = if let Some(m) = memory {
        let mut buf = vec![0u8; mem_size as usize];
        m.read(&store, 0, &mut buf)
            .expect("read wasmi linear memory");
        buf
    } else {
        Vec::new()
    };

    match call_res {
        Ok(()) => {
            let value = if ret_ty.is_64() {
                match results[0] {
                    wasmi::Val::I64(i) => i as u64,
                    ref other => panic!("expected wasmi Val::I64, got {other:?}"),
                }
            } else {
                match results[0] {
                    wasmi::Val::I32(i) => i as u32 as u64,
                    ref other => panic!("expected wasmi Val::I32, got {other:?}"),
                }
            };
            WasmExecOutcome::Ok {
                value,
                mem: out_mem,
            }
        }
        Err(err) => {
            assert_eq!(
                err.as_trap_code(),
                Some(wasmi::TrapCode::UnreachableCodeReached),
                "expected unreachable trap on wasmi, got {err:?}"
            );
            WasmExecOutcome::TrappedUnreachable { mem: out_mem }
        }
    }
}

fn entry_sig(module: &ModuleV2) -> (Vec<IntTy>, IntTy) {
    let f = &module.functions[module.entry_func as usize];
    let ptypes = f.value_types[..f.param_count as usize].to_vec();
    (ptypes, f.ret_ty)
}

fn assert_wasm_engines_agree(
    module: &ModuleV2,
    wasm_bytes: &[u8],
    cases: &[(&[u64], &[u8])],
    fuel: u32,
) {
    validate_strict_wasm_core_1_0(wasm_bytes);
    let (param_types, ret_ty) = entry_sig(module);
    for &(args, init_mem) in cases {
        let masked_args: Vec<u64> = param_types
            .iter()
            .zip(args.iter())
            .map(|(&ty, &v)| mask_val(ty, v))
            .collect();
        let ref_res = eval_v2_module(module, module.entry_func, &masked_args, init_mem, fuel);
        let sw = exec_spacewasm_v2(wasm_bytes, &param_types, ret_ty, module.mem_size, args, init_mem);
        let wi = exec_wasmi_v2(wasm_bytes, &param_types, ret_ty, module.mem_size, args, init_mem);

        match ref_res {
            Ok(out) => {
                let expected = WasmExecOutcome::Ok {
                    value: out.value,
                    mem: out.mem,
                };
                assert_eq!(sw, expected, "SpaceWasm mismatch on args={args:?}");
                assert_eq!(wi, expected, "wasmi mismatch on args={args:?}");
            }
            Err(EvalErrorV2::Trapped) => {
                assert!(
                    matches!(sw, WasmExecOutcome::TrappedUnreachable { .. }),
                    "SpaceWasm expected trap on args={args:?}, got {sw:?}"
                );
                assert!(
                    matches!(wi, WasmExecOutcome::TrappedUnreachable { .. }),
                    "wasmi expected trap on args={args:?}, got {wi:?}"
                );
                assert_eq!(sw, wi, "pre-trap memory mismatch between SpaceWasm and wasmi");
            }
            Err(other) => panic!("unexpected reference eval error on args={args:?}: {other:?}"),
        }
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

static CLI_RUN_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn run_magnetite_cli(args: &[&str]) -> std::process::ExitStatus {
    let _guard = CLI_RUN_LOCK.lock().unwrap();
    Command::new("cargo")
        .current_dir(repo_root())
        .args(["run", "--quiet", "-p", "magnetite-cli", "--"])
        .args(args)
        .status()
        .expect("run magnetite-cli")
}

// ============================================================================
// 1. Committed / Built-in Artifacts & Dual-Engine Verification
// ============================================================================

#[test]
fn builtin_gcd_plus_one_and_u64_mem_mix_match_all_wasm_engines() {
    let gcd_mod = gcd_plus_one();
    let gcd_art = compile_v2_wasm_verified(&gcd_mod).expect("gcd_plus_one must verify");
    let gcd_cases: &[(&[u64], &[u8])] = &[
        (&[1071, 462], &[]),
        (&[48, 18], &[]),
        (&[42, 0], &[]),
        (&[17, 13], &[]),
        (&[1000, 1000], &[]),
    ];
    assert_wasm_engines_agree(&gcd_mod, &gcd_art.wasm_bytes, gcd_cases, 200);

    // If committed artifacts exist on disk, verify byte-for-byte match right here too.
    let gcd_committed = repo_root().join("artifacts/gcd_plus_one.v2.wasm");
    if gcd_committed.is_file() {
        assert_eq!(
            std::fs::read(&gcd_committed).unwrap(),
            gcd_art.wasm_bytes,
            "committed artifacts/gcd_plus_one.v2.wasm drifted"
        );
    }

    let mem_mod = u64_mem_mix();
    let mem_art = compile_v2_wasm_verified(&mem_mod).expect("u64_mem_mix must verify");
    let mut mem_a = vec![0u8; 16];
    mem_a[0..8].copy_from_slice(&0x0123_4567_89AB_CDEFu64.to_le_bytes());
    mem_a[8] = 0xFE; // -2 as i8
    let mut mem_b = vec![0u8; 16];
    mem_b[0..8].copy_from_slice(&0xFFFF_FFFF_FFFF_FFF0u64.to_le_bytes());
    mem_b[8] = 0x7F; // +127 as i8
    let mem_cases: &[(&[u64], &[u8])] = &[
        (&[0x1111_2222_3333_4444, 5], &mem_a),
        (&[0x0000_0000_0000_0020, 67], &mem_b),
    ];
    assert_wasm_engines_agree(&mem_mod, &mem_art.wasm_bytes, mem_cases, 500);

    let mem_committed = repo_root().join("artifacts/u64_mem_mix.v2.wasm");
    if mem_committed.is_file() {
        assert_eq!(
            std::fs::read(&mem_committed).unwrap(),
            mem_art.wasm_bytes,
            "committed artifacts/u64_mem_mix.v2.wasm drifted"
        );
    }
}

// ============================================================================
// 2. Recursive Calls (`fib_rec`) & Complex CFG Optimization Showcase
// ============================================================================

#[test]
fn fib_rec_and_cfg_showcase_match_all_wasm_engines() {
    let fib_mod = fib_rec();
    let fib_art = compile_v2_wasm_verified(&fib_mod).expect("fib_rec must verify");
    let fib_cases: &[(&[u64], &[u8])] = &[
        (&[0], &[]),
        (&[1], &[]),
        (&[2], &[]),
        (&[7], &[]),
        (&[10], &[]),
    ];
    assert_wasm_engines_agree(&fib_mod, &fib_art.wasm_bytes, fib_cases, 5_000);

    // CFG showcase with dead block, empty trampoline, value-specialized trampoline, and CSE
    let f = FunctionV2 {
        name: b"cfg_showcase".to_vec(),
        value_types: vec![
            IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32,
            IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32,
            IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32,
            IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32,
            IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32, IntTy::U32,
        ],
        param_count: 2,
        ret_ty: IntTy::U32,
        blocks: vec![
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
            BlockV2 {
                params: vec![24],
                instrs: vec![],
                term: TermV2::Jump { target: 5, args: vec![24] },
            },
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
            BlockV2 {
                params: vec![27],
                instrs: vec![
                    InstrV2::Const { dst: 28, ty: IntTy::U32, val: 10 },
                    InstrV2::Binary { dst: 29, op: BinOpV2::Add, op_ty: IntTy::U32, lhs: 27, rhs: 28 },
                ],
                term: TermV2::Return { val: 29 },
            },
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
    let cfg_mod = ModuleV2 {
        version: MINI_IR_V2_VERSION,
        feature_flags: 0,
        mem_size: 0,
        entry_func: 0,
        functions: vec![f],
    };
    let cfg_art = compile_v2_wasm_verified(&cfg_mod).expect("cfg_showcase must verify");
    assert_eq!(cfg_art.opt_cert.funcs[0].blocks[1], OptBlockRule::Dead);
    assert_eq!(cfg_art.opt_cert.funcs[0].blocks[3], OptBlockRule::FoldedTrampoline);
    assert_eq!(cfg_art.opt_cert.funcs[0].blocks[4], OptBlockRule::FoldedTrampoline);
    let cfg_cases: &[(&[u64], &[u8])] = &[
        (&[20, 5], &[]),
        (&[5, 20], &[]),
        (&[7, 7], &[]),
        (&[0xFFFF_FFF0, 0x20], &[]),
    ];
    assert_wasm_engines_agree(&cfg_mod, &cfg_art.wasm_bytes, cfg_cases, 200);
}

// ============================================================================
// 3. Exhaustive ISA Matrix: 18 BinOpV2 × 8 IntTy, 4 CastOp, Shifts, MemWidths
// ============================================================================

#[test]
fn all_18_binops_times_8_int_types_match_all_wasm_engines() {
    let all_tys = [
        IntTy::U8,
        IntTy::I8,
        IntTy::U16,
        IntTy::I16,
        IntTy::U32,
        IntTy::I32,
        IntTy::U64,
        IntTy::I64,
    ];
    let all_ops = [
        BinOpV2::Add,
        BinOpV2::Sub,
        BinOpV2::And,
        BinOpV2::Or,
        BinOpV2::Xor,
        BinOpV2::Shl,
        BinOpV2::ShrU,
        BinOpV2::ShrS,
        BinOpV2::Eq,
        BinOpV2::Ne,
        BinOpV2::LtU,
        BinOpV2::LeU,
        BinOpV2::GtU,
        BinOpV2::GeU,
        BinOpV2::LtS,
        BinOpV2::LeS,
        BinOpV2::GtS,
        BinOpV2::GeS,
    ];

    for &ty in &all_tys {
        let edge_pairs: &[(u64, u64)] = match ty {
            IntTy::U8 | IntTy::I8 => &[
                (0, 0),
                (1, 2),
                (0x7F, 0x80),
                (0xFF, 0x01),
                (0x80, 0x07),
                (0xFE, 0x09), // tests narrow shift masking (& 7)
                (0x81, 0xFF),
                (0x55, 0xAA),
            ],
            IntTy::U16 | IntTy::I16 => &[
                (0, 0),
                (1, 2),
                (0x7FFF, 0x8000),
                (0xFFFF, 0x0001),
                (0x8001, 0x0013), // tests narrow shift masking (& 15)
                (0xBEEF, 0x000F),
            ],
            IntTy::U32 | IntTy::I32 => &[
                (0, 0),
                (1, 2),
                (0x7FFF_FFFF, 0x8000_0000),
                (0xFFFF_FFFF, 1),
                (0x8000_0001, 35),
                (0xDEAD_BEEF, 31),
            ],
            IntTy::U64 | IntTy::I64 => &[
                (0, 0),
                (1, 2),
                (0x7FFF_FFFF_FFFF_FFFF, 0x8000_0000_0000_0000),
                (0xFFFF_FFFF_FFFF_FFFF, 1),
                (0x8000_0000_0000_0001, 67),
                (0x0123_4567_89AB_CDEF, 63),
            ],
        };

        for &op in &all_ops {
            let is_cmp = matches!(
                op,
                BinOpV2::Eq
                    | BinOpV2::Ne
                    | BinOpV2::LtU
                    | BinOpV2::LeU
                    | BinOpV2::GtU
                    | BinOpV2::GeU
                    | BinOpV2::LtS
                    | BinOpV2::LeS
                    | BinOpV2::GtS
                    | BinOpV2::GeS
            );
            let ret_ty = if is_cmp { IntTy::U32 } else { ty };
            let m = ModuleV2 {
                version: MINI_IR_V2_VERSION,
                feature_flags: 0,
                mem_size: 0,
                entry_func: 0,
                functions: vec![FunctionV2 {
                    name: b"binop_fn".to_vec(),
                    value_types: vec![ty, ty, ret_ty],
                    param_count: 2,
                    ret_ty,
                    blocks: vec![BlockV2 {
                        params: vec![0, 1],
                        instrs: vec![InstrV2::Binary {
                            dst: 2,
                            op,
                            op_ty: ty,
                            lhs: 0,
                            rhs: 1,
                        }],
                        term: TermV2::Return { val: 2 },
                    }],
                }],
            };
            let art = compile_v2_wasm_verified(&m)
                .unwrap_or_else(|e| panic!("binop {op:?} on {ty:?} failed: {e:?}"));
            let cases: Vec<(&[u64], &[u8])> = edge_pairs
                .iter()
                .map(|&(a, b)| (Box::leak(Box::new([a, b])) as &[u64], &[] as &[u8]))
                .collect();
            // Avoid leaking by running a small slice directly:
            let mut single = [0u64, 0u64];
            drop(cases);
            for &(a, b) in edge_pairs {
                single[0] = a;
                single[1] = b;
                assert_wasm_engines_agree(&m, &art.wasm_bytes, &[(&single, &[])], 50);
            }
        }
    }
}

#[test]
fn all_casts_and_mem_widths_signed_unsigned_match_all_wasm_engines() {
    let cast_cases: &[(CastOp, IntTy, IntTy, &[u64])] = &[
        (CastOp::ZExt, IntTy::U8, IntTy::U32, &[0, 0x7F, 0x80, 0xFF]),
        (CastOp::ZExt, IntTy::U8, IntTy::U64, &[0, 0x80, 0xFF]),
        (CastOp::ZExt, IntTy::U16, IntTy::U64, &[0, 0x8000, 0xFFFF]),
        (CastOp::ZExt, IntTy::U32, IntTy::U64, &[0, 0x8000_0000, 0xFFFF_FFFF]),
        (CastOp::SExt, IntTy::I8, IntTy::I16, &[0, 0x7F, 0x80, 0xFF]),
        (CastOp::SExt, IntTy::I8, IntTy::I32, &[0, 0x7F, 0x80, 0xFF]),
        (CastOp::SExt, IntTy::I8, IntTy::I64, &[0, 0x7F, 0x80, 0xFF]),
        (CastOp::SExt, IntTy::I16, IntTy::I32, &[0, 0x7FFF, 0x8000, 0xFFFF]),
        (CastOp::SExt, IntTy::I16, IntTy::I64, &[0, 0x7FFF, 0x8000, 0xFFFF]),
        (CastOp::SExt, IntTy::I32, IntTy::I64, &[0, 0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFF]),
        (CastOp::Trunc, IntTy::U64, IntTy::U32, &[0, 0x1_DEAD_BEEF, 0xFFFF_FFFF_8000_0001]),
        (CastOp::Trunc, IntTy::U64, IntTy::U16, &[0x1234_5678_9ABC_DEF0, 0xFFFF_FFFF_FFFF_8001]),
        (CastOp::Trunc, IntTy::U64, IntTy::U8, &[0x1234_5678_9ABC_DEFE, 0x00FF]),
        (CastOp::Trunc, IntTy::U32, IntTy::U8, &[0xABCD_EF81, 0x0100]),
        (CastOp::Trunc, IntTy::U32, IntTy::U16, &[0xABCD_8001, 0xFFFF_0000]),
        (CastOp::Bitcast, IntTy::I8, IntTy::U8, &[0x80, 0xFF, 0x7F]),
        (CastOp::Bitcast, IntTy::I16, IntTy::U16, &[0x8001, 0xFFFF]),
        (CastOp::Bitcast, IntTy::I32, IntTy::U32, &[0x8000_0001, 0xFFFF_FFFF]),
        (CastOp::Bitcast, IntTy::I64, IntTy::U64, &[0x8000_0000_0000_0001, 0xFFFF_FFFF_FFFF_FFFF]),
    ];

    for &(op, src_ty, dst_ty, vals) in cast_cases {
        let m = ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: 0,
            mem_size: 0,
            entry_func: 0,
            functions: vec![FunctionV2 {
                name: b"cast_fn".to_vec(),
                value_types: vec![src_ty, dst_ty],
                param_count: 1,
                ret_ty: dst_ty,
                blocks: vec![BlockV2 {
                    params: vec![0],
                    instrs: vec![InstrV2::Cast {
                        dst: 1,
                        op,
                        src_ty,
                        dst_ty,
                        src: 0,
                    }],
                    term: TermV2::Return { val: 1 },
                }],
            }],
        };
        let art = compile_v2_wasm_verified(&m)
            .unwrap_or_else(|e| panic!("cast {op:?} {src_ty:?}->{dst_ty:?} failed: {e:?}"));
        for &v in vals {
            assert_wasm_engines_agree(&m, &art.wasm_bytes, &[(&[v], &[])], 50);
        }
    }

    // All 4 MemWidth × signed/unsigned loads + stores (plus signed load into narrow dst_ty)
    let mem_specs: &[(MemWidth, bool, IntTy, u32, u64)] = &[
        (MemWidth::Byte, false, IntTy::U8, 0, 0xFE),
        (MemWidth::Byte, true, IntTy::I8, 1, 0x81),
        (MemWidth::Byte, true, IntTy::I16, 2, 0x82),
        (MemWidth::Byte, true, IntTy::I32, 3, 0x83),
        (MemWidth::Byte, true, IntTy::I64, 4, 0x84),
        (MemWidth::Half, false, IntTy::U16, 8, 0x8001),
        (MemWidth::Half, true, IntTy::I16, 10, 0x8002),
        (MemWidth::Half, true, IntTy::I32, 12, 0x8003),
        (MemWidth::Half, true, IntTy::I64, 14, 0x8004),
        (MemWidth::Word, false, IntTy::U32, 16, 0xDEAD_BEEF),
        (MemWidth::Word, true, IntTy::I32, 20, 0x8000_0005),
        (MemWidth::Word, true, IntTy::I64, 24, 0x8000_0006),
        (MemWidth::DWord, false, IntTy::U64, 32, 0x0123_4567_89AB_CDEF),
        (MemWidth::DWord, true, IntTy::I64, 40, 0xFEDC_BA98_7654_3210),
    ];

    for &(width, signed, dst_ty, addr, val) in mem_specs {
        let mut init_mem = vec![0x5Au8; 64];
        let bytes = val.to_le_bytes();
        let w = match width {
            MemWidth::Byte => 1,
            MemWidth::Half => 2,
            MemWidth::Word => 4,
            MemWidth::DWord => 8,
        };
        init_mem[addr as usize..addr as usize + w].copy_from_slice(&bytes[..w]);

        let m = ModuleV2 {
            version: MINI_IR_V2_VERSION,
            feature_flags: 0,
            mem_size: 64,
            entry_func: 0,
            functions: vec![FunctionV2 {
                name: b"mem_fn".to_vec(),
                value_types: vec![IntTy::U32, dst_ty],
                param_count: 1,
                ret_ty: dst_ty,
                blocks: vec![BlockV2 {
                    params: vec![0],
                    instrs: vec![
                        InstrV2::Load {
                            dst: 1,
                            width,
                            signed,
                            dst_ty,
                            addr: 0,
                        },
                        InstrV2::Store {
                            width,
                            addr: 0,
                            val: 1,
                        },
                    ],
                    term: TermV2::Return { val: 1 },
                }],
            }],
        };
        let art = compile_v2_wasm_verified(&m)
            .unwrap_or_else(|e| panic!("mem {width:?} signed={signed} {dst_ty:?} failed: {e:?}"));
        assert_wasm_engines_agree(&m, &art.wasm_bytes, &[(&[addr as u64], &init_mem)], 50);
    }
}

// ============================================================================
// 4. `TermV2::Trap` -> Wasm `unreachable` + Pre-Trap Store + `.mni2` Round-Trip
// ============================================================================

#[test]
fn trap_with_pre_trap_store_and_mni2_cli_round_trip() {
    let m = ModuleV2 {
        version: MINI_IR_V2_VERSION,
        feature_flags: MINI_IR_V2_FEATURE_TRAP,
        mem_size: 16,
        entry_func: 0,
        functions: vec![FunctionV2 {
            name: b"checked_store".to_vec(),
            value_types: vec![
                IntTy::U32, // 0: flag (0 -> return, !=0 -> store marker & trap)
                IntTy::U32, // 1: addr 0
                IntTy::U32, // 2: marker 0xCAFE_BABE
                IntTy::U32, // 3: ok val 7
            ],
            param_count: 1,
            ret_ty: IntTy::U32,
            blocks: vec![
                BlockV2 {
                    params: vec![0],
                    instrs: vec![
                        InstrV2::Const { dst: 1, ty: IntTy::U32, val: 0 },
                        InstrV2::Const { dst: 2, ty: IntTy::U32, val: 0xCAFE_BABE },
                        InstrV2::Store { width: MemWidth::Word, addr: 1, val: 2 },
                    ],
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
                    instrs: vec![],
                    term: TermV2::Trap,
                },
                BlockV2 {
                    params: vec![],
                    instrs: vec![InstrV2::Const { dst: 3, ty: IntTy::U32, val: 7 }],
                    term: TermV2::Return { val: 3 },
                },
            ],
        }],
    };

    let init_mem = vec![0u8; 16];
    let art = compile_v2_wasm_verified(&m).expect("trap module must verify");
    assert_wasm_engines_agree(
        &m,
        &art.wasm_bytes,
        &[(&[0], &init_mem), (&[1], &init_mem)],
        100,
    );

    // Explicitly verify pre-trap linear memory store persisted on BOTH SpaceWasm & wasmi.
    let sw_trap = exec_spacewasm_v2(&art.wasm_bytes, &[IntTy::U32], IntTy::U32, 16, &[1], &init_mem);
    let wi_trap = exec_wasmi_v2(&art.wasm_bytes, &[IntTy::U32], IntTy::U32, 16, &[1], &init_mem);
    assert_eq!(sw_trap, wi_trap);
    match sw_trap {
        WasmExecOutcome::TrappedUnreachable { mem } => {
            assert_eq!(&mem[0..4], &0xCAFE_BABEu32.to_le_bytes());
        }
        other => panic!("expected TrappedUnreachable, got {other:?}"),
    }

    // Round-trip via `.mni2` wire format with MINI_IR_V2_FEATURE_TRAP through CLI `--in-ir`.
    let tmp = std::env::temp_dir().join(format!("magnetite-wasm-v2-trap-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    let ir_path = tmp.join("checked_store.mni2");
    let out_wasm = tmp.join("checked_store.wasm");
    std::fs::write(&ir_path, encode_module_v2(&m)).unwrap();

    let status = run_magnetite_cli(&[
        "compile-wasm-v2",
        "--in-ir",
        ir_path.to_str().unwrap(),
        "--out-wasm",
        out_wasm.to_str().unwrap(),
    ]);
    assert!(status.success(), "CLI compile-wasm-v2 must accept trap .mni2");
    let cli_bytes = std::fs::read(&out_wasm).unwrap();
    assert_eq!(cli_bytes, art.wasm_bytes);
    let _ = std::fs::remove_dir_all(&tmp);
}

// ============================================================================
// 5. CLI `--dump-ir` / `--in-ir` Round-Trip & Fail-Closed Rejection
// ============================================================================

#[test]
fn cli_dump_ir_in_ir_round_trip_and_fail_closed_rejection() {
    let tmp = std::env::temp_dir().join(format!("magnetite-wasm-v2-cli-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    let ir_path = tmp.join("gcd_plus_one.mni2");
    let wasm1 = tmp.join("gcd1.wasm");
    let man1 = tmp.join("gcd1.manifest.json");
    let cert1 = tmp.join("Gcd1Cert.lean");
    let wasm2 = tmp.join("gcd2.wasm");
    let man2 = tmp.join("gcd2.manifest.json");
    let cert2 = tmp.join("Gcd2Cert.lean");

    let s1 = run_magnetite_cli(&[
        "compile-wasm-v2",
        "gcd_plus_one",
        "--dump-ir",
        ir_path.to_str().unwrap(),
        "--out-wasm",
        wasm1.to_str().unwrap(),
        "--out-manifest",
        man1.to_str().unwrap(),
        "--emit-cert",
        cert1.to_str().unwrap(),
        "--cert-ns",
        "Magnetite.Certificates.SampleWasmV2Cert",
    ]);
    assert!(s1.success());

    let s2 = run_magnetite_cli(&[
        "compile-wasm-v2",
        "--in-ir",
        ir_path.to_str().unwrap(),
        "--out-wasm",
        wasm2.to_str().unwrap(),
        "--out-manifest",
        man2.to_str().unwrap(),
        "--emit-cert",
        cert2.to_str().unwrap(),
        "--cert-ns",
        "Magnetite.Certificates.SampleWasmV2Cert",
    ]);
    assert!(s2.success());

    assert_eq!(std::fs::read(&wasm1).unwrap(), std::fs::read(&wasm2).unwrap());
    assert_eq!(std::fs::read(&man1).unwrap(), std::fs::read(&man2).unwrap());
    assert_eq!(std::fs::read(&cert1).unwrap(), std::fs::read(&cert2).unwrap());

    // Fail-closed: structurally invalid `.mni2` (e.g. bad jump target or missing trap flag) must
    // exit non-zero and write NO `--dump-ir`, `--out-wasm`, `--out-manifest`, or `--emit-cert`!
    let bad_mod = ModuleV2 {
        version: MINI_IR_V2_VERSION,
        feature_flags: 0, // intentionally missing MINI_IR_V2_FEATURE_TRAP
        mem_size: 0,
        entry_func: 0,
        functions: vec![FunctionV2 {
            name: b"bad".to_vec(),
            value_types: vec![],
            param_count: 0,
            ret_ty: IntTy::U32,
            blocks: vec![BlockV2 {
                params: vec![],
                instrs: vec![],
                term: TermV2::Trap,
            }],
        }],
    };
    let bad_ir = tmp.join("bad.mni2");
    let bad_dump = tmp.join("bad_dump.mni2");
    let bad_wasm = tmp.join("bad.wasm");
    let bad_man = tmp.join("bad.manifest.json");
    let bad_cert = tmp.join("BadCert.lean");
    std::fs::write(&bad_ir, encode_module_v2(&bad_mod)).unwrap();

    let s_bad = run_magnetite_cli(&[
        "compile-wasm-v2",
        "--in-ir",
        bad_ir.to_str().unwrap(),
        "--dump-ir",
        bad_dump.to_str().unwrap(),
        "--out-wasm",
        bad_wasm.to_str().unwrap(),
        "--out-manifest",
        bad_man.to_str().unwrap(),
        "--emit-cert",
        bad_cert.to_str().unwrap(),
    ]);
    assert!(!s_bad.success(), "CLI must fail-closed on invalid IR");
    assert!(!bad_dump.exists(), "--dump-ir must not be written on failure");
    assert!(!bad_wasm.exists(), "--out-wasm must not be written on failure");
    assert!(!bad_man.exists(), "--out-manifest must not be written on failure");
    assert!(!bad_cert.exists(), "--emit-cert must not be written on failure");

    let _ = std::fs::remove_dir_all(&tmp);
}

// ============================================================================
// 6. 4-Engine Cross-Backend Equivalence (rustc_codegen_magnetite `.mni2` ->
//    Sail RISC-V 0.17 + rrs-lib + NASA SpaceWasm + wasmi 2.0.5)
// ============================================================================

const NIGHTLY_TOOLCHAIN: &str = "nightly-2026-11-25";
const RV32I_TARGET: &str = "riscv32i-unknown-none-elf";
const JAL_ZERO_SELF_WORD: u32 = 0x0000_006F;
static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);
static BUILT_BACKEND: OnceLock<PathBuf> = OnceLock::new();

fn backend_dylib_path() -> &'static Path {
    BUILT_BACKEND
        .get_or_init(|| {
            let crate_dir = repo_root().join("crates/rustc_codegen_magnetite");
            let manifest = crate_dir.join("Cargo.toml");
            let out = Command::new("cargo")
                .args([
                    &format!("+{NIGHTLY_TOOLCHAIN}"),
                    "build",
                    "--release",
                    "--manifest-path",
                    manifest.to_str().unwrap(),
                ])
                .output()
                .expect("failed to build rustc_codegen_magnetite");
            assert!(
                out.status.success(),
                "failed to build rustc_codegen_magnetite:\nstderr={}",
                String::from_utf8_lossy(&out.stderr)
            );
            let ext = if cfg!(target_os = "macos") { "dylib" } else { "so" };
            crate_dir.join(format!("target/release/librustc_codegen_magnetite.{ext}"))
        })
        .as_path()
}

fn sail_sim_path() -> PathBuf {
    let p = repo_root().join(".tools/sail-riscv/bin/sail_riscv_sim");
    assert!(p.is_file(), "Sail simulator missing at {}", p.display());
    p
}

fn compile_fixture_to_mni2(fixture_file: &str, opt_level: &str, overflow_checks: bool) -> ModuleV2 {
    let dylib = backend_dylib_path();
    let src = repo_root()
        .join("crates/rustc_codegen_magnetite/fixtures")
        .join(fixture_file);
    let uid = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp = std::env::temp_dir().join(format!("magnetite-4eng-{}-{uid}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let out_obj = tmp.join("out.o");
    let ir_path = tmp.join("out.mni2");
    let ovf = if overflow_checks { "overflow-checks=on" } else { "overflow-checks=off" };

    let out = Command::new("rustc")
        .env("MAGNETITE_DUMP_IR", ir_path.to_str().unwrap())
        .args([
            &format!("+{NIGHTLY_TOOLCHAIN}"),
            &format!("--target={RV32I_TARGET}"),
            "-Z",
            &format!("codegen-backend={}", dylib.display()),
            "--crate-type=lib",
            "--edition=2021",
            "-C",
            &format!("opt-level={opt_level}"),
            "-C",
            ovf,
            "-C",
            "panic=abort",
            "-o",
            out_obj.to_str().unwrap(),
            src.to_str().unwrap(),
        ])
        .output()
        .expect("invoke rustc");
    assert!(
        out.status.success(),
        "rustc failed on {fixture_file}:\nstderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let bytes = std::fs::read(&ir_path).expect("read dumped .mni2");
    let _ = std::fs::remove_dir_all(&tmp);
    decode_module_v2(&bytes).expect("decode dumped .mni2")
}

struct SimpleRam {
    data: Vec<u8>,
}

impl RrsMemory for SimpleRam {
    fn read_mem(&mut self, addr: u32, size: MemAccessSize) -> Option<u32> {
        let w = match size {
            MemAccessSize::Byte => 1,
            MemAccessSize::HalfWord => 2,
            MemAccessSize::Word => 4,
        };
        let s = addr as usize;
        if s % w != 0 || s + w > self.data.len() {
            return None;
        }
        let mut buf = [0u8; 4];
        buf[..w].copy_from_slice(&self.data[s..s + w]);
        Some(u32::from_le_bytes(buf))
    }

    fn write_mem(&mut self, addr: u32, size: MemAccessSize, val: u32) -> bool {
        let w = match size {
            MemAccessSize::Byte => 1,
            MemAccessSize::HalfWord => 2,
            MemAccessSize::Word => 4,
        };
        let s = addr as usize;
        if s % w != 0 || s + w > self.data.len() {
            return false;
        }
        self.data[s..s + w].copy_from_slice(&val.to_le_bytes()[..w]);
        true
    }
}

fn pack_rv32i_abi_args(mem_size: u32, param_types: &[IntTy], args: &[u64], mem_base: u32) -> Vec<u32> {
    let mut regs = Vec::new();
    if mem_size > 0 {
        regs.push(mem_base);
    }
    for (&ty, &v) in param_types.iter().zip(args.iter()) {
        let masked = mask_val(ty, v);
        regs.push(masked as u32);
        if ty.is_64() {
            regs.push((masked >> 32) as u32);
        }
    }
    regs
}

fn enc_addi(rd: u32, rs1: u32, imm: i32) -> u32 {
    (((imm as u32) & 0xFFF) << 20) | (rs1 << 15) | (rd << 7) | 0x13
}
fn enc_lui(rd: u32, imm_hi: u32) -> u32 {
    (imm_hi & 0xFFFF_F000) | (rd << 7) | 0x37
}
fn enc_sw(rs1: u32, rs2: u32, imm: i32) -> u32 {
    let u = (imm as u32) & 0xFFF;
    ((u >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (2 << 12) | ((u & 0x1F) << 7) | 0x23
}
fn enc_jal(rd: u32, offset: i32) -> u32 {
    let u = offset as u32;
    (((u >> 20) & 1) << 31)
        | (((u >> 1) & 0x3FF) << 21)
        | (((u >> 11) & 1) << 20)
        | (((u >> 12) & 0xFF) << 12)
        | (rd << 7)
        | 0x6F
}
fn emit_li(words: &mut Vec<u32>, rd: u32, val: u32) {
    let hi = val.wrapping_add(0x800) & 0xFFFF_F000;
    let lo = val.wrapping_sub(hi) as i32;
    if hi != 0 {
        words.push(enc_lui(rd, hi));
        if lo != 0 {
            words.push(enc_addi(rd, rd, lo));
        }
    } else {
        words.push(enc_addi(rd, 0, lo));
    }
}

fn build_sail_elf32(base: u32, entry: u32, image: &[u8], sig_start: u32, sig_end: u32) -> Vec<u8> {
    let seg_off = 0x1000u32;
    let shstrtab: &[u8] = b"\0.shstrtab\0.strtab\0.symtab\0.text\0";
    let strtab: &[u8] = b"\0begin_signature\0end_signature\0";
    let mut symtab = vec![0u8; 16];
    for (no, val) in [(1u32, sig_start), (17u32, sig_end)] {
        symtab.extend_from_slice(&no.to_le_bytes());
        symtab.extend_from_slice(&val.to_le_bytes());
        symtab.extend_from_slice(&0u32.to_le_bytes());
        symtab.push(1 << 4);
        symtab.push(0);
        symtab.extend_from_slice(&0xFFF1u16.to_le_bytes());
    }
    let text_end = seg_off + image.len() as u32;
    let shstr_off = (text_end + 3) & !3;
    let str_off = (shstr_off + shstrtab.len() as u32 + 3) & !3;
    let sym_off = (str_off + strtab.len() as u32 + 3) & !3;
    let shoff = (sym_off + symtab.len() as u32 + 3) & !3;
    let mut elf = vec![0u8; shoff as usize + 5 * 40];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 1;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&2u16.to_le_bytes());
    elf[18..20].copy_from_slice(&243u16.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..28].copy_from_slice(&entry.to_le_bytes());
    elf[28..32].copy_from_slice(&52u32.to_le_bytes());
    elf[32..36].copy_from_slice(&shoff.to_le_bytes());
    elf[40..42].copy_from_slice(&52u16.to_le_bytes());
    elf[42..44].copy_from_slice(&32u16.to_le_bytes());
    elf[44..46].copy_from_slice(&1u16.to_le_bytes());
    elf[46..48].copy_from_slice(&40u16.to_le_bytes());
    elf[48..50].copy_from_slice(&5u16.to_le_bytes());
    elf[50..52].copy_from_slice(&1u16.to_le_bytes());
    elf[52..56].copy_from_slice(&1u32.to_le_bytes());
    elf[56..60].copy_from_slice(&seg_off.to_le_bytes());
    elf[60..64].copy_from_slice(&base.to_le_bytes());
    elf[64..68].copy_from_slice(&base.to_le_bytes());
    elf[68..72].copy_from_slice(&(image.len() as u32).to_le_bytes());
    elf[72..76].copy_from_slice(&(image.len() as u32).to_le_bytes());
    elf[76..80].copy_from_slice(&7u32.to_le_bytes());
    elf[80..84].copy_from_slice(&0x1000u32.to_le_bytes());
    elf[seg_off as usize..seg_off as usize + image.len()].copy_from_slice(image);
    elf[shstr_off as usize..shstr_off as usize + shstrtab.len()].copy_from_slice(shstrtab);
    elf[str_off as usize..str_off as usize + strtab.len()].copy_from_slice(strtab);
    elf[sym_off as usize..sym_off as usize + symtab.len()].copy_from_slice(&symtab);
    let wsh = |buf: &mut [u8], idx: usize, name: u32, ty: u32, flags: u32, addr: u32, off: u32, sz: u32, link: u32, info: u32, align: u32, ent: u32| {
        let p = shoff as usize + idx * 40;
        buf[p..p + 4].copy_from_slice(&name.to_le_bytes());
        buf[p + 4..p + 8].copy_from_slice(&ty.to_le_bytes());
        buf[p + 8..p + 12].copy_from_slice(&flags.to_le_bytes());
        buf[p + 12..p + 16].copy_from_slice(&addr.to_le_bytes());
        buf[p + 16..p + 20].copy_from_slice(&off.to_le_bytes());
        buf[p + 20..p + 24].copy_from_slice(&sz.to_le_bytes());
        buf[p + 24..p + 28].copy_from_slice(&link.to_le_bytes());
        buf[p + 28..p + 32].copy_from_slice(&info.to_le_bytes());
        buf[p + 32..p + 36].copy_from_slice(&align.to_le_bytes());
        buf[p + 36..p + 40].copy_from_slice(&ent.to_le_bytes());
    };
    wsh(&mut elf, 1, 1, 3, 0, 0, shstr_off, shstrtab.len() as u32, 0, 0, 1, 0);
    wsh(&mut elf, 2, 11, 3, 0, 0, str_off, strtab.len() as u32, 0, 0, 1, 0);
    wsh(&mut elf, 3, 19, 2, 0, 0, sym_off, symtab.len() as u32, 2, 1, 4, 16);
    wsh(&mut elf, 4, 27, 1, 6, base, seg_off, image.len() as u32, 0, 0, 4, 0);
    elf
}

#[derive(Debug, PartialEq, Eq)]
enum Rv32iOutcome {
    Ok { value: u64, mem: Vec<u8> },
    Trapped,
}

fn run_rv32i_rrs(
    code_bytes: &[u8],
    entry_idx: u32,
    mem_size: u32,
    param_types: &[IntTy],
    ret_ty: IntTy,
    args: &[u64],
    init_mem: &[u8],
) -> Rv32iOutcome {
    const BASE_PC: u32 = 0x1000;
    const RET_PC: u32 = 0x0200;
    let code_span = ((code_bytes.len() as u32 + 0xFFF) & !0xFFF).max(0x4000);
    let init_sp = BASE_PC + code_span + 0x3000;
    let mem_base = init_sp + 0x2000;
    let mem_span = ((mem_size + 0xFFF) & !0xFFF).max(0x2000);
    let mut ram = SimpleRam {
        data: vec![0u8; (mem_base + mem_span) as usize],
    };
    ram.data[BASE_PC as usize..BASE_PC as usize + code_bytes.len()].copy_from_slice(code_bytes);
    if mem_size > 0 {
        ram.data[mem_base as usize..mem_base as usize + mem_size as usize].copy_from_slice(init_mem);
    }

    let mut hart = HartState::new();
    hart.pc = BASE_PC + entry_idx * 4;
    hart.registers[1] = RET_PC;
    hart.registers[2] = init_sp;
    for (i, &w) in pack_rv32i_abi_args(mem_size, param_types, args, mem_base)
        .iter()
        .enumerate()
    {
        hart.registers[10 + i] = w;
    }

    let mut prev_pc = u32::MAX;
    let mut steps = 0usize;
    while hart.pc != RET_PC {
        assert!(steps < 300_000, "rrs-lib step limit exceeded");
        let cur_pc = hart.pc;
        let word = ram.read_mem(cur_pc, MemAccessSize::Word).unwrap();
        if word == JAL_ZERO_SELF_WORD && cur_pc == prev_pc {
            return Rv32iOutcome::Trapped;
        }
        prev_pc = cur_pc;
        let mut exec = InstructionExecutor {
            hart_state: &mut hart,
            mem: &mut ram,
        };
        exec.step().expect("rrs-lib step");
        steps += 1;
    }

    let value = if ret_ty.is_64() {
        (hart.registers[10] as u64) | ((hart.registers[11] as u64) << 32)
    } else {
        mask_val(ret_ty, hart.registers[10] as u64)
    };
    let mem = if mem_size > 0 {
        ram.data[mem_base as usize..(mem_base + mem_size) as usize].to_vec()
    } else {
        Vec::new()
    };
    Rv32iOutcome::Ok { value, mem }
}

fn run_rv32i_sail(
    code_bytes: &[u8],
    entry_idx: u32,
    mem_size: u32,
    param_types: &[IntTy],
    ret_ty: IntTy,
    args: &[u64],
    init_mem: &[u8],
    expect_trap: bool,
) -> Rv32iOutcome {
    const BASE_VADDR: u32 = 0x8000_0000;
    let harness_off = ((code_bytes.len() as u32 + 0xFFF) & !0xFFF).max(0x4000);
    let stack_top_off = harness_off + 0x4000;
    let sig_off = harness_off + 0x5000;
    let lin_mem_off = sig_off + 64;
    let mem_aligned = ((mem_size + 3) / 4) * 4;
    let mut image = vec![0u8; (sig_off + 0x1000 + mem_aligned) as usize];
    image[..code_bytes.len()].copy_from_slice(code_bytes);
    if mem_size > 0 {
        image[lin_mem_off as usize..lin_mem_off as usize + init_mem.len()].copy_from_slice(init_mem);
    }

    let mut words = Vec::new();
    emit_li(&mut words, 2, BASE_VADDR + stack_top_off);
    for (i, &w) in pack_rv32i_abi_args(mem_size, param_types, args, BASE_VADDR + lin_mem_off)
        .iter()
        .enumerate()
    {
        emit_li(&mut words, 10 + i as u32, w);
    }
    let call_pc = BASE_VADDR + harness_off + (words.len() as u32) * 4;
    let target_pc = BASE_VADDR + entry_idx * 4;
    words.push(enc_jal(1, (target_pc as i64 - call_pc as i64) as i32));
    emit_li(&mut words, 5, BASE_VADDR + sig_off);
    words.push(enc_sw(5, 10, 0));
    words.push(enc_sw(5, 11, 4));
    let stop_pc = BASE_VADDR + harness_off + (words.len() as u32) * 4;
    words.push(enc_jal(0, 0));
    for (i, &w) in words.iter().enumerate() {
        let p = harness_off as usize + i * 4;
        image[p..p + 4].copy_from_slice(&w.to_le_bytes());
    }

    let elf = build_sail_elf32(
        BASE_VADDR,
        BASE_VADDR + harness_off,
        &image,
        BASE_VADDR + sig_off,
        BASE_VADDR + lin_mem_off + mem_aligned,
    );
    let uid = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp = std::env::temp_dir().join(format!("magnetite-4eng-sail-{}-{uid}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let elf_path = tmp.join("t.elf");
    let sig_path = tmp.join("sig.txt");
    let trace_path = tmp.join("trace.txt");
    std::fs::write(&elf_path, &elf).unwrap();

    let mut cmd = Command::new(sail_sim_path());
    cmd.args([
        "--rv32",
        "--stop-at-pc",
        &format!("0x{stop_pc:08x}"),
        "--inst-limit",
        if expect_trap { "20000" } else { "500000" },
    ]);
    if expect_trap {
        cmd.arg("--trace-instr");
    } else {
        cmd.args([
            "--test-signature",
            sig_path.to_str().unwrap(),
            "--signature-granularity",
            "4",
        ]);
    }
    cmd.args([
        "--trace-exception",
        "--trace-output",
        trace_path.to_str().unwrap(),
        elf_path.to_str().unwrap(),
    ]);
    let out = cmd.output().expect("invoke sail_riscv_sim");
    let sig = std::fs::read_to_string(&sig_path).unwrap_or_default();
    let trace = std::fs::read_to_string(&trace_path).unwrap_or_default();
    let _ = std::fs::remove_dir_all(&tmp);
    assert!(out.status.success(), "sail failed: {}", String::from_utf8_lossy(&out.stderr));

    if expect_trap {
        let lines: Vec<&str> = trace.lines().map(str::trim).filter(|l| !l.is_empty()).collect();
        let last = lines.last().expect("sail trap trace");
        assert!(
            last.to_ascii_lowercase().contains("0x0000006f"),
            "expected sail to park on jal x0,0, last line: {last}"
        );
        let (_, rest) = last.split_once("]: ").expect("sail trace format");
        let pc_tok = rest.split_whitespace().next().expect("pc token");
        let trap_pc = u32::from_str_radix(pc_tok.trim_start_matches("0x"), 16).unwrap();
        assert_ne!(trap_pc, stop_pc, "sail returned to stop_pc instead of trapping");
        assert!(
            trap_pc >= BASE_VADDR && trap_pc + 4 <= BASE_VADDR + code_bytes.len() as u32,
            "sail trap_pc=0x{trap_pc:08x} outside .text"
        );
        return Rv32iOutcome::Trapped;
    }

    let sig_words: Vec<u32> = sig
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| u32::from_str_radix(l, 16).unwrap())
        .collect();
    let value = if ret_ty.is_64() {
        (sig_words[0] as u64) | ((sig_words[1] as u64) << 32)
    } else {
        mask_val(ret_ty, sig_words[0] as u64)
    };
    let mut mem = Vec::new();
    if mem_size > 0 {
        for &w in &sig_words[16..] {
            mem.extend_from_slice(&w.to_le_bytes());
        }
        mem.truncate(mem_size as usize);
    }
    Rv32iOutcome::Ok { value, mem }
}

fn find_func_idx(m: &ModuleV2, name: &str) -> u32 {
    m.functions
        .iter()
        .position(|f| f.name.as_slice() == name.as_bytes())
        .unwrap_or_else(|| panic!("function '{name}' not found in module")) as u32
}

fn assert_4_engines_agree(
    base_mod: &ModuleV2,
    func_name: &str,
    args: &[u64],
    init_mem: &[u8],
    expect_trap: bool,
) {
    let mut m = base_mod.clone();
    m.entry_func = find_func_idx(&m, func_name);
    let (param_types, ret_ty) = entry_sig(&m);

    let rv_art = compile_v2_verified(&m).expect("RV32I verified pipeline must accept");
    let wa_art = compile_v2_wasm_verified(&m).expect("Wasm v2 verified pipeline must accept");
    validate_strict_wasm_core_1_0_labeled(func_name, &wa_art.wasm_bytes);

    let entry_idx = rv_art.plan.funcs[m.entry_func as usize].entry_idx;
    let rrs = run_rv32i_rrs(&rv_art.code_bytes, entry_idx, m.mem_size, &param_types, ret_ty, args, init_mem);
    let sail = run_rv32i_sail(&rv_art.code_bytes, entry_idx, m.mem_size, &param_types, ret_ty, args, init_mem, expect_trap);
    let sw = exec_spacewasm_v2(&wa_art.wasm_bytes, &param_types, ret_ty, m.mem_size, args, init_mem);
    let wi = exec_wasmi_v2(&wa_art.wasm_bytes, &param_types, ret_ty, m.mem_size, args, init_mem);

    if expect_trap {
        assert_eq!(rrs, Rv32iOutcome::Trapped, "rrs-lib expected trap for {func_name}({args:?})");
        assert_eq!(sail, Rv32iOutcome::Trapped, "Sail expected trap for {func_name}({args:?})");
        assert!(matches!(sw, WasmExecOutcome::TrappedUnreachable { .. }), "SpaceWasm expected trap for {func_name}({args:?})");
        assert!(matches!(wi, WasmExecOutcome::TrappedUnreachable { .. }), "wasmi expected trap for {func_name}({args:?})");
    } else {
        let (rv_val, rv_mem) = match (&rrs, &sail) {
            (Rv32iOutcome::Ok { value: v1, mem: m1 }, Rv32iOutcome::Ok { value: v2, mem: m2 }) => {
                assert_eq!(v1, v2, "rrs vs Sail value mismatch in {func_name}({args:?})");
                assert_eq!(m1, m2, "rrs vs Sail memory mismatch in {func_name}({args:?})");
                (*v1, m1.clone())
            }
            other => panic!("unexpected RV32I outcomes in {func_name}: {other:?}"),
        };
        let expected_wa = WasmExecOutcome::Ok {
            value: rv_val,
            mem: rv_mem,
        };
        assert_eq!(sw, expected_wa, "SpaceWasm vs RV32I mismatch in {func_name}({args:?})");
        assert_eq!(wi, expected_wa, "wasmi vs RV32I mismatch in {func_name}({args:?})");
    }
}

#[test]
fn four_engine_cross_backend_equivalence_from_rustc_mni2() {
    // 1. pure_arith_loops.rs (loops, branches, u64 shifts, recursion, signed narrow casts)
    let arith = compile_fixture_to_mni2("pure_arith_loops.rs", "2", false);
    assert_4_engines_agree(&arith, "gcd_u32", &[1071, 462], &[], false);
    assert_4_engines_agree(&arith, "fib_iter_u32", &[12], &[], false);
    assert_4_engines_agree(&arith, "clamp_i32", &[(-50i32) as u32 as u64, (-10i32) as u32 as u64, 10], &[], false);
    assert_4_engines_agree(&arith, "rotl_mix_u64", &[0x1234_5678_9ABC_DEF0, 0x0F0F_0F0F_F0F0_F0F0, 19], &[], false);
    assert_4_engines_agree(&arith, "sum_to_n_rec", &[10], &[], false);
    assert_4_engines_agree(&arith, "classify_u8", &[200], &[], false);

    // 2. linear_mem_checksum.rs (load-after-store coherence, signed byte loads, u64 swaps)
    let mem_mod = compile_fixture_to_mni2("linear_mem_checksum.rs", "2", false);
    let init_mem = vec![0x33u8; mem_mod.mem_size as usize];
    assert_4_engines_agree(&mem_mod, "write_and_checksum_u32", &[64, 12, 0xCAFE_BABE], &init_mem, false);
    let mut mem_bytes = vec![0u8; mem_mod.mem_size as usize];
    for (i, &b) in [-128i8, -1, 0, 1, 42, -55, 127, -10].iter().enumerate() {
        mem_bytes[128 + i] = b as u8;
    }
    assert_4_engines_agree(&mem_mod, "sum_signed_bytes", &[128, 8], &mem_bytes, false);

    // 3. arith_div_rem_checked.rs with `-C overflow-checks=on` (both Ok and Trap paths!)
    let div_mod = compile_fixture_to_mni2("arith_div_rem_checked.rs", "2", true);
    assert_4_engines_agree(&div_mod, "div_u32_checked", &[100, 7], &[], false);
    assert_4_engines_agree(&div_mod, "div_u32_checked", &[100, 0], &[], true);
    assert_4_engines_agree(&div_mod, "div_i32_checked", &[i32::MIN as u32 as u64, (-1i32) as u32 as u64], &[], true);
    assert_4_engines_agree(&div_mod, "rem_i64_checked", &[i64::MIN as u64, (-1i64) as u64], &[], true);
    assert_4_engines_agree(&div_mod, "div_u64_checked", &[0xFFFF_FFFF_FFFF_FFFF, 13], &[], false);
    assert_4_engines_agree(&div_mod, "div_u64_checked", &[42, 0], &[], true);

    // 4. unsupported_assert.rs (shift overflow assert -> TermV2::Trap under overflow-checks=on)
    let assert_mod = compile_fixture_to_mni2("unsupported_assert.rs", "2", true);
    assert_4_engines_agree(&assert_mod, "shift_with_assert_u32", &[0x1234, 4], &[], false);
    assert_4_engines_agree(&assert_mod, "shift_with_assert_u32", &[0x1234, 32], &[], true);
}
