#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod ir_opt;
pub mod rv32i_image;
pub mod rv32i_isa;
pub mod rv32i_trace;
pub mod rv32i_val;
pub mod wasm_bin;
pub mod wasm_val;

use magnetite_ir_v2::ModuleV2;

pub use ir_opt::{
    extract_ir_branch_provenance, identity_opt_cert, validate_ir_opt, IrBranchOutcome,
    IrBranchProvenance, OptBlockRule, OptCert, OptFuncCert,
};
pub use rv32i_image::{
    build_rv32i_v2_boot_image, emit_boot_stub_bytes, func_entry_arg_words, static_peak_stack_v2,
    BootImage, BootImageConfig,
};
pub use rv32i_isa::{
    decode_code_bytes, decode_instr_word, encode_instr, is_callee_saved_reg, is_caller_saved_reg,
    sext12, sext13, sext21, Rv32iInstr, REG_A0, REG_A1, REG_A2, REG_A3, REG_A4, REG_A5, REG_A6,
    REG_A7, REG_GP, REG_RA, REG_S0, REG_S1, REG_S10, REG_S11, REG_S2, REG_S3, REG_S4, REG_S5,
    REG_S6, REG_S7, REG_S8, REG_S9, REG_SP, REG_T0, REG_T1, REG_T2, REG_T3, REG_T4, REG_T5,
    REG_T6, REG_TP, REG_ZERO,
};
pub use rv32i_trace::{
    extract_rv32i_v2_boot_branch_trace, extract_rv32i_v2_branch_trace, Rv32iBootBranchTraceEntry,
    Rv32iBootBranchTraceKind, Rv32iBranchTraceEntry, Rv32iBranchTraceKind,
};
pub use rv32i_val::{
    validate_rv32i_v2, MachEffect, Rv32iBlockPlan, Rv32iFuncPlan, Rv32iPlan, RvAluOp, Sym32,
    Sym32Arena, ValLoc,
};
pub use wasm_bin::{
    decode_leb_s32, decode_leb_s64, decode_leb_u32, decode_wasm_v2_module, encode_leb_s32,
    encode_leb_s64, encode_leb_u32, expand_local_groups, WasmV2BlockType, WasmV2CodeBody,
    WasmV2Export, WasmV2ExportDesc, WasmV2FuncType, WasmV2Instr, WasmV2LocalGroup, WasmV2MemArg,
    WasmV2MemLimits, WasmV2Module, WasmV2ValType, MAX_WASM_V2_LOCALS,
};
pub use wasm_val::{
    mem_width_align_log2, validate_wasm_v2, wasm_mem_pages, wasm_val_type, WasmV2FuncPlan,
    WasmV2Plan,
};

/// Combined verified translation-validation gate for the full MiniIR v2 -> RV32I pipeline:
///   1. Gate 1 (`validate_ir_opt`): proves `opt` preserves `orig`'s semantics and active
///      call-stack peak weight as witnessed by `cert` (CFG dead-block elimination, block
///      renumbering, jump threading, and intra-block CSE/algebraic/constant simplifications).
///   2. Gate 2 (`validate_rv32i_v2`): proves raw RV32I `code_bytes` decode cleanly and
///      faithfully execute `opt` under register allocation, peephole optimization,
///      ILP32 ABI framing, and unified von Neumann memory semantics.
pub fn validate_v2_pipeline(
    orig: &ModuleV2,
    opt: &ModuleV2,
    cert: &OptCert,
    plan: &Rv32iPlan,
    code_bytes: &[u8],
) -> bool {
    validate_ir_opt(orig, opt, cert) && validate_rv32i_v2(opt, plan, code_bytes)
}

/// Combined verified translation-validation gate for the full MiniIR v2 -> WebAssembly Core 1.0 pipeline:
///   1. Gate 1 (`validate_ir_opt`): proves `opt` preserves `orig`'s semantics and active
///      call-stack peak weight as witnessed by `cert`.
///   2. Gate 2 (`validate_wasm_v2`): proves raw WebAssembly Core 1.0 MVP `wasm_bytes` decode
///      cleanly and faithfully execute `opt` under the local allocation plan `plan`.
pub fn validate_v2_wasm_pipeline(
    orig: &ModuleV2,
    opt: &ModuleV2,
    cert: &OptCert,
    plan: &WasmV2Plan,
    wasm_bytes: &[u8],
) -> bool {
    validate_ir_opt(orig, opt, cert) && validate_wasm_v2(opt, plan, wasm_bytes)
}
