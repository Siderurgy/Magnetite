import Lean
import Magnetite.Proofs.EndToEnd
import Magnetite.Proofs.Rv32iEndToEnd
import Magnetite.Proofs.V2CodecRefinement
import Magnetite.Proofs.Rv32iV2EndToEnd
import Magnetite.Proofs.Rv32iV2BootEndToEnd
import Magnetite.Proofs.Rv32iV2TraceRefinement
import Magnetite.Proofs.WasmV2EndToEnd
import Magnetite.Proofs.AArch64V2EndToEnd
import Magnetite.Proofs.AArch64V2BootEndToEnd

/-!
# Programmatic Axiom Audit

Inspects every core Magnetite verification theorem in the Lean environment and **fails
compilation** if any theorem depends on:
- `sorryAx`
- `Lean.ofReduceBool` or `Lean.trustCompiler`
- any non-standard or custom axiom

Only the three standard Lean 4 foundational axioms (`propext`, `Classical.choice`, `Quot.sound`)
are permitted.
-/

namespace Magnetite.Proofs.AxiomAudit

open Lean

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Fail elaboration if any of `thms` depends on an axiom outside `allowedAxioms`.
    Also used by generated per-output certificates to audit their own theorem. -/
def assertStandardAxioms (thms : List Name) : Lean.Elab.Command.CommandElabM Unit := do
  for thm in thms do
    let axioms ← Lean.collectAxioms thm
    let forbidden := axioms.toList.filter fun ax => !allowedAxioms.contains ax
    if !forbidden.isEmpty then
      throwError "Axiom audit FAILED for {thm}: forbidden axioms {forbidden}"
    IO.println s!"[AXIOM AUDIT OK] {thm}: {axioms.toList}"

private def auditedTheorems : List Name :=
  [ ``Magnetite.Proofs.Leb128.decodeU32_encodeU32,
    ``Magnetite.Proofs.Leb128.decodeS32_encodeS32,
    ``Magnetite.Proofs.BinaryRoundTrip.decodeModule_encodeModule_compiled,
    ``Magnetite.Proofs.SemanticPreservation.validateModuleProfile_compiled,
    ``Magnetite.Proofs.SemanticPreservation.instantiate_compiled,
    ``Magnetite.Proofs.SemanticPreservation.invoke_compiled_correct,
    ``Magnetite.Proofs.RustRefinement.compile_module_spec,
    ``Magnetite.Proofs.RustRefinement.compile_module_with_config_spec,
    ``Magnetite.Proofs.EvalRefinement.eval_binop_spec,
    ``Magnetite.Proofs.EvalRefinement.eval_expr_spec,
    ``Magnetite.Proofs.EvalRefinement.eval_module_spec,
    ``Magnetite.Proofs.EvalRefinement.eval_module_spec_of_supported,
    ``Magnetite.Proofs.EndToEnd.rust_backend_end_to_end_correct,
    ``Magnetite.Proofs.EndToEnd.rust_backend_rejects_unsupported,
    ``Magnetite.Proofs.EndToEnd.rust_backend_supported_iff,
    ``Magnetite.Proofs.EndToEnd.rust_backend_agrees_with_rust_evaluator,
    ``Magnetite.Proofs.EndToEnd.rust_backend_concrete_artifact_correct,
    ``Magnetite.Proofs.Rv32iEncodeRoundTrip.decodeInstr_encodeInstr,
    ``Magnetite.Proofs.Rv32iEncodeRoundTrip.decodeProgram_encodeProgram,
    ``Magnetite.Proofs.Rv32iSemanticPreservation.branchTable_sound_and_complete,
    ``Magnetite.Proofs.Rv32iSemanticPreservation.rv32i_compiled_exec_correct,
    ``Magnetite.Proofs.Rv32iSemanticPreservation.rv32i_compiled_exec_unified_correct,
    ``Magnetite.Proofs.Rv32iRefinement.compile_module_spec,
    ``Magnetite.Proofs.Rv32iRefinement.compile_module_with_config_spec,
    ``Magnetite.Proofs.Rv32iEndToEnd.rust_rv32i_end_to_end_correct,
    ``Magnetite.Proofs.Rv32iEndToEnd.rust_rv32i_rejects_unsupported,
    ``Magnetite.Proofs.Rv32iEndToEnd.rust_rv32i_supported_iff,
    ``Magnetite.Proofs.Rv32iEndToEnd.rust_rv32i_agrees_with_rust_evaluator,
    ``Magnetite.Proofs.Rv32iEndToEnd.rust_rv32i_concrete_artifact_correct,
    ``Magnetite.MiniIRv2.evalFuncV2Peak_le_staticPeakStack,
    ``Magnetite.MiniIRv2.evalModuleV2CallDepth_le_funcs_len,
    ``Magnetite.MiniIRv2.evalModuleV2CallDepth_le_fuel,
    ``Magnetite.Proofs.V2CodecRoundTrip.decodeModuleV2_encodeModuleV2,
    ``Magnetite.Proofs.V2CodecRoundTrip.decodeModuleV2_rejects_unknown_version,
    ``Magnetite.Proofs.V2CodecRoundTrip.decodeModuleV2_rejects_unknown_feature_flags,
    ``Magnetite.Proofs.V2CodecRefinement.encode_module_v2_refines,
    ``Magnetite.Proofs.V2CodecRefinement.decode_module_v2_refines,
    ``Magnetite.Proofs.V2CodecRefinement.rust_codec_round_trip,
    ``Magnetite.Proofs.V2CodecRefinement.rust_codec_rejects_unknown_version,
    ``Magnetite.Proofs.V2CodecRefinement.rust_codec_rejects_unknown_feature_flags,
    ``Magnetite.Proofs.V2OptValidator.validateIrOpt_sound,
    ``Magnetite.Proofs.V2OptValidator.validateIrOpt_sound_trapped,
    ``Magnetite.Proofs.V2OptValidator.validateIrOpt_peak_eq,
    ``Magnetite.Proofs.V2OptValidator.validateIrOpt_peak_eq_trapped,
    ``Magnetite.Proofs.V2OptValidator.validateIrOpt_dead_unreachable,
    ``Magnetite.Proofs.V2OptValidator.extractIrBranchProvenance_sound_and_complete,
    ``Magnetite.Proofs.Rv32iV2Lowering.lowerIrBlockSym_sim,
    ``Magnetite.Proofs.Rv32iV2Lowering.lowerIrBlockSym_sim_trapped,
    ``Magnetite.Proofs.Rv32iV2Lowering.lowerIrBlockSym_wf,
    ``Magnetite.Proofs.Rv32iV2Validator.validateRv32iV2_peakStack_le_callDepth,
    ``Magnetite.Proofs.Rv32iV2Validator.validateRv32iV2_sound,
    ``Magnetite.Proofs.Rv32iV2Validator.validateRv32iV2_sound_trapped,
    ``Magnetite.Proofs.V2EvalRefinement.validate_v2_module_spec,
    ``Magnetite.Proofs.V2EvalRefinement.eval_v2_module_spec,
    ``Magnetite.Proofs.V2EvalRefinement.eval_func_v2_trapped_spec,
    ``Magnetite.Proofs.V2EvalRefinement.eval_v2_module_trapped_spec,
    ``Magnetite.Proofs.V2IrOptRefinement.validate_ir_opt_refines,
    ``Magnetite.Proofs.V2IrOptRefinement.extract_ir_branch_provenance_refines,
    ``Magnetite.Proofs.Rv32iV2IsaSymRefinement.decode_code_bytes_spec,
    ``Magnetite.Proofs.Rv32iV2IsaSymRefinement.lower_ir_block_sym_refines,
    ``Magnetite.Proofs.Rv32iV2ValRefinement.validate_rv32i_v2_refines,
    ``Magnetite.Proofs.Rv32iV2ValRefinement.validate_v2_pipeline_refines,
    ``Magnetite.Proofs.Rv32iV2EndToEnd.rust_v2_pipeline_bytes_correct,
    ``Magnetite.Proofs.Rv32iV2EndToEnd.rust_v2_pipeline_bytes_correct_of_call_depth,
    ``Magnetite.Proofs.Rv32iV2EndToEnd.rust_v2_pipeline_bytes_correct_of_static_peak,
    ``Magnetite.Proofs.Rv32iV2EndToEnd.rust_v2_pipeline_bytes_correct_of_acyclic,
    ``Magnetite.Proofs.Rv32iV2EndToEnd.rust_v2_pipeline_bytes_correct_of_rust_eval,
    ``Magnetite.Proofs.Rv32iV2EndToEnd.v2_concrete_artifact_correct,
    ``Magnetite.Proofs.Rv32iV2EndToEnd.v2_concrete_recursive_artifact_correct,
    ``Magnetite.Proofs.Rv32iV2EndToEnd.rust_v2_pipeline_bytes_trapped,
    ``Magnetite.Proofs.Rv32iV2EndToEnd.rust_v2_pipeline_bytes_trapped_of_call_depth,
    ``Magnetite.Proofs.Rv32iV2EndToEnd.rust_v2_pipeline_bytes_trapped_of_static_peak,
    ``Magnetite.Proofs.Rv32iV2EndToEnd.rust_v2_pipeline_bytes_trapped_of_rust_eval,
    ``Magnetite.Proofs.Rv32iV2EndToEnd.v2_concrete_artifact_trapped,
    ``Magnetite.Proofs.Rv32iV2BootImage.buildRv32iV2BootImage_sound,
    ``Magnetite.Proofs.Rv32iV2BootImage.buildRv32iV2BootImage_sound_trapped,
    ``Magnetite.Proofs.Rv32iV2BootRefinement.build_rv32i_v2_boot_image_refines,
    ``Magnetite.Proofs.Rv32iV2BootEndToEnd.rust_v2_boot_image_correct,
    ``Magnetite.Proofs.Rv32iV2BootEndToEnd.rust_v2_boot_image_correct_of_rust_eval,
    ``Magnetite.Proofs.Rv32iV2BootEndToEnd.v2_concrete_boot_image_correct,
    ``Magnetite.Proofs.Rv32iV2BootEndToEnd.rust_v2_boot_image_trapped,
    ``Magnetite.Proofs.Rv32iV2BootEndToEnd.rust_v2_boot_image_trapped_of_rust_eval,
    ``Magnetite.Proofs.Rv32iV2BootEndToEnd.v2_concrete_boot_image_trapped,
    ``Magnetite.Proofs.Rv32iV2BranchTrace.extractRv32iV2BranchTrace_sound_and_complete,
    ``Magnetite.Proofs.Rv32iV2BranchTrace.extractRv32iV2BootBranchTrace_sound_and_complete,
    ``Magnetite.Proofs.Rv32iV2BranchTrace.v2_concrete_branch_trace_verified,
    ``Magnetite.Proofs.Rv32iV2BranchTrace.v2_concrete_boot_branch_trace_verified,
    ``Magnetite.Proofs.Rv32iV2TraceRefinement.extract_rv32i_v2_branch_trace_refines,
    ``Magnetite.Proofs.Rv32iV2TraceRefinement.extract_rv32i_v2_boot_branch_trace_refines,
    ``Magnetite.Proofs.Rv32iV2TraceRefinement.rust_v2_branch_trace_sound_and_complete,
    ``Magnetite.Proofs.Rv32iV2TraceRefinement.rust_v2_boot_branch_trace_sound_and_complete,
    ``Magnetite.Proofs.WasmV2Validator.validateWasmV2_valid_module,
    ``Magnetite.Proofs.WasmV2Validator.validateWasmV2_sound,
    ``Magnetite.Proofs.WasmV2Validator.validateWasmV2_sound_trapped,
    ``Magnetite.Proofs.WasmV2Refinement.expand_local_groups_refines,
    ``Magnetite.Proofs.WasmV2Refinement.decode_wasm_v2_module_funcs_bound,
    ``Magnetite.Proofs.WasmV2Refinement.decode_wasm_v2_module_refines,
    ``Magnetite.Proofs.WasmV2Refinement.validate_wasm_v2_refines,
    ``Magnetite.Proofs.WasmV2Refinement.validate_v2_wasm_pipeline_refines,
    ``Magnetite.Proofs.WasmV2EndToEnd.rust_v2_wasm_pipeline_bytes_correct,
    ``Magnetite.Proofs.WasmV2EndToEnd.rust_v2_wasm_pipeline_bytes_trapped,
    ``Magnetite.Proofs.WasmV2EndToEnd.rust_v2_wasm_pipeline_bytes_correct_of_rust_eval,
    ``Magnetite.Proofs.WasmV2EndToEnd.rust_v2_wasm_pipeline_bytes_trapped_of_rust_eval,
    ``Magnetite.Proofs.WasmV2EndToEnd.v2_wasm_concrete_artifact_correct,
    ``Magnetite.Proofs.WasmV2EndToEnd.v2_wasm_concrete_artifact_trapped,
    ``Magnetite.Proofs.AArch64V2EncodeRoundTrip.decodeA64Word_encodeA64Instr,
    ``Magnetite.Proofs.AArch64V2EncodeRoundTrip.decodeA64Bytes_encodeA64Bytes,
    ``Magnetite.Proofs.AArch64V2EncodeRoundTrip.decodeA64Word_some_wf,
    ``Magnetite.Proofs.AArch64V2EncodeRoundTrip.decodeA64Word_some_encode,
    ``Magnetite.Proofs.AArch64V2Lowering.lowerIrBlockSymA64_wf,
    ``Magnetite.Proofs.AArch64V2Lowering.lowerIrBlockSymA64_sim_ok,
    ``Magnetite.Proofs.AArch64V2Lowering.lowerIrBlockSymA64_sim_trapped,
    ``Magnetite.Proofs.AArch64V2Validator.validateAArch64V2_sound,
    ``Magnetite.Proofs.AArch64V2Validator.validateAArch64V2_sound_trapped,
    ``Magnetite.Proofs.AArch64V2BootImage.evalFuncV2Peak_le_aarch64StaticPeakStack,
    ``Magnetite.Proofs.AArch64V2BootImage.buildAArch64V2BootImage_sound,
    ``Magnetite.Proofs.AArch64V2BootImage.buildAArch64V2BootImage_sound_trapped,
    ``Magnetite.Proofs.AArch64V2Refinement.decode_a64_word_spec,
    ``Magnetite.Proofs.AArch64V2Refinement.decode_a64_bytes_spec,
    ``Magnetite.Proofs.AArch64V2Refinement.validate_aarch64_v2_refines,
    ``Magnetite.Proofs.AArch64V2Refinement.validate_v2_aarch64_pipeline_refines,
    ``Magnetite.Proofs.AArch64V2Refinement.build_aarch64_v2_boot_image_refines,
    ``Magnetite.Proofs.AArch64V2EndToEnd.validateAArch64V2_peakStack_le_callDepth,
    ``Magnetite.Proofs.AArch64V2EndToEnd.rust_v2_aarch64_pipeline_bytes_correct,
    ``Magnetite.Proofs.AArch64V2EndToEnd.rust_v2_aarch64_pipeline_bytes_correct_of_call_depth,
    ``Magnetite.Proofs.AArch64V2EndToEnd.rust_v2_aarch64_pipeline_bytes_correct_of_static_peak,
    ``Magnetite.Proofs.AArch64V2EndToEnd.rust_v2_aarch64_pipeline_bytes_correct_of_rust_eval,
    ``Magnetite.Proofs.AArch64V2EndToEnd.v2_aarch64_concrete_artifact_correct,
    ``Magnetite.Proofs.AArch64V2EndToEnd.rust_v2_aarch64_pipeline_bytes_trapped,
    ``Magnetite.Proofs.AArch64V2EndToEnd.rust_v2_aarch64_pipeline_bytes_trapped_of_rust_eval,
    ``Magnetite.Proofs.AArch64V2EndToEnd.v2_aarch64_concrete_artifact_trapped,
    ``Magnetite.Proofs.AArch64V2BootEndToEnd.rust_v2_aarch64_boot_image_correct,
    ``Magnetite.Proofs.AArch64V2BootEndToEnd.rust_v2_aarch64_boot_image_correct_of_rust_eval,
    ``Magnetite.Proofs.AArch64V2BootEndToEnd.v2_aarch64_concrete_boot_image_correct,
    ``Magnetite.Proofs.AArch64V2BootEndToEnd.rust_v2_aarch64_boot_image_trapped,
    ``Magnetite.Proofs.AArch64V2BootEndToEnd.rust_v2_aarch64_boot_image_trapped_of_rust_eval,
    ``Magnetite.Proofs.AArch64V2BootEndToEnd.v2_aarch64_concrete_boot_image_trapped ]

#eval assertStandardAxioms auditedTheorems

end Magnetite.Proofs.AxiomAudit
