import Magnetite.Proofs.RustRefinement
import Magnetite.Proofs.BinaryRoundTrip
import Magnetite.Proofs.SemanticPreservation
import Magnetite.Proofs.EvalRefinement

/-!
# End-to-End Verification Theorems for the Rust WebAssembly Core 1.0 Backend

## What is assumed, and what is not claimed

The theorems below are only as strong as the following, none of which they prove:

* **Extraction.** Charon and Aeneas translate `crates/magnetite-wasm-core` and
  `crates/magnetite-ir` faithfully, and the Aeneas Lean library models Rust scalars, `Vec`,
  and slices correctly. `scripts/extract-rust.sh --check` only rules out drift between
  the Rust source and `Magnetite.Extracted.MagnetiteWasmCore`.
* **Resource exhaustion.** The extracted model has unbounded stack and heap. The Rust functions
  recurse on `Expr`, and the well-formedness check runs before the node-count limit, so a
  sufficiently deep input overflows the native stack and aborts instead of returning `Err`.
  Allocation failure likewise aborts. "Never panics" here means: in the Aeneas model.
  The evaluator `magnetite_ir::eval_module` also builds its local vector before checking its
  size, so its refinement theorem (`eval_module_spec`) assumes `param_count + local_count`
  fits in `usize`; this always holds for supported modules.
* **Specifications.** `Magnetite.MiniIR.Spec` and `Magnetite.Wasm.{Syntax,Binary,Validate,Semantics}`
  are hand-written models of MiniIR v1 and of the restricted subset of WebAssembly Core 1.0
  (W3C Recommendation, 5 December 2019) that the backend emits. They are not derived from, or
  proven equivalent to, the official specification. `decodeModule` and `validateModuleProfile`
  accept only this profile, not all of Core 1.0.
* **Proof checking.** The Lean kernel is sound. `lean4lean` rechecks the `Magnetite.*` modules
  only; the Aeneas library, Mathlib, and Lean core are taken from their compiled `.olean` files.
* **Build.** `rustc`, LLVM, and the linker compile the Rust source correctly.
* **Deployment.** Whatever runs the emitted bytes (its decoder, validator, interpreter or
  compiler, host, OS, and hardware) is outside the theorem. The theorem applies only to the
  exact emitted bytes; any unverified post-processing (e.g., `wasm-opt` or proposal lowering)
  invalidates the guarantee unless the resulting final bytes are separately verified. The
  runtime tests against SpaceWasm and Wasmi are compatibility evidence, not proof.

Not claimed: that passing Wasm validation implies functional correctness; that the step bound
or any fuel metering gives a worst-case execution time; that using SpaceWasm confers any flight
or certification status.

## Structure

Composes:
1. Direct Aeneas implementation refinement on `magnetite_wasm_core::compile_module_with_config`
   (`Magnetite.Proofs.RustRefinement`)
2. Complete binary module & LEB128 encoding/decoding round-trip
   (`Magnetite.Proofs.BinaryRoundTrip`)
3. Restricted WebAssembly Core 1.0 profile validation, instantiation, termination,
   trap-freedom, zero external effects, resource bounds (locals, operand stack, control nesting),
   and semantic preservation (`Magnetite.Proofs.SemanticPreservation`)
4. Refinement of the Rust reference evaluator `magnetite_ir::eval_module` to
   `MiniIR.evalModule` (`Magnetite.Proofs.EvalRefinement`)

Every theorem targets the final emitted `.wasm` byte sequence produced directly by the
extracted Rust compiler core — never stopping at WAT text or an instruction AST.
-/

namespace Magnetite.Proofs.EndToEnd

open Aeneas Aeneas.Std Result
open magnetite_ir.magnetite_wasm_core
open Magnetite.MiniIR
open Magnetite.Wasm
open Magnetite.Wasm.Binary
open Magnetite.Wasm.Validate
open Magnetite.Wasm.Semantics
open Magnetite.Compiler
open Magnetite.Proofs.BinaryRoundTrip
open Magnetite.Proofs.SemanticPreservation
open Magnetite.Proofs.RustRefinement
open Magnetite.Proofs.EvalRefinement

/--
  End-to-end semantic specification for a concrete `.wasm` byte sequence `bytes`
  compiled from a supported MiniIR module `irMod` with single function `f`.
-/
def WasmBytesCorrect (irMod : MiniIR.Module) (f : MiniIR.Function) (bytes : List UInt8) : Prop :=
  bytes.length < 8192 ∧
  ∃ wm inst,
    decodeModule bytes = some wm ∧
    ValidProfileModule wm ∧
    instantiate emptyEnv wm = some inst ∧
    inst.initEffects = [] ∧
    ∀ args : List UInt32, args.length = f.paramCount →
      ∃ result stats,
        MiniIR.evalModule irMod args = some result ∧
        invoke inst f.name args (3 * nodeCount f.body + 1) = .ok result stats ∧
        stats.steps ≤ 2 * nodeCount f.body ∧
        stats.localsCount = f.paramCount + f.localCount ∧
        stats.localsCount ≤ maxParams + maxExtraLocals ∧
        stats.peakStack ≤ stackDepth f.body ∧
        stats.peakStack ≤ maxStackDepth ∧
        stats.peakCtrl ≤ 1 + controlDepth f.body ∧
        stats.peakCtrl ≤ 1 + maxControlDepth ∧
        stats.effects = []

/--
  Helper: any byte sequence produced by `compileModuleBytes` for a supported module
  satisfies the complete binary-to-execution theorem `WasmBytesCorrect`.
-/
theorem compileModuleBytes_correct
    (irMod : MiniIR.Module) (f : MiniIR.Function) (bytes : List UInt8)
    (hf : irMod.functions = [f])
    (hbytes : compileModuleBytes irMod = some bytes) :
    WasmBytesCorrect irMod f bytes := by
  unfold compileModuleBytes at hbytes
  cases hcomp : compileToWasm irMod with
  | none => simp [hcomp] at hbytes
  | some wm =>
      simp only [hcomp, Option.map_some, Option.some.injEq] at hbytes
      subst hbytes
      rcases decodeModule_encodeModule_compiled irMod wm hcomp with ⟨hdec, hlen⟩
      have hval : ValidProfileModule wm := validateModuleProfile_compiled irMod wm hcomp
      rcases instantiate_compiled irMod wm hcomp with ⟨inst, hinst, hinitEff⟩
      refine ⟨hlen, wm, inst, hdec, hval, hinst, hinitEff, ?_⟩
      intro args hargs
      exact invoke_compiled_correct irMod f wm inst args hcomp hf hinst hargs

/--
  Main Milestone 1 Theorem — End-to-End Correctness of the Rust Backend Core:
  For EVERY Rust `magnetite_ir::Module` `m` and `CompileConfig` `cfg` satisfying
  `ValidConfig (toIRConfig cfg)` and `SupportedModule (toIRModule m)` (with function `f`),
  calling the Aeneas-extracted Rust compiler
  `magnetite_wasm_core::compile_module_with_config m cfg`:
  1. terminates without panicking and returns `Ok(rustBytes)`;
  2. emits a compact `.wasm` binary (`< 8192` bytes);
  3. decodes cleanly under the pinned WebAssembly Core 1.0 binary grammar (magic, version,
     canonical `u32`/`s32` LEB128, sections, instructions) into the intended `Wasm.Module`;
  4. validates under the declared restricted Core 1.0 profile (no imports, WASI, memories,
     tables, globals, start, calls, loops, floats, SIMD, threads, exceptions, or GC);
  5. instantiates deterministically in the declared empty environment with zero effects;
  6. terminates on EVERY admitted input `args`, agrees with `MiniIR.evalModule`, never traps,
     produces zero external effects, and obeys explicit bounds on locals (`≤ 20`),
     operand-stack depth (`≤ 64`), and control nesting (`≤ 33`).
-/
theorem rust_backend_end_to_end_correct
    (m : magnetite_ir.Module) (cfg : CompileConfig) (f : MiniIR.Function)
    (hcfg : ValidConfig (toIRConfig cfg))
    (hsupp : SupportedModule (toIRModule m))
    (hf : (toIRModule m).functions = [f]) :
    ∃ rustBytes,
      compile_module_with_config m cfg = ok (.Ok rustBytes) ∧
      WasmBytesCorrect (toIRModule m) f (bytesToList rustBytes.val) := by
  rcases result_eq_ok_of_spec (compile_module_with_config_spec m cfg) with ⟨r, hrEq, hrSpec⟩
  cases r with
  | Err err =>
      exact False.elim (hrSpec ⟨hcfg, hsupp⟩)
  | Ok rustBytes =>
      refine ⟨rustBytes, hrEq, ?_⟩
      exact compileModuleBytes_correct (toIRModule m) f (bytesToList rustBytes.val) hf hrSpec.2.2

/--
  Explicit Rejection of Unsupported Inputs and Configurations:
  For EVERY Rust `magnetite_ir::Module` `m` and `CompileConfig` `cfg` outside the declared
  supported domain or pinned configuration, `compile_module_with_config m cfg` terminates
  without panicking and explicitly returns `Err(err)`.
-/
theorem rust_backend_rejects_unsupported
    (m : magnetite_ir.Module) (cfg : CompileConfig)
    (hunsupp : ¬ (ValidConfig (toIRConfig cfg) ∧ SupportedModule (toIRModule m))) :
    ∃ err, compile_module_with_config m cfg = ok (.Err err) := by
  rcases result_eq_ok_of_spec (compile_module_with_config_spec m cfg) with ⟨r, hrEq, hrSpec⟩
  cases r with
  | Err err =>
      exact ⟨err, hrEq⟩
  | Ok rustBytes =>
      exact False.elim (hunsupp ⟨hrSpec.1, hrSpec.2.1⟩)

/--
  Exact Supported-Domain Completeness and Soundness (`↔` characterization) directly on
  the Rust compiler core `compile_module_with_config`.
-/
theorem rust_backend_supported_iff
    (m : magnetite_ir.Module) (cfg : CompileConfig) :
    (∃ rustBytes, compile_module_with_config m cfg = ok (.Ok rustBytes)) ↔
    (ValidConfig (toIRConfig cfg) ∧ SupportedModule (toIRModule m)) := by
  constructor
  · rintro ⟨rustBytes, hok⟩
    rcases result_eq_ok_of_spec (compile_module_with_config_spec m cfg) with ⟨r, hrEq, hrSpec⟩
    rw [hok] at hrEq
    have hEq := Result.ok_injective hrEq
    subst hEq
    exact ⟨hrSpec.1, hrSpec.2.1⟩
  · rintro ⟨hcfg, hsupp⟩
    rcases result_eq_ok_of_spec (compile_module_with_config_spec m cfg) with ⟨r, hrEq, hrSpec⟩
    cases r with
    | Err err => exact False.elim (hrSpec ⟨hcfg, hsupp⟩)
    | Ok rustBytes => exact ⟨rustBytes, hrEq⟩

/--
  Per-Output Artifact Certificate Binding Theorem:
  Binds a concrete Rust input IR module `m`, concrete configuration `cfg`, and exact emitted
  `.wasm` artifact byte sequence `artifactBytes` directly to both:
  1. the extracted Rust compiler `compile_module_with_config m cfg` emitting `artifactBytes`
     byte-for-byte, and
  2. `WasmBytesCorrect` (decoding, validation, instantiation, termination, MiniIR agreement
     on all admitted inputs, trap-freedom, zero effects, and resource bounds) on `artifactBytes`.
-/
theorem rust_backend_concrete_artifact_correct
    (m : magnetite_ir.Module) (cfg : CompileConfig) (f : MiniIR.Function)
    (artifactBytes : List UInt8)
    (hcfg : ValidConfig (toIRConfig cfg))
    (hsupp : SupportedModule (toIRModule m))
    (hf : (toIRModule m).functions = [f])
    (hbytes : compileModuleBytes (toIRModule m) = some artifactBytes) :
    (∃ rustBytes,
      compile_module_with_config m cfg = ok (.Ok rustBytes) ∧
      bytesToList rustBytes.val = artifactBytes) ∧
    WasmBytesCorrect (toIRModule m) f artifactBytes := by
  rcases result_eq_ok_of_spec (compile_module_with_config_spec m cfg) with ⟨r, hrEq, hrSpec⟩
  cases r with
  | Err err =>
      exact False.elim (hrSpec ⟨hcfg, hsupp⟩)
  | Ok rustBytes =>
      have heqBytes : bytesToList rustBytes.val = artifactBytes := by
        have h1 := hrSpec.2.2
        rw [hbytes] at h1
        injection h1 with h2
        exact h2.symm
      exact ⟨⟨rustBytes, hrEq, heqBytes⟩,
             compileModuleBytes_correct (toIRModule m) f artifactBytes hf hbytes⟩

/--
  Agreement of the Compiled Artifact with the Rust Reference Evaluator:
  For EVERY supported Rust `magnetite_ir::Module` `m` and admitted Rust argument slice `args`,
  the Aeneas-extracted Rust evaluator `magnetite_ir::eval_module m args` terminates with
  `Ok(v)`, and invoking the exported function of the `.wasm` bytes emitted by
  `compile_module_with_config m cfg` on the same arguments returns exactly `v`.
  This states semantic preservation between two extracted Rust functions; the Lean
  `MiniIR.evalModule` is only the intermediary.
-/
theorem rust_backend_agrees_with_rust_evaluator
    (m : magnetite_ir.Module) (cfg : CompileConfig) (f : MiniIR.Function)
    (args : Slice Std.U32)
    (hcfg : ValidConfig (toIRConfig cfg))
    (hsupp : SupportedModule (toIRModule m))
    (hf : (toIRModule m).functions = [f])
    (hargs : args.val.length = f.paramCount) :
    ∃ rustBytes v wm inst stats,
      compile_module_with_config m cfg = ok (.Ok rustBytes) ∧
      magnetite_ir.eval_module m args = ok (.Ok v) ∧
      decodeModule (bytesToList rustBytes.val) = some wm ∧
      instantiate emptyEnv wm = some inst ∧
      invoke inst f.name (u32sToList args.val) (3 * nodeCount f.body + 1) =
        .ok (u32ToUInt32 v) stats := by
  rcases rust_backend_end_to_end_correct m cfg f hcfg hsupp hf with
    ⟨rustBytes, hcomp, _, wm, inst, hdec, _, hinst, _, hall⟩
  have hlen : (u32sToList args.val).length = f.paramCount := by
    simp [u32sToList, hargs]
  rcases hall (u32sToList args.val) hlen with ⟨result, stats, heval, hinv, _⟩
  rcases result_eq_ok_of_spec (eval_module_spec_of_supported m args hsupp) with ⟨r, hrEq, hrSpec⟩
  cases r with
  | Err err => simp [EvalAgrees, heval] at hrSpec
  | Ok v =>
      have hv : result = u32ToUInt32 v := by
        simpa [EvalAgrees, heval] using hrSpec
      rw [hv] at hinv
      exact ⟨rustBytes, v, wm, inst, stats, hcomp, hrEq, hdec, hinst, hinv⟩

/-- Helper constructor for concrete Rust `alloc.vec.Vec` values inside per-output certificates. -/
def mkRustVec {α : Type} (l : List α) (h : l.length ≤ 4294967295 := by decide) : alloc.vec.Vec α :=
  ⟨Slice.from l (by
    have hu32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
    have hu64 : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
    rcases Usize.bounds_eq with hb | hb <;> rw [hb] <;> omega)⟩

/-- Helper for per-output certificates: if `compileModuleBytes m = some bs`, then `SupportedModule m`. -/
theorem supportedModule_of_compileModuleBytes {m : MiniIR.Module} {bs : List UInt8}
    (h : compileModuleBytes m = some bs) : SupportedModule m := by
  apply (compileToWasm_isSome_iff m).mp
  unfold compileModuleBytes at h
  cases hcomp : compileToWasm m with
  | none => simp [hcomp] at h
  | some _ => rfl

end Magnetite.Proofs.EndToEnd
