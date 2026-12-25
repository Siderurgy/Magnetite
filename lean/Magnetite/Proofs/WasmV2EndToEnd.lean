import Magnetite.Proofs.V2OptValidator
import Magnetite.Proofs.WasmV2Validator
import Magnetite.Proofs.V2EvalRefinement
import Magnetite.Proofs.V2IrOptRefinement
import Magnetite.Proofs.WasmV2Refinement

/-!
# End-to-End Verification Theorems for the MiniIR v2 Two-Gate Translation-Validation WebAssembly Core 1.0 Pipeline

## Architecture & Trust Boundary (What is proved, what is assumed, and what is NOT claimed)

Magnetite's v2 WebAssembly pipeline separates **untrusted optimization & code generation** from
**formally verified translation validation**:

* **Untrusted (outside the TCB):**
  - `crates/magnetite-v2-opt` (including `wasm_codegen.rs`): constant folding, algebraic & CSE
    peephole simplification, dead-code and dead-block elimination, jump threading / trampoline
    folding, block renumbering, local coalescing, and WebAssembly Core 1.0 binary emission. Any
    bug in these passes (or in the emitted Gate 1 witness `OptCert` or Gate 2 plan `WasmV2Plan`)
    can only cause Gate 1 or Gate 2 to reject the output; it can NEVER produce an accepted `.wasm`
    binary that disagrees with `orig`.
  - `crates/rustc_codegen_magnetite` (MIR → MiniIR v2 frontend) and external frontends emitting
    versioned `.mni2` wire modules: translate source programs into `MiniIR v2`. Frontend lowering
    is outside these Lean theorems; the theorems begin at `orig : MiniIR v2` (or its Rust
    `eval_v2_module` result) and end at the exact raw `.wasm` binary bytes.
* **Verified (inside the TCB, proved in Lean 4 on the Aeneas extraction):**
  - Gate 1 (`magnetite_v2_validator::ir_opt::validate_ir_opt`): Rust `#![no_std]`
    `#![forbid(unsafe_code)]` witness-driven CFG + symbolic IR equivalence validator taking an
    untrusted `OptCert` witness and proving forward bounded-fuel semantic simulation for both
    returning executions (`orig = .ok` at `fuel` implies `opt = .ok` at `fuel`) and explicit
    traps (`orig = .error .trapped` implies `opt = .error .trapped`)
    (`Magnetite.Proofs.V2IrOptRefinement` + `Magnetite.Proofs.V2OptValidator`).
  - Gate 2 (`magnetite_v2_validator::wasm_bin::decode_wasm_v2_module` and
    `magnetite_v2_validator::wasm_val::validate_wasm_v2`): Rust `#![no_std]`
    `#![forbid(unsafe_code)]` strict direct-binary WebAssembly Core 1.0 MVP decoder and
    canonical structured CFG dispatcher validator (`Magnetite.Proofs.WasmV2Refinement` +
    `Magnetite.Proofs.WasmV2Validator`). Accepts only sections `Type (1)`, `Function (3)`,
    optional `Memory (5)` (exact 64 KiB page count `min = max = wasmMemPages memSize`),
    `Export (7)` (`"main"`, plus `"memory"` iff `memSize > 0`), and `Code (10)` in canonical
    order with no duplicates, no trailing bytes, no imports/tables/globals/start/elements/data,
    and no post-1.0 proposals. Explicit `TermV2.trap` lowers to `unreachable` and is proved to
    yield `.trap .unreachable`.
  - Composed entry point (`magnetite_v2_validator::validate_v2_wasm_pipeline`): runs Gate 1 then
    Gate 2 on `(orig, opt, cert, plan, wasm_bytes)`.
  - Rust reference evaluator (`magnetite_ir_v2::eval_v2_module`) and structural validator
    (`magnetite_ir_v2::validate_v2_module`) (`Magnetite.Proofs.V2EvalRefinement`).

The theorems below are only as strong as the following assumptions, none of which they prove:

* **Extraction.** Charon and Aeneas translate `crates/magnetite-ir-v2` and
  `crates/magnetite-v2-validator` faithfully into `Magnetite.Extracted.MagnetiteV2Core`, and
  the Aeneas Lean library models Rust scalars, `Vec`, and slices accurately.
  `scripts/extract-rust.sh --check` rules out drift between the Rust sources and the extracted
  Lean files, not bugs in Charon or Aeneas themselves.
* **Resource exhaustion.** The extracted model has unbounded host stack and heap. Deeply nested
  inputs or allocation failure on the host can abort the Rust validator instead of returning
  `false`. Within the Aeneas model, `validate_v2_wasm_pipeline` returning `ok true` guarantees no
  panic occurred along that execution.
* **Specifications.** `Magnetite.MiniIRv2.Spec` and
  `Magnetite.WasmV2.{Syntax,Binary,Validate,Semantics}` are hand-written models of MiniIR v2 and
  of the WebAssembly Core 1.0 MVP profile (W3C Recommendation, 5 December 2019) that the backend
  validates. They are not mechanically derived from, or proved equivalent to, the official W3C
  specification. `decodeWasmV2Module` and `validateModule` accept only this restricted profile
  (no imports, tables, globals, start, elements, data, floats, SIMD, threads, exceptions, or GC).
* **Proof checking.** The Lean 4 kernel is sound. `lean4lean` independently rechecks all
  `Magnetite.*` modules; the Aeneas library, Mathlib, and Lean core are taken from `.olean` files.
  `AxiomAudit.lean` verifies that every theorem depends only on the standard Lean axioms
  `[propext, Classical.choice, Quot.sound]` (no `sorry`, no `admit`, no `native_decide`, no
  `bv_decide`, no `Lean.ofReduceBool` / `Lean.trustCompiler`).
* **Build, certificates & deployment.** `rustc`, LLVM, the linker, WebAssembly engines, hosts,
  OSes, and hardware are outside the theorem. For per-output Lean certificates emitted by
  `magnetite-cli compile-wasm-v2 --emit-cert` (`crates/magnetite-cli/src/cert_wasm_v2.rs`), the
  Lean 4 kernel and `lean4lean` directly verify `validateIrOpt` and `validateWasmV2` on the
  rendered Lean terms `certOrigModule` and `certArtifactBytes`, while trusting that
  `cert_wasm_v2.rs` faithfully rendered the Rust `ModuleV2` AST and raw `.wasm` bytes into those
  Lean terms. The theorem targets only the exact unmodified raw `.wasm` byte vector `wasmBytes`;
  any unverified post-processing (`wasm-opt`, proposal lowering, binary rewriting) invalidates
  the guarantee unless the final bytes are re-validated. Runtime tests against strict `wasmparser`
  (`WASM1`), pinned NASA SpaceWasm (`strict-assertions` + zero-allocation execution guard), and
  `wasmi` 2.0.5 provide compatibility evidence, not proof.

Not claimed:
* **Behavior when MiniIR v2 evaluation returns a non-trap `.error`:** explicit `.error .trapped`
  (`TermV2.trap`, such as lowered Rust `Assert` failures) IS proved to decode, validate,
  instantiate, and trap cleanly with `.trap .unreachable`. For non-trap `.error` cases —
  out-of-bounds or misaligned linear-memory access, invalid module/arity, or insufficient fuel —
  the WebAssembly execution remains unconstrained.
* **Engine-specific stack/frame limits** (e.g., SpaceWasm caller-configured `MAX_CONTROL_FRAMES`
  and `MAX_STACK_DEPTH` const generics or host recursion depth for recursive `MiniIR v2` calls).
* **Completeness of the translation validators:** an optimization or local plan outside the
  validators' rules may be rejected with `false`, which is fail-closed and safe.
* **WCET on any engine or hardware**, **semantic correctness of `rustc`'s frontend or
  `rustc_codegen_magnetite` MIR lowering**, or **certification credit**.

## Structure

Composes:
1. `validate_v2_wasm_pipeline_refines` (`Magnetite.Proofs.WasmV2Refinement`): Aeneas refinement
   of Rust `validate_v2_wasm_pipeline` to `validateIrOpt ∧ validateWasmV2`.
2. `validateIrOpt_sound` / `validateIrOpt_sound_trapped` (`Magnetite.Proofs.V2OptValidator`):
   Gate 1 forward bounded-fuel semantic simulation for returning and trapping runs.
3. `validateWasmV2_sound` / `validateWasmV2_sound_trapped` (`Magnetite.Proofs.WasmV2Validator`):
   Gate 2 direct-binary WebAssembly Core 1.0 semantic preservation from `decodeWasmV2Module`
   through `validateModule`, `instantiate emptyEnv`, and `invoke`.
4. `eval_v2_module_spec` / `eval_v2_module_trapped_spec` (`Magnetite.Proofs.V2EvalRefinement`):
   Aeneas refinement of Rust `magnetite_ir_v2::eval_v2_module` to `evalModuleV2`.
-/

namespace Magnetite.Proofs.WasmV2EndToEnd

open Aeneas Aeneas.Std Result
open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.WasmV2
open Magnetite.WasmV2.Binary
open Magnetite.WasmV2.Validate
open Magnetite.WasmV2.Semantics
open Magnetite.WasmV2.ValidatorSpec
open Magnetite.Proofs.V2OptValidator
open Magnetite.Proofs.WasmV2Validator
open Magnetite.Proofs.V2EvalRefinement
open Magnetite.Proofs.V2IrOptRefinement
open Magnetite.Proofs.WasmV2Refinement

/-! ### Helper Lemmas Lifting `orig` Entry Signature across Gate 1 (`validateIrOpt`) -/

private theorem paramTypesMatch_getElem? {f1 f2 : FunctionV2} {p1 p2 : List Nat}
    (h : paramTypesMatch f1 p1 f2 p2 = true) :
    p1.length = p2.length ∧
    ∀ (j a b : Nat), p1[j]? = some a → p2[j]? = some b →
      ∃ ty, f1.valueTypes[a]? = some ty ∧ f2.valueTypes[b]? = some ty := by
  unfold paramTypesMatch at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨hLen, hAll⟩
  refine ⟨hLen, fun j a b ha hb => ?_⟩
  have hj1 : j < p1.length := (List.getElem?_eq_some_iff.mp ha).1
  have hj2 : j < p2.length := by omega
  have hmem : (a, b) ∈ p1.zip p2 := by
    rw [List.mem_iff_getElem]
    refine ⟨j, by simp; omega, ?_⟩
    have h1 : p1[j] = a := by have := List.getElem?_eq_getElem hj1; rw [this] at ha; cases ha; rfl
    have h2 : p2[j] = b := by have := List.getElem?_eq_getElem hj2; rw [this] at hb; cases hb; rfl
    simp [h1, h2]
  have hp := hAll (a, b) hmem
  cases ht1 : f1.valueTypes[a]? with
  | none => rw [ht1] at hp; simp at hp
  | some t1 =>
      cases ht2 : f2.valueTypes[b]? with
      | none => rw [ht1, ht2] at hp; simp at hp
      | some t2 =>
          rw [ht1, ht2] at hp
          simp only [beq_iff_eq] at hp; subst hp
          exact ⟨t1, rfl, rfl⟩

private theorem encodeWasmArgs_eq_of_paramTypesMatch {f1 f2 : FunctionV2} {b1 b2 : BlockV2}
    (hb1 : f1.blocks[0]? = some b1) (hb2 : f2.blocks[0]? = some b2)
    (hPT : paramTypesMatch f1 b1.params f2 b2.params = true) (args : List UInt64) :
    encodeWasmArgs f1 args = encodeWasmArgs f2 args := by
  unfold encodeWasmArgs
  rw [hb1, hb2]
  have ⟨hLen, hGet⟩ := paramTypesMatch_getElem? hPT
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, List.zip, List.getElem?_zipWith]
  cases ha : args[j]? with
  | none => simp
  | some v =>
      cases hp1 : b1.params[j]? with
      | none =>
          have hj1 : b1.params.length ≤ j := List.getElem?_eq_none_iff.mp hp1
          have hp2 : b2.params[j]? = none := List.getElem?_eq_none (by omega)
          simp [hp2]
      | some p1 =>
          have hj1 : j < b1.params.length := (List.getElem?_eq_some_iff.mp hp1).1
          have hj2 : j < b2.params.length := by omega
          have hp2 : b2.params[j]? = some (b2.params[j]'hj2) := List.getElem?_eq_getElem hj2
          rcases hGet j p1 _ hp1 hp2 with ⟨ty, ht1, ht2⟩
          simp [hp2, ht1, ht2]

private theorem validateIrOpt_entry_sig {orig opt : ModuleV2} {cert : OptCert}
    (hIr : validateIrOpt orig opt cert = true) :
    orig.memSize = opt.memSize ∧
    orig.entryFunc = opt.entryFunc ∧
    ∃ fOrig b0Orig fOpt b0Opt,
      orig.functions[orig.entryFunc]? = some fOrig ∧
      fOrig.blocks[0]? = some b0Orig ∧
      opt.functions[opt.entryFunc]? = some fOpt ∧
      fOpt.blocks[0]? = some b0Opt ∧
      fOrig.retTy = fOpt.retTy ∧
      encodeWasmArgs fOrig = encodeWasmArgs fOpt := by
  unfold validateIrOpt at hIr
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hIr
  rcases hIr with ⟨⟨⟨⟨⟨⟨hOrigV, _⟩, hMem⟩, hEnt⟩, hFLen⟩, hCLen⟩, hFAll⟩
  unfold validateModuleV2 at hOrigV
  simp only [Bool.and_eq_true, List.all_eq_true] at hOrigV
  have hfiLt1 : orig.entryFunc < orig.functions.length := of_decide_eq_true hOrigV.1.2
  have hfOrig : orig.functions[orig.entryFunc]? = some (orig.functions[orig.entryFunc]'hfiLt1) :=
    List.getElem?_eq_getElem hfiLt1
  have hfiLt2 : orig.entryFunc < opt.functions.length := by omega
  have hfiLtC : orig.entryFunc < cert.funcs.length := by omega
  have hfOpt : opt.functions[opt.entryFunc]? = some (opt.functions[orig.entryFunc]'hfiLt2) := by
    rw [← hEnt]; exact List.getElem?_eq_getElem hfiLt2
  have hmemF : ((orig.functions[orig.entryFunc]'hfiLt1, opt.functions[orig.entryFunc]'hfiLt2),
      cert.funcs[orig.entryFunc]'hfiLtC) ∈ (orig.functions.zip opt.functions).zip cert.funcs := by
    rw [List.mem_iff_getElem]
    exact ⟨orig.entryFunc, by simp; omega, by simp⟩
  have hfP := hFAll _ hmemF
  dsimp only at hfP
  rcases hfP with ⟨⟨⟨⟨⟨⟨_, hRet⟩, hBLen⟩, hOrigNE⟩, _⟩, hEntryOk⟩, hBAll⟩
  have hb0Lt1 : 0 < (orig.functions[orig.entryFunc]'hfiLt1).blocks.length := by
    cases hbl : (orig.functions[orig.entryFunc]'hfiLt1).blocks with
    | nil => simp [hbl] at hOrigNE
    | cons _ _ => simp
  have hb0Orig : (orig.functions[orig.entryFunc]'hfiLt1).blocks[0]? =
      some ((orig.functions[orig.entryFunc]'hfiLt1).blocks[0]'hb0Lt1) :=
    List.getElem?_eq_getElem hb0Lt1
  cases hfc : (cert.funcs[orig.entryFunc]'hfiLtC).blocks with
  | nil => rw [hfc] at hBLen; simp only [List.length_nil] at hBLen; omega
  | cons r0 rs =>
      rw [hfc] at hEntryOk hBAll
      simp only [List.getElem?_cons_zero] at hEntryOk
      cases r0 with
      | dead => simp [isEntryRuleOk] at hEntryOk
      | foldedTrampoline => simp [isEntryRuleOk] at hEntryOk
      | live ob h1 h2 =>
          simp only [isEntryRuleOk, beq_iff_eq] at hEntryOk
          subst hEntryOk
          unfold validateOptBlocksAt at hBAll
          simp only [Bool.and_eq_true] at hBAll
          have hr0 := hBAll.1
          unfold validateOptBlockRule at hr0
          dsimp only at hr0
          rw [hb0Orig] at hr0
          dsimp only at hr0
          unfold validateOptLiveBlock at hr0
          cases hb0Opt : (opt.functions[orig.entryFunc]'hfiLt2).blocks[0]? with
          | none => rw [hb0Opt] at hr0; simp at hr0
          | some b0Opt =>
              rw [hb0Opt] at hr0; dsimp only at hr0
              have hPT : paramTypesMatch (orig.functions[orig.entryFunc]'hfiLt1)
                  ((orig.functions[orig.entryFunc]'hfiLt1).blocks[0]'hb0Lt1).params
                  (opt.functions[orig.entryFunc]'hfiLt2) b0Opt.params = true := by
                cases hpt : paramTypesMatch (orig.functions[orig.entryFunc]'hfiLt1)
                    ((orig.functions[orig.entryFunc]'hfiLt1).blocks[0]'hb0Lt1).params
                    (opt.functions[orig.entryFunc]'hfiLt2) b0Opt.params with
                | true => rfl
                | false => simp [hpt] at hr0
              refine ⟨hMem, hEnt, orig.functions[orig.entryFunc]'hfiLt1,
                (orig.functions[orig.entryFunc]'hfiLt1).blocks[0]'hb0Lt1,
                opt.functions[orig.entryFunc]'hfiLt2, b0Opt,
                hfOrig, hb0Orig, hfOpt, hb0Opt, hRet, ?_⟩
              funext args
              exact encodeWasmArgs_eq_of_paramTypesMatch hb0Orig hb0Opt hPT args

/-! ### Standalone Concrete Artifact Predicates -/

/--
Standalone correctness predicate for a concrete emitted WebAssembly Core 1.0 `.wasm` binary
`wasmBytes` implementing the entry function of `MiniIR v2` module `orig`.

Neither the untrusted optimized IR `opt` nor the local-allocation `plan` appears in this
statement.
-/
def WasmV2BytesCorrect (orig : ModuleV2) (wasmBytes : List UInt8) : Prop :=
  ∃ wasmMod,
    decodeWasmV2Module wasmBytes = some wasmMod ∧
    validateModule wasmMod = true ∧
    ∀ (args : List UInt64) (initMem finalMem : List UInt8) (irFuel : Nat) (retVal : UInt64),
      evalModuleV2 orig orig.entryFunc args initMem irFuel = .ok (retVal, finalMem) →
      ∃ inst fOrig wasmFuel stats,
        orig.functions[orig.entryFunc]? = some fOrig ∧
        instantiate emptyEnv wasmMod (padMem orig.memSize initMem) = some inst ∧
        invoke inst mainExportName (encodeWasmArgs fOrig args) wasmFuel =
          .ok (encodeWasmVal fOrig.retTy retVal)
              (if orig.memSize == 0 then none else some (padMem orig.memSize finalMem))
              stats ∧
        stats.effects = []

/--
Standalone trap-preservation predicate for a concrete emitted WebAssembly Core 1.0 `.wasm` binary
`wasmBytes` implementing the entry function of `MiniIR v2` module `orig`.
-/
def WasmV2BytesTrapped (orig : ModuleV2) (wasmBytes : List UInt8) : Prop :=
  ∃ wasmMod,
    decodeWasmV2Module wasmBytes = some wasmMod ∧
    validateModule wasmMod = true ∧
    ∀ (args : List UInt64) (initMem : List UInt8) (irFuel : Nat),
      evalModuleV2 orig orig.entryFunc args initMem irFuel = .error .trapped →
      ∃ inst fOrig wasmFuel,
        orig.functions[orig.entryFunc]? = some fOrig ∧
        instantiate emptyEnv wasmMod (padMem orig.memSize initMem) = some inst ∧
        invoke inst mainExportName (encodeWasmArgs fOrig args) wasmFuel = .trap .unreachable

private theorem validate_pair_bytes_correct
    (orig opt : ModuleV2) (cert : OptCert) (plan : WasmV2Plan) (wasmBytes : List UInt8)
    (hmem : orig.memSize ≤ 4294967296)
    (hIr : validateIrOpt orig opt cert = true)
    (hWasm : validateWasmV2 opt plan wasmBytes = true) :
    WasmV2BytesCorrect orig wasmBytes := by
  rcases validateIrOpt_entry_sig hIr with
    ⟨hMemEq, hEntEq, fOrig, b0Orig, fOpt, b0Opt, hfOrig, _, hfOpt, _, hRetEq, hArgsEq⟩
  have hmemOpt : opt.memSize ≤ 4294967296 := by rw [← hMemEq]; exact hmem
  rcases validateWasmV2_valid_module opt plan wasmBytes hmemOpt hWasm with ⟨wasmMod, hDec, hVal⟩
  refine ⟨wasmMod, hDec, hVal, ?_⟩
  intro args initMem finalMem irFuel retVal hEval
  have hEvalOpt : evalModuleV2 opt opt.entryFunc args initMem irFuel = .ok (retVal, finalMem) := by
    rw [← hEntEq]; exact validateIrOpt_sound _ _ _ hIr orig.entryFunc args initMem irFuel hEval
  rcases validateWasmV2_sound opt plan wasmBytes args initMem finalMem irFuel retVal hmemOpt hWasm hEvalOpt with
    ⟨wasmMod', inst, fOpt', wasmFuel, stats, hDec', _, hfOpt', hInst, hInv, hEff⟩
  have hModEq : wasmMod' = wasmMod := by rw [hDec] at hDec'; cases hDec'; rfl
  subst hModEq
  have hfEq : fOpt' = fOpt := by rw [hfOpt] at hfOpt'; cases hfOpt'; rfl
  subst hfEq
  refine ⟨inst, fOrig, wasmFuel, stats, hfOrig, ?_, ?_, hEff⟩
  · rw [hMemEq]; exact hInst
  · rw [hArgsEq, hRetEq, hMemEq]; exact hInv

private theorem validate_pair_bytes_trapped
    (orig opt : ModuleV2) (cert : OptCert) (plan : WasmV2Plan) (wasmBytes : List UInt8)
    (hmem : orig.memSize ≤ 4294967296)
    (hIr : validateIrOpt orig opt cert = true)
    (hWasm : validateWasmV2 opt plan wasmBytes = true) :
    WasmV2BytesTrapped orig wasmBytes := by
  rcases validateIrOpt_entry_sig hIr with
    ⟨hMemEq, hEntEq, fOrig, b0Orig, fOpt, b0Opt, hfOrig, _, hfOpt, _, _, hArgsEq⟩
  have hmemOpt : opt.memSize ≤ 4294967296 := by rw [← hMemEq]; exact hmem
  rcases validateWasmV2_valid_module opt plan wasmBytes hmemOpt hWasm with ⟨wasmMod, hDec, hVal⟩
  refine ⟨wasmMod, hDec, hVal, ?_⟩
  intro args initMem irFuel hEval
  have hEvalOpt : evalModuleV2 opt opt.entryFunc args initMem irFuel = .error .trapped := by
    rw [← hEntEq]; exact validateIrOpt_sound_trapped _ _ _ hIr orig.entryFunc args initMem irFuel hEval
  rcases validateWasmV2_sound_trapped opt plan wasmBytes args initMem irFuel hmemOpt hWasm hEvalOpt with
    ⟨wasmMod', inst, fOpt', wasmFuel, hDec', _, hfOpt', hInst, hInv⟩
  have hModEq : wasmMod' = wasmMod := by rw [hDec] at hDec'; cases hDec'; rfl
  subst hModEq
  have hfEq : fOpt' = fOpt := by rw [hfOpt] at hfOpt'; cases hfOpt'; rfl
  subst hfEq
  refine ⟨inst, fOrig, wasmFuel, hfOrig, ?_, ?_⟩
  · rw [hMemEq]; exact hInst
  · rw [hArgsEq]; exact hInv

/-! ### Top-Level End-to-End Theorems on the Extracted Rust Pipeline -/

/--
**End-to-End Correctness of the Extracted Rust Two-Gate WebAssembly Core 1.0 Pipeline.**

Whenever the Charon+Aeneas-extracted Rust validator `magnetite_v2_validator::validate_v2_wasm_pipeline`
accepts `(orig, opt, cert, plan, wasmBytes)`, the exact raw `.wasm` byte vector `wasmBytes`:
1. Decodes cleanly under the strict Core 1.0 MVP binary grammar (`decodeWasmV2Module`);
2. Validates under the declared pure MVP profile (`validateModule`);
3. Instantiates deterministically in the empty environment (`instantiate emptyEnv`); and
4. For every returning execution of `evalModuleV2 (liftModuleV2 orig) orig.entryFunc`, invokes
   `"main"` to the exact matching return value and padded linear memory with zero external effects.
-/
theorem rust_v2_wasm_pipeline_bytes_correct
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RWPlan) (wasmBytes : Slice Std.U8)
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_wasm_pipeline
      orig opt cert plan wasmBytes = ok true) :
    WasmV2BytesCorrect (liftModuleV2 orig) (bytesToList wasmBytes.val) := by
  have ⟨hIr, hWasm⟩ := validate_v2_wasm_pipeline_refines orig opt cert plan wasmBytes hPipe
  exact validate_pair_bytes_correct (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert)
    (liftWasmV2Plan plan) (bytesToList wasmBytes.val)
    (Nat.le_of_lt orig.mem_size.hBounds) hIr hWasm

/--
**End-to-End Trap Preservation for the Extracted Rust Two-Gate WebAssembly Core 1.0 Pipeline.**

Whenever `magnetite_v2_validator::validate_v2_wasm_pipeline` accepts `(orig, opt, cert, plan, wasmBytes)`
and `evalModuleV2 (liftModuleV2 orig) orig.entryFunc` returns `.error .trapped`, the raw `.wasm`
bytes decode, validate, instantiate, and trap cleanly with `.trap .unreachable`.
-/
theorem rust_v2_wasm_pipeline_bytes_trapped
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RWPlan) (wasmBytes : Slice Std.U8)
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_wasm_pipeline
      orig opt cert plan wasmBytes = ok true) :
    WasmV2BytesTrapped (liftModuleV2 orig) (bytesToList wasmBytes.val) := by
  have ⟨hIr, hWasm⟩ := validate_v2_wasm_pipeline_refines orig opt cert plan wasmBytes hPipe
  exact validate_pair_bytes_trapped (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert)
    (liftWasmV2Plan plan) (bytesToList wasmBytes.val)
    (Nat.le_of_lt orig.mem_size.hBounds) hIr hWasm

/--
**End-to-End Agreement Between Rust `eval_v2_module` and Verified WebAssembly Core 1.0 Bytes.**
-/
theorem rust_v2_wasm_pipeline_bytes_correct_of_rust_eval
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RWPlan) (wasmBytes : Slice Std.U8)
    (args : Slice Std.U64) (initMem : Slice Std.U8) (fuel : Std.U32)
    (out : magnetite_ir_v2.EvalOutcomeV2)
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_wasm_pipeline
      orig opt cert plan wasmBytes = ok true)
    (hRustEval : magnetite_ir_v2.eval_v2_module orig orig.entry_func args initMem fuel = ok (.Ok out)) :
    ∃ wasmMod inst fOrig wasmFuel stats,
      decodeWasmV2Module (bytesToList wasmBytes.val) = some wasmMod ∧
      validateModule wasmMod = true ∧
      (liftModuleV2 orig).functions[orig.entry_func.val]? = some fOrig ∧
      instantiate emptyEnv wasmMod (padMem orig.mem_size.val (bytesToList initMem.val)) = some inst ∧
      invoke inst mainExportName (encodeWasmArgs fOrig (u64sToList args.val)) wasmFuel =
        .ok (encodeWasmVal fOrig.retTy (u64ToUInt64 out.value))
            (if orig.mem_size.val == 0 then none else some (padMem orig.mem_size.val (bytesToList out.mem.val)))
            stats ∧
      stats.effects = [] := by
  rcases rust_v2_wasm_pipeline_bytes_correct orig opt cert plan wasmBytes hPipe with
    ⟨wasmMod, hDec, hVal, hRun⟩
  have hEval := eval_v2_module_spec orig orig.entry_func args initMem fuel out hRustEval
  rcases hRun (u64sToList args.val) (bytesToList initMem.val) (bytesToList out.mem.val) fuel.val
      (u64ToUInt64 out.value) hEval with
    ⟨inst, fOrig, wasmFuel, stats, hfOrig, hInst, hInv, hEff⟩
  exact ⟨wasmMod, inst, fOrig, wasmFuel, stats, hDec, hVal, hfOrig, hInst, hInv, hEff⟩

/--
**End-to-End Trap Agreement Between Rust `eval_v2_module` and Verified WebAssembly Core 1.0 Bytes.**
-/
theorem rust_v2_wasm_pipeline_bytes_trapped_of_rust_eval
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RWPlan) (wasmBytes : Slice Std.U8)
    (args : Slice Std.U64) (initMem : Slice Std.U8) (fuel : Std.U32)
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_wasm_pipeline
      orig opt cert plan wasmBytes = ok true)
    (hRustEval : magnetite_ir_v2.eval_v2_module orig orig.entry_func args initMem fuel = ok (.Err .Trapped)) :
    ∃ wasmMod inst fOrig wasmFuel,
      decodeWasmV2Module (bytesToList wasmBytes.val) = some wasmMod ∧
      validateModule wasmMod = true ∧
      (liftModuleV2 orig).functions[orig.entry_func.val]? = some fOrig ∧
      instantiate emptyEnv wasmMod (padMem orig.mem_size.val (bytesToList initMem.val)) = some inst ∧
      invoke inst mainExportName (encodeWasmArgs fOrig (u64sToList args.val)) wasmFuel =
        .trap .unreachable := by
  rcases rust_v2_wasm_pipeline_bytes_trapped orig opt cert plan wasmBytes hPipe with
    ⟨wasmMod, hDec, hVal, hRun⟩
  have hEval := eval_v2_module_trapped_spec orig orig.entry_func args initMem fuel hRustEval
  rcases hRun (u64sToList args.val) (bytesToList initMem.val) fuel.val hEval with
    ⟨inst, fOrig, wasmFuel, hfOrig, hInst, hInv⟩
  exact ⟨wasmMod, inst, fOrig, wasmFuel, hDec, hVal, hfOrig, hInst, hInv⟩

/-! ### Per-Output Concrete Artifact Certificate Theorems -/

/--
**Per-Output Concrete Artifact Certificate Theorem (`v2_wasm_concrete_artifact_correct`).**

Instantiated by generated Lean certificates (`magnetite-cli compile-wasm-v2 ... --emit-cert`)
purely via Lean kernel reduction (`rfl`) on `validateIrOpt` and `validateWasmV2`. Because both
translation validators execute directly inside the Lean 4 kernel (and are rechecked by `lean4lean`),
the untrusted optimizer, Rust validator binary, and Charon/Aeneas drop out of the per-artifact
proof (trusting `cert_wasm_v2.rs` to faithfully print the Rust `ModuleV2` and `.wasm` bytes as
Lean terms).
-/
theorem v2_wasm_concrete_artifact_correct
    (orig opt : ModuleV2) (cert : OptCert) (plan : WasmV2Plan) (wasmBytes : List UInt8)
    (hIr : validateIrOpt orig opt cert = true)
    (hWasm : validateWasmV2 opt plan wasmBytes = true)
    (hmem : orig.memSize ≤ 4294967296 := by decide) :
    WasmV2BytesCorrect orig wasmBytes :=
  validate_pair_bytes_correct orig opt cert plan wasmBytes hmem hIr hWasm

/--
**Per-Output Concrete Artifact Trap Certificate Theorem (`v2_wasm_concrete_artifact_trapped`).**
-/
theorem v2_wasm_concrete_artifact_trapped
    (orig opt : ModuleV2) (cert : OptCert) (plan : WasmV2Plan) (wasmBytes : List UInt8)
    (hIr : validateIrOpt orig opt cert = true)
    (hWasm : validateWasmV2 opt plan wasmBytes = true)
    (hmem : orig.memSize ≤ 4294967296 := by decide) :
    WasmV2BytesTrapped orig wasmBytes :=
  validate_pair_bytes_trapped orig opt cert plan wasmBytes hmem hIr hWasm

end Magnetite.Proofs.WasmV2EndToEnd
