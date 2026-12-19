import Magnetite.Proofs.V2OptValidator
import Magnetite.Proofs.AArch64V2Validator
import Magnetite.Proofs.V2EvalRefinement
import Magnetite.Proofs.V2IrOptRefinement
import Magnetite.Proofs.AArch64V2Refinement

/-!
# End-to-End Verification Theorems for the MiniIR v2 Two-Gate Translation-Validation AArch64 Pipeline

## Architecture & Trust Boundary (What is proved, what is assumed, and what is NOT claimed)

Magnetite's v2 AArch64 (`A64`) compiler pipeline separates **untrusted optimization & code
generation** from **formally verified translation validation**:

* **Untrusted (outside the TCB):**
  - `crates/magnetite-v2-opt`: constant folding, algebraic & CSE peephole simplification, dead-code
    and dead-block elimination, jump threading / trampoline folding, block renumbering, linear-scan
    register allocation, and AArch64 (`A64`) instruction emission. Any bug in these passes (or in the
    emitted Gate 1 witness `OptCert` or Gate 2 plan `AArch64Plan`) can only cause Gate 1 or Gate 2
    to reject the output; it can NEVER produce an accepted AArch64 binary that disagrees with `orig`.
  - `crates/rustc_codegen_magnetite` (MIR → MiniIR v2 frontend) and external frontends emitting
    versioned `.mni2` wire modules: translate source programs into `MiniIR v2`. Frontend lowering
    is outside these Lean theorems; the theorems begin at `orig : MiniIR v2` (or its Rust
    `eval_v2_module` result / verified `decode_module_v2` wire module) and end at the exact raw
    AArch64 `.text` machine-code bytes.
* **Verified (inside the TCB, proved in Lean 4 on the Aeneas extraction):**
  - Binary MiniIR v2 interchange codec (`magnetite_ir_v2::codec::{encode_module_v2, decode_module_v2}`):
    Rust `#![no_std]` `#![forbid(unsafe_code)]` versioned binary codec (`MINI_IR_V2_VERSION = 2`,
    fail-closed on unknown version or unknown `feature_flags` outside `{0, MINI_IR_V2_FEATURE_TRAP}`),
    proved round-trip exact and fail-closed on the Aeneas extraction (`Magnetite.Proofs.V2CodecRoundTrip` +
    `Magnetite.Proofs.V2CodecRefinement`).
  - Gate 1 (`magnetite_v2_validator::ir_opt::validate_ir_opt`): Rust `#![no_std]`
    `#![forbid(unsafe_code)]` witness-driven CFG + symbolic IR equivalence validator taking an
    untrusted `OptCert` witness and proving forward bounded-fuel semantic simulation for both
    returning executions (`orig = .ok` at `fuel` implies `opt = .ok` at `fuel`) and explicit traps
    (`orig = .error .trapped` implies `opt = .error .trapped`, with `.trap` requiring empty edge
    hops), exact peak call-stack preservation (`evalFuncV2Peak`, including trapped callees), and
    dead-block unreachability (`Magnetite.Proofs.V2IrOptRefinement` + `Magnetite.Proofs.V2OptValidator`).
  - Gate 2 (`magnetite_v2_validator::aarch64_val::validate_aarch64_v2`): Rust `#![no_std]`
    `#![forbid(unsafe_code)]` direct-binary AArch64 (`A64`) `.text` register-allocation,
    prologue/epilogue, edge-move, and symbolic machine-execution validator
    (`Magnetite.Proofs.AArch64V2EncodeRoundTrip` + `Magnetite.Proofs.AArch64V2Lowering` +
    `Magnetite.Proofs.AArch64V2Validator` + `Magnetite.Proofs.AArch64V2Refinement`). Explicit
    `TermV2.trap` blocks lower inline to `b .` (`0x14000000`) after executing block effects (no
    epilogue) and are proved to spin cleanly at a trap PC inside `[basePc, basePc + codeBytes.length)`.
  - Composed entry point (`magnetite_v2_validator::validate_v2_aarch64_pipeline`): runs Gate 1 then
    Gate 2 on `(orig, opt, cert, plan, code_bytes)`.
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
  `false`. Within the Aeneas model, `validate_v2_aarch64_pipeline` returning `ok true` guarantees
  no panic occurred along that execution.
* **Specifications.** `Magnetite.MiniIRv2.Spec` and `Magnetite.AArch64.{Syntax,Encode,Semantics}`
  are hand-written models of MiniIR v2 (CFG/SSA with block parameters, `u8..u64`/`i8..i64`,
  wrapping integer arithmetic, multi-function calls, loops, and bounded byte-addressed linear
  memory) and the Armv8-A A64 base integer subset (64-bit registers `x0..x30` with `x31` as `xzr`/`sp`
  and platform register `x18` excluded, `x28` pinned as callee-saved `memBase`, 4-byte aligned
  little-endian instruction words, unified von Neumann 64-bit byte-addressed little-endian memory
  where instruction fetch, stack accesses, and linear memory loads/stores share `st.mem`). Only the
  modeled A64 base integer instructions are included (no FP/SIMD, atomics, system registers,
  exceptions, interrupts, or MMIO).
* **Preconditions on runtime memory layout & call-stack budget.** Execution theorems explicitly
  require:
  1. Code bytes loaded at 4-byte aligned `basePc` (`basePc + codeBytes.length ≤ 2^64`);
  2. Linear memory (when `orig.memSize > 0`) loaded at 8-byte aligned `memBase`
     (`memBase + orig.memSize ≤ 2^64`), passed in `x0`, disjoint from code and stack;
  3. 16-byte aligned initial `sp` with disjoint stack `[sp0 - stackBudget, sp0)` covering the
     exact peak active call-stack bytes
     `evalFuncV2Peak (planFrameWeightA64 (liftAArch64Plan plan)) (liftModuleV2 orig) fi args initMem fuel ≤ stackBudget`
     (in particular, the target-independent call-depth bound
     `evalModuleV2CallDepth (liftModuleV2 orig) fi args initMem fuel * 2048 ≤ stackBudget`
     always suffices, provided as `rust_v2_aarch64_pipeline_bytes_correct_of_call_depth`).
     For any non-recursive (acyclic) call graph, `staticPeakStack (planFrameWeightA64 ...) orig fi = some peakBytes`
     yields an exact static byte bound (`rust_v2_aarch64_pipeline_bytes_correct_of_static_peak`);
  4. 4-byte aligned `x30` (`lr`) lying outside `[basePc, basePc + codeBytes.length)`;
  5. Entry arguments properly masked to their declared `IntTy` bit widths and placed in AAPCS64
     64-bit argument registers (`x0..x7` when `memSize = 0`, `x1..x7` when `memSize > 0`).
* **Proof checking.** The Lean 4 kernel is sound. `lean4lean` independently rechecks all
  `Magnetite.*` modules; the Aeneas library, Mathlib, and Lean core are taken from `.olean` files.
  `AxiomAudit.lean` verifies that every theorem depends only on the standard Lean axioms
  `[propext, Classical.choice, Quot.sound]` (no `sorry`, no `admit`, no `bv_decide`, no
  `Lean.ofReduceBool` / `Lean.trustCompiler`).
* **Build, certificates & deployment.** `rustc`, LLVM, the linker, startup code, loaders,
  emulators, and physical hardware are outside the theorem. For per-output Lean certificates emitted
  by `magnetite-cli` (`crates/magnetite-cli/src/cert_aarch64_v2.rs`), the Lean 4 kernel and
  `lean4lean` directly verify `validateIrOpt`, `validateAArch64V2`, and the static peak-stack
  check on the rendered Lean terms `certOrigModule` and `certArtifactBytes`, while trusting that
  `cert_aarch64_v2.rs` faithfully rendered the Rust `ModuleV2` AST and raw `.bin` bytes into those
  Lean terms. The theorem targets only the exact unmodified raw `.text` byte slice `codeBytes`;
  any unverified post-processing invalidates the guarantee unless the final bytes are re-validated.

Not claimed:
* **Behavior when MiniIR v2 evaluation returns a non-trap `.error`:** explicit `.error .trapped`
  (`TermV2.trap`, such as lowered Rust `Assert` failures) IS proved to spin cleanly forever at an
  inline `b .` (`0x14000000`) trap PC inside `.text` without returning to `lr`
  (`rust_v2_aarch64_pipeline_bytes_trapped`, `rust_v2_aarch64_pipeline_bytes_trapped_of_rust_eval`,
  `v2_aarch64_concrete_artifact_trapped`). For non-trap `.error` cases — out-of-bounds or
  misaligned linear memory access, invalid module, arity mismatch, or insufficient evaluation fuel —
  the theorems impose no guarantee on machine behavior.
* **Termination beyond the fuel bound, WCET, microarchitecture (caches/pipelines/I-D coherence),
  and formal certification credit.**
-/

namespace Magnetite.Proofs.AArch64V2EndToEnd

open Aeneas Aeneas.Std Result
open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.AArch64
open Magnetite.AArch64.Encode
open Magnetite.AArch64.Semantics
open Magnetite.AArch64.V2ValidatorSpec
open Magnetite.Proofs.V2OptValidator
open Magnetite.Proofs.AArch64V2Validator
open Magnetite.Proofs.V2EvalRefinement
open Magnetite.Proofs.V2IrOptRefinement
open Magnetite.Proofs.AArch64V2Refinement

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

private theorem validateIrOpt_func_sig {orig opt : ModuleV2} {cert : OptCert}
    (hIr : validateIrOpt orig opt cert = true) {fi : Nat} {fOrig : FunctionV2} {b0Orig : BlockV2}
    (hfOrig : orig.functions[fi]? = some fOrig)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig) :
    orig.memSize = opt.memSize ∧
    ∃ fOpt b0Opt,
      opt.functions[fi]? = some fOpt ∧
      fOpt.blocks[0]? = some b0Opt ∧
      fOrig.retTy = fOpt.retTy ∧
      paramTypesMatch fOrig b0Orig.params fOpt b0Opt.params = true := by
  unfold validateIrOpt at hIr
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hIr
  rcases hIr with ⟨⟨⟨⟨⟨⟨_, _⟩, hMem⟩, _⟩, hFLen⟩, hCLen⟩, hFAll⟩
  have hfiLt1 : fi < orig.functions.length := (List.getElem?_eq_some_iff.mp hfOrig).1
  have hfiLt2 : fi < opt.functions.length := by omega
  have hfiLtC : fi < cert.funcs.length := by omega
  have hfOpt : opt.functions[fi]? = some (opt.functions[fi]'hfiLt2) := List.getElem?_eq_getElem hfiLt2
  have hmemF : ((fOrig, opt.functions[fi]'hfiLt2), cert.funcs[fi]'hfiLtC) ∈
      (orig.functions.zip opt.functions).zip cert.funcs := by
    rw [List.mem_iff_getElem]
    refine ⟨fi, by simp; omega, ?_⟩
    have h1 : orig.functions[fi] = fOrig := by
      have := List.getElem?_eq_getElem hfiLt1; rw [this] at hfOrig; cases hfOrig; rfl
    simp [h1]
  have hfP := hFAll _ hmemF
  dsimp only at hfP
  rcases hfP with ⟨⟨⟨⟨⟨⟨_, hRet⟩, hBLen⟩, _⟩, _⟩, hEntryOk⟩, hBAll⟩
  have hb0Lt1 : 0 < fOrig.blocks.length := (List.getElem?_eq_some_iff.mp hb0Orig).1
  cases hfc : (cert.funcs[fi]'hfiLtC).blocks with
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
          cases hb0Opt : (opt.functions[fi]'hfiLt2).blocks[0]? with
          | none => rw [hb0Opt] at hr0; simp at hr0
          | some b0Opt =>
              rw [hb0Opt] at hr0; dsimp only at hr0
              have hPT : paramTypesMatch fOrig b0Orig.params (opt.functions[fi]'hfiLt2) b0Opt.params = true := by
                cases hpt : paramTypesMatch fOrig b0Orig.params (opt.functions[fi]'hfiLt2) b0Opt.params with
                | true => rfl
                | false => simp [hpt] at hr0
              exact ⟨hMem, opt.functions[fi]'hfiLt2, b0Opt, hfOpt, hb0Opt, hRet, hPT⟩

private theorem validatePlanFuncsA64Aux_frameBytes_le
    {m : ModuleV2} {plan : AArch64Plan} {prog : List A64Instr} :
    ∀ {k start idx : Nat} {fplan : AArch64FuncPlan},
      validatePlanFuncsA64Aux m plan prog k start = true →
      start ≤ idx → idx < start + k →
      plan.funcs[idx]? = some fplan →
      fplan.frameBytes ≤ 2048
  | 0, _, _, _, _, hle, hlt, _ => by omega
  | k + 1, start, idx, fplan, h, hle, hlt, hfp => by
      unfold validatePlanFuncsA64Aux at h
      cases hfs : m.functions[start]? with
      | none => simp [hfs] at h
      | some f0 =>
          cases hps : plan.funcs[start]? with
          | none => simp [hfs, hps] at h
          | some fp0 =>
              simp only [hfs, hps, Bool.and_eq_true] at h
              by_cases heq : idx = start
              · subst heq
                rw [hps] at hfp; cases hfp
                have hpro := h.1.1
                unfold validateFuncPrologue at hpro
                by_cases hfb : fplan.frameBytes ≤ 2048
                · exact hfb
                · have hgt : (decide (fplan.frameBytes < 16) || decide (fplan.frameBytes > 2048) || fplan.frameBytes % 16 != 0) = true := by
                    simp [Nat.lt_of_not_ge hfb]
                  rw [ite_eq_left hgt] at hpro
                  cases hpro
              · exact validatePlanFuncsA64Aux_frameBytes_le h.2 (by omega) (by omega) hfp

/-- Every function accepted by Gate 2 (`validateAArch64V2`) has `frameBytes ≤ 2048`, so active
    call-stack bytes never exceed `evalModuleV2CallDepth * 2048`. -/
theorem validateAArch64V2_peakStack_le_callDepth
    {m : ModuleV2} {plan : AArch64Plan} {codeBytes : List UInt8}
    (hVal : validateAArch64V2 m plan codeBytes = true)
    (fi : Nat) (args : List UInt64) (initMem : List UInt8) (fuel : Nat) :
    evalFuncV2Peak (planFrameWeightA64 plan) m fi args initMem fuel ≤
      evalModuleV2CallDepth m fi args initMem fuel * 2048 := by
  apply evalFuncV2Peak_le_callDepth_mul
  intro idx hIdxLt
  unfold planFrameWeightA64
  cases hfp : plan.funcs[idx]? with
  | none => exact Nat.zero_le 2048
  | some fplan =>
      dsimp only
      unfold validateAArch64V2 at hVal
      split at hVal; · cases hVal
      split at hVal
      · cases hVal
      · rename_i hLenOk
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, not_not, not_le] at hLenOk
        split at hVal; · cases hVal
        cases hdec : decodeA64Bytes codeBytes with
        | none => simp [hdec] at hVal
        | some prog =>
            simp only [hdec] at hVal
            exact validatePlanFuncsA64Aux_frameBytes_le hVal (Nat.zero_le idx) (by omega) hfp

private theorem argsMask_of_paramTypesMatch
    {fOrig fOpt : FunctionV2} {b0Orig b0Opt : BlockV2}
    {args : List UInt64}
    (hPT : paramTypesMatch fOrig b0Orig.params fOpt b0Opt.params = true)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v) :
    ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Opt.params[j]? = some p → args[j]? = some v → fOpt.valueTypes[p]? = some ty → maskVal ty v = v := by
  have ⟨hPLenEq, hPTGet⟩ := paramTypesMatch_getElem? hPT
  intro j p v ty hpOpt hv htyOpt
  have hjLt : j < b0Orig.params.length := by
    have := (List.getElem?_eq_some_iff.mp hpOpt).1; omega
  have hpOrig : b0Orig.params[j]? = some (b0Orig.params[j]'hjLt) := List.getElem?_eq_getElem hjLt
  rcases hPTGet j _ p hpOrig hpOpt with ⟨ty', htyOrig, htyOpt'⟩
  rw [htyOpt] at htyOpt'; cases htyOpt'
  exact hArgsMask j _ v ty hpOrig hv htyOrig

/--
**End-to-End Correctness of the Extracted Rust Two-Gate AArch64 Pipeline (`rust_v2_aarch64_pipeline_bytes_correct`).**

Whenever the Charon+Aeneas-extracted Rust entry point
`magnetite_v2_validator::validate_v2_aarch64_pipeline` accepts `(orig, opt, cert, plan, codeBytes)`
and returns `ok true`, executing those exact raw AArch64 `.text` bytes under unified von Neumann
64-bit memory semantics preserves `orig` for every admitted input.
-/
theorem rust_v2_aarch64_pipeline_bytes_correct
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RA64Plan) (codeBytes : Slice Std.U8)
    {fi : Nat} {fOrig : FunctionV2} {fplan : AArch64FuncPlan} {b0Orig : BlockV2}
    {args : List UInt64} {initMem finalMem : List UInt8} {retVal : UInt64} {fuel : Nat}
    {basePc memBase : UInt64} {st0 : MachineState} {stackBudget : Nat}
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_aarch64_pipeline orig opt cert plan codeBytes = ok true)
    (hfOrig : (liftModuleV2 orig).functions[fi]? = some fOrig)
    (hfp : (liftAArch64Plan plan).funcs[fi]? = some fplan)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v)
    (hEval : evalModuleV2 (liftModuleV2 orig) fi args initMem fuel = .ok (retVal, finalMem))
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + (bytesToList codeBytes.val).length ≤ 2 ^ 64)
    (hMemAlign : memBase.toNat % 8 = 0)
    (hMemBound : memBase.toNat + (liftModuleV2 orig).memSize ≤ 2 ^ 64)
    (hCodeMem : MemDisjoint64 basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize))
    (hCode : CodeLoaded st0.mem basePc (bytesToList codeBytes.val))
    (hLin : LinearMemLoaded st0.mem memBase initMem)
    (hPc0 : st0.pc = basePc + UInt64.ofNat (fplan.entryIdx * 4))
    (hSpAlign : st0.sp.toNat % 16 = 0)
    (hLrAlign : (readRegZr st0 regLr).toNat % 4 = 0)
    (hLrOut : (readRegZr st0 regLr).toNat < basePc.toNat ∨
      basePc.toNat + (bytesToList codeBytes.val).length ≤ (readRegZr st0 regLr).toNat)
    (hBudgetLe : stackBudget ≤ st0.sp.toNat)
    (hBudgetPeak : evalFuncV2Peak (planFrameWeightA64 (liftAArch64Plan plan)) (liftModuleV2 orig) fi args initMem fuel ≤ stackBudget)
    (hCodeStack : MemDisjoint64 basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hMemStack : MemDisjoint64 memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hX0 : (liftModuleV2 orig).memSize > 0 → readRegZr st0 regX0 = memBase)
    (hArgs : ∀ (k : Nat) (v : UInt64), args[k]? = some v →
      readRegZr st0 ((if (liftModuleV2 orig).memSize > 0 then regX1 else regX0) + k) = v) :
    ∃ (steps : Nat) (stFinal : MachineState),
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified (readRegZr st0 regLr) stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = readRegZr st0 regLr ∧
      stFinal.sp = st0.sp ∧
      (∀ r, isCalleeSavedRegA64 r = true → readRegZr stFinal r = readRegZr st0 r) ∧
      readRegZr stFinal regFp = readRegZr st0 regFp ∧
      readRegZr stFinal regX0 = retVal ∧
      CodeLoaded stFinal.mem basePc (bytesToList codeBytes.val) ∧
      LinearMemLoaded stFinal.mem memBase finalMem ∧
      MemEqOutside2 stFinal.mem st0.mem
        (st0.sp.toNat - stackBudget) st0.sp.toNat
        memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize) := by
  have ⟨hIr, hA64⟩ := validate_v2_aarch64_pipeline_refines orig opt cert plan codeBytes hPipe
  have hEvalOpt : evalModuleV2 (liftModuleV2 opt) fi args initMem fuel = .ok (retVal, finalMem) :=
    validateIrOpt_sound _ _ _ hIr fi args initMem fuel hEval
  have hPeakOpt : evalFuncV2Peak (planFrameWeightA64 (liftAArch64Plan plan)) (liftModuleV2 opt) fi args initMem fuel ≤ stackBudget := by
    rw [validateIrOpt_peak_eq _ _ _ _ hIr fi args initMem fuel hEval]; exact hBudgetPeak
  rcases validateIrOpt_func_sig hIr hfOrig hb0Orig with ⟨hMemEq, fOpt, b0Opt, hfOpt, hb0Opt, _, hPT⟩
  have hArgsMaskOpt := argsMask_of_paramTypesMatch hPT hArgsMask
  have hArgsOpt : ∀ (k : Nat) (v : UInt64), args[k]? = some v →
      readRegZr st0 ((if (liftModuleV2 opt).memSize > 0 then regX1 else regX0) + k) = v := by
    rw [← hMemEq]; exact hArgs
  have hRes := validateAArch64V2_sound hA64 hfOpt hfp hb0Opt hArgsMaskOpt hEvalOpt
    hBaseAlign hBaseBound hMemAlign (by rw [← hMemEq]; exact hMemBound)
    (by rw [← hMemEq]; exact hCodeMem) hCode hLin hPc0 hSpAlign hLrAlign hLrOut
    hBudgetLe hPeakOpt hCodeStack (by rw [← hMemEq]; exact hMemStack)
    (by rw [← hMemEq]; exact hX0) hArgsOpt
  rcases hRes with ⟨steps, stFinal, hRun, hPc, hSp, hCallee, hFp, hX0R, hCodeF, hLinF, hOutF⟩
  exact ⟨steps, stFinal, hRun, hPc, hSp, hCallee, hFp, hX0R, hCodeF, hLinF, by rw [hMemEq]; exact hOutF⟩

/-- **Target-Independent Call-Depth Corollary (`rust_v2_aarch64_pipeline_bytes_correct_of_call_depth`).** -/
theorem rust_v2_aarch64_pipeline_bytes_correct_of_call_depth
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RA64Plan) (codeBytes : Slice Std.U8)
    {fi : Nat} {fOrig : FunctionV2} {fplan : AArch64FuncPlan} {b0Orig : BlockV2}
    {args : List UInt64} {initMem finalMem : List UInt8} {retVal : UInt64} {fuel : Nat}
    {basePc memBase : UInt64} {st0 : MachineState} {stackBudget : Nat}
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_aarch64_pipeline orig opt cert plan codeBytes = ok true)
    (hfOrig : (liftModuleV2 orig).functions[fi]? = some fOrig)
    (hfp : (liftAArch64Plan plan).funcs[fi]? = some fplan)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v)
    (hEval : evalModuleV2 (liftModuleV2 orig) fi args initMem fuel = .ok (retVal, finalMem))
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + (bytesToList codeBytes.val).length ≤ 2 ^ 64)
    (hMemAlign : memBase.toNat % 8 = 0)
    (hMemBound : memBase.toNat + (liftModuleV2 orig).memSize ≤ 2 ^ 64)
    (hCodeMem : MemDisjoint64 basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize))
    (hCode : CodeLoaded st0.mem basePc (bytesToList codeBytes.val))
    (hLin : LinearMemLoaded st0.mem memBase initMem)
    (hPc0 : st0.pc = basePc + UInt64.ofNat (fplan.entryIdx * 4))
    (hSpAlign : st0.sp.toNat % 16 = 0)
    (hLrAlign : (readRegZr st0 regLr).toNat % 4 = 0)
    (hLrOut : (readRegZr st0 regLr).toNat < basePc.toNat ∨
      basePc.toNat + (bytesToList codeBytes.val).length ≤ (readRegZr st0 regLr).toNat)
    (hBudgetLe : stackBudget ≤ st0.sp.toNat)
    (hBudgetDepth : evalModuleV2CallDepth (liftModuleV2 orig) fi args initMem fuel * 2048 ≤ stackBudget)
    (hCodeStack : MemDisjoint64 basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hMemStack : MemDisjoint64 memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hX0 : (liftModuleV2 orig).memSize > 0 → readRegZr st0 regX0 = memBase)
    (hArgs : ∀ (k : Nat) (v : UInt64), args[k]? = some v →
      readRegZr st0 ((if (liftModuleV2 orig).memSize > 0 then regX1 else regX0) + k) = v) :
    ∃ (steps : Nat) (stFinal : MachineState),
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified (readRegZr st0 regLr) stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = readRegZr st0 regLr ∧
      stFinal.sp = st0.sp ∧
      (∀ r, isCalleeSavedRegA64 r = true → readRegZr stFinal r = readRegZr st0 r) ∧
      readRegZr stFinal regFp = readRegZr st0 regFp ∧
      readRegZr stFinal regX0 = retVal ∧
      CodeLoaded stFinal.mem basePc (bytesToList codeBytes.val) ∧
      LinearMemLoaded stFinal.mem memBase finalMem ∧
      MemEqOutside2 stFinal.mem st0.mem
        (st0.sp.toNat - stackBudget) st0.sp.toNat
        memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize) := by
  have ⟨hIr, hA64⟩ := validate_v2_aarch64_pipeline_refines orig opt cert plan codeBytes hPipe
  have hPeakLe : evalFuncV2Peak (planFrameWeightA64 (liftAArch64Plan plan)) (liftModuleV2 orig) fi args initMem fuel ≤ stackBudget := by
    have hD := validateAArch64V2_peakStack_le_callDepth hA64 fi args initMem fuel
    rw [validateIrOpt_peak_eq (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert)
      (planFrameWeightA64 (liftAArch64Plan plan)) hIr fi args initMem fuel hEval] at hD
    unfold evalModuleV2CallDepth at hD hBudgetDepth
    rw [validateIrOpt_peak_eq (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert)
      (fun _ => 1) hIr fi args initMem fuel hEval] at hD
    exact Nat.le_trans hD hBudgetDepth
  exact rust_v2_aarch64_pipeline_bytes_correct orig opt cert plan codeBytes hPipe hfOrig hfp hb0Orig
    hArgsMask hEval hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0
    hSpAlign hLrAlign hLrOut hBudgetLe hPeakLe hCodeStack hMemStack hX0 hArgs

/-- **Static Acyclic Peak-Stack Corollary (`rust_v2_aarch64_pipeline_bytes_correct_of_static_peak`).** -/
theorem rust_v2_aarch64_pipeline_bytes_correct_of_static_peak
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RA64Plan) (codeBytes : Slice Std.U8)
    {fi peakBytes : Nat} {fOrig : FunctionV2} {fplan : AArch64FuncPlan} {b0Orig : BlockV2}
    {args : List UInt64} {initMem finalMem : List UInt8} {retVal : UInt64} {fuel : Nat}
    {basePc memBase : UInt64} {st0 : MachineState} {stackBudget : Nat}
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_aarch64_pipeline orig opt cert plan codeBytes = ok true)
    (hfOrig : (liftModuleV2 orig).functions[fi]? = some fOrig)
    (hfp : (liftAArch64Plan plan).funcs[fi]? = some fplan)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v)
    (hEval : evalModuleV2 (liftModuleV2 orig) fi args initMem fuel = .ok (retVal, finalMem))
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + (bytesToList codeBytes.val).length ≤ 2 ^ 64)
    (hMemAlign : memBase.toNat % 8 = 0)
    (hMemBound : memBase.toNat + (liftModuleV2 orig).memSize ≤ 2 ^ 64)
    (hCodeMem : MemDisjoint64 basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize))
    (hCode : CodeLoaded st0.mem basePc (bytesToList codeBytes.val))
    (hLin : LinearMemLoaded st0.mem memBase initMem)
    (hPc0 : st0.pc = basePc + UInt64.ofNat (fplan.entryIdx * 4))
    (hSpAlign : st0.sp.toNat % 16 = 0)
    (hLrAlign : (readRegZr st0 regLr).toNat % 4 = 0)
    (hLrOut : (readRegZr st0 regLr).toNat < basePc.toNat ∨
      basePc.toNat + (bytesToList codeBytes.val).length ≤ (readRegZr st0 regLr).toNat)
    (hBudgetLe : stackBudget ≤ st0.sp.toNat)
    (hStaticPeak : staticPeakStack (planFrameWeightA64 (liftAArch64Plan plan)) (liftModuleV2 orig) fi = some peakBytes)
    (hBudgetStatic : peakBytes ≤ stackBudget)
    (hCodeStack : MemDisjoint64 basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hMemStack : MemDisjoint64 memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hX0 : (liftModuleV2 orig).memSize > 0 → readRegZr st0 regX0 = memBase)
    (hArgs : ∀ (k : Nat) (v : UInt64), args[k]? = some v →
      readRegZr st0 ((if (liftModuleV2 orig).memSize > 0 then regX1 else regX0) + k) = v) :
    ∃ (steps : Nat) (stFinal : MachineState),
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified (readRegZr st0 regLr) stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = readRegZr st0 regLr ∧
      stFinal.sp = st0.sp ∧
      (∀ r, isCalleeSavedRegA64 r = true → readRegZr stFinal r = readRegZr st0 r) ∧
      readRegZr stFinal regFp = readRegZr st0 regFp ∧
      readRegZr stFinal regX0 = retVal ∧
      CodeLoaded stFinal.mem basePc (bytesToList codeBytes.val) ∧
      LinearMemLoaded stFinal.mem memBase finalMem ∧
      MemEqOutside2 stFinal.mem st0.mem
        (st0.sp.toNat - stackBudget) st0.sp.toNat
        memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize) :=
  rust_v2_aarch64_pipeline_bytes_correct orig opt cert plan codeBytes hPipe hfOrig hfp hb0Orig
    hArgsMask hEval hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0
    hSpAlign hLrAlign hLrOut hBudgetLe
    (Nat.le_trans (evalFuncV2Peak_le_staticPeakStack hStaticPeak args initMem fuel) hBudgetStatic)
    hCodeStack hMemStack hX0 hArgs

/-- **End-to-End Agreement Between Rust `eval_v2_module` and Raw AArch64 Bytes (`rust_v2_aarch64_pipeline_bytes_correct_of_rust_eval`).** -/
theorem rust_v2_aarch64_pipeline_bytes_correct_of_rust_eval
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RA64Plan) (codeBytes : Slice Std.U8)
    (fi : Std.U32) (args : Slice Std.U64) (initMem : Slice Std.U8) (fuel : Std.U32)
    (out : magnetite_ir_v2.EvalOutcomeV2)
    {fOrig : FunctionV2} {fplan : AArch64FuncPlan} {b0Orig : BlockV2}
    {basePc memBase : UInt64} {st0 : MachineState} {stackBudget : Nat}
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_aarch64_pipeline orig opt cert plan codeBytes = ok true)
    (hfOrig : (liftModuleV2 orig).functions[fi.val]? = some fOrig)
    (hfp : (liftAArch64Plan plan).funcs[fi.val]? = some fplan)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → (u64sToList args.val)[j]? = some v →
      fOrig.valueTypes[p]? = some ty → maskVal ty v = v)
    (hRustEval : magnetite_ir_v2.eval_v2_module orig fi args initMem fuel = ok (.Ok out))
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + (bytesToList codeBytes.val).length ≤ 2 ^ 64)
    (hMemAlign : memBase.toNat % 8 = 0)
    (hMemBound : memBase.toNat + (liftModuleV2 orig).memSize ≤ 2 ^ 64)
    (hCodeMem : MemDisjoint64 basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize))
    (hCode : CodeLoaded st0.mem basePc (bytesToList codeBytes.val))
    (hLin : LinearMemLoaded st0.mem memBase (bytesToList initMem.val))
    (hPc0 : st0.pc = basePc + UInt64.ofNat (fplan.entryIdx * 4))
    (hSpAlign : st0.sp.toNat % 16 = 0)
    (hLrAlign : (readRegZr st0 regLr).toNat % 4 = 0)
    (hLrOut : (readRegZr st0 regLr).toNat < basePc.toNat ∨
      basePc.toNat + (bytesToList codeBytes.val).length ≤ (readRegZr st0 regLr).toNat)
    (hBudgetLe : stackBudget ≤ st0.sp.toNat)
    (hBudgetPeak : evalFuncV2Peak (planFrameWeightA64 (liftAArch64Plan plan))
      (liftModuleV2 orig) fi.val (u64sToList args.val) (bytesToList initMem.val) fuel.val ≤ stackBudget)
    (hCodeStack : MemDisjoint64 basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hMemStack : MemDisjoint64 memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hX0 : (liftModuleV2 orig).memSize > 0 → readRegZr st0 regX0 = memBase)
    (hArgs : ∀ (k : Nat) (v : UInt64), (u64sToList args.val)[k]? = some v →
      readRegZr st0 ((if (liftModuleV2 orig).memSize > 0 then regX1 else regX0) + k) = v) :
    ∃ (steps : Nat) (stFinal : MachineState),
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified (readRegZr st0 regLr) stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = readRegZr st0 regLr ∧
      stFinal.sp = st0.sp ∧
      (∀ r, isCalleeSavedRegA64 r = true → readRegZr stFinal r = readRegZr st0 r) ∧
      readRegZr stFinal regFp = readRegZr st0 regFp ∧
      readRegZr stFinal regX0 = u64ToUInt64 out.value ∧
      CodeLoaded stFinal.mem basePc (bytesToList codeBytes.val) ∧
      LinearMemLoaded stFinal.mem memBase (bytesToList out.mem.val) ∧
      MemEqOutside2 stFinal.mem st0.mem
        (st0.sp.toNat - stackBudget) st0.sp.toNat
        memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize) := by
  have hEval := eval_v2_module_spec orig fi args initMem fuel out hRustEval
  exact rust_v2_aarch64_pipeline_bytes_correct orig opt cert plan codeBytes hPipe hfOrig hfp hb0Orig
    hArgsMask hEval hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0
    hSpAlign hLrAlign hLrOut hBudgetLe hBudgetPeak hCodeStack hMemStack hX0 hArgs

/-- Concrete artifact correctness property for per-output AArch64 Lean certificates. -/
def AArch64V2BytesCorrect (orig : ModuleV2) (fi entryIdx : Nat) (codeBytes : List UInt8)
    (staticPeakBytes : Nat) : Prop :=
  ∃ fOrig b0Orig,
    orig.functions[fi]? = some fOrig ∧
    fOrig.blocks[0]? = some b0Orig ∧
    (∀ (args : List UInt64) (initMem finalMem : List UInt8) (retVal : UInt64) (fuel : Nat)
       (basePc memBase : UInt64) (st0 : MachineState) (stackBudget : Nat),
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
        b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v) →
      evalModuleV2 orig fi args initMem fuel = .ok (retVal, finalMem) →
      basePc.toNat % 4 = 0 →
      basePc.toNat + codeBytes.length ≤ 2 ^ 64 →
      memBase.toNat % 8 = 0 →
      memBase.toNat + orig.memSize ≤ 2 ^ 64 →
      MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length)
        memBase.toNat (memBase.toNat + orig.memSize) →
      CodeLoaded st0.mem basePc codeBytes →
      LinearMemLoaded st0.mem memBase initMem →
      st0.pc = basePc + UInt64.ofNat (entryIdx * 4) →
      st0.sp.toNat % 16 = 0 →
      (readRegZr st0 regLr).toNat % 4 = 0 →
      ((readRegZr st0 regLr).toNat < basePc.toNat ∨
        basePc.toNat + codeBytes.length ≤ (readRegZr st0 regLr).toNat) →
      stackBudget ≤ st0.sp.toNat →
      staticPeakBytes ≤ stackBudget →
      MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length)
        (st0.sp.toNat - stackBudget) st0.sp.toNat →
      MemDisjoint64 memBase.toNat (memBase.toNat + orig.memSize)
        (st0.sp.toNat - stackBudget) st0.sp.toNat →
      (orig.memSize > 0 → readRegZr st0 regX0 = memBase) →
      (∀ (k : Nat) (v : UInt64), args[k]? = some v →
        readRegZr st0 ((if orig.memSize > 0 then regX1 else regX0) + k) = v) →
      ∃ (steps : Nat) (stFinal : MachineState),
        (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified (readRegZr st0 regLr) stepFuel st0 = .ok stFinal) ∧
        stFinal.pc = readRegZr st0 regLr ∧
        stFinal.sp = st0.sp ∧
        (∀ r, isCalleeSavedRegA64 r = true → readRegZr stFinal r = readRegZr st0 r) ∧
        readRegZr stFinal regFp = readRegZr st0 regFp ∧
        readRegZr stFinal regX0 = retVal ∧
        CodeLoaded stFinal.mem basePc codeBytes ∧
        LinearMemLoaded stFinal.mem memBase finalMem ∧
        MemEqOutside2 stFinal.mem st0.mem
          (st0.sp.toNat - stackBudget) st0.sp.toNat
          memBase.toNat (memBase.toNat + orig.memSize))

private theorem concrete_orig_entry
    {orig opt : ModuleV2} {cert : OptCert} {plan : AArch64Plan} {codeBytes : List UInt8}
    {fi entryIdx : Nat}
    (hIr : validateIrOpt orig opt cert = true)
    (hA64 : validateAArch64V2 opt plan codeBytes = true)
    (hEntry : (plan.funcs[fi]?).map (·.entryIdx) = some entryIdx) :
    ∃ (fOrig : FunctionV2) (fplan : AArch64FuncPlan) (b0Orig : BlockV2),
      plan.funcs[fi]? = some fplan ∧
      fplan.entryIdx = entryIdx ∧
      orig.functions[fi]? = some fOrig ∧
      fOrig.blocks[0]? = some b0Orig := by
  cases hfp : plan.funcs[fi]? with
  | none => simp [hfp] at hEntry
  | some fplan =>
      simp only [hfp, Option.map_some, Option.some.injEq] at hEntry
      have hOrigVal : validateModuleV2 orig = true := by
        unfold validateIrOpt at hIr; simp only [Bool.and_eq_true] at hIr; exact hIr.1.1.1.1.1.1
      have hFLenEq : orig.functions.length = opt.functions.length := by
        unfold validateIrOpt at hIr; simp only [Bool.and_eq_true, beq_iff_eq] at hIr; exact hIr.1.1.2
      have hPlanLen : plan.funcs.length = opt.functions.length := by
        unfold validateAArch64V2 at hA64
        split at hA64; · cases hA64
        split at hA64; · cases hA64
        rename_i hne
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, not_not, not_le] at hne
        exact hne.1
      have hfiLtPlan : fi < plan.funcs.length := (List.getElem?_eq_some_iff.mp hfp).1
      have hfiLtOrig : fi < orig.functions.length := by omega
      have hfOrig : orig.functions[fi]? = some (orig.functions[fi]'hfiLtOrig) :=
        List.getElem?_eq_getElem hfiLtOrig
      have hb0NonEmpty : 0 < (orig.functions[fi]'hfiLtOrig).blocks.length := by
        unfold validateModuleV2 at hOrigVal
        simp only [Bool.and_eq_true, List.all_eq_true] at hOrigVal
        have hfVal := hOrigVal.2 _ (List.getElem_mem hfiLtOrig)
        unfold validateFunctionV2 at hfVal
        by_cases hEmpty : (orig.functions[fi]'hfiLtOrig).blocks.isEmpty = true
        · simp [hEmpty] at hfVal
        · exact List.length_pos_of_ne_nil (by intro hnil; simp [hnil] at hEmpty)
      exact ⟨orig.functions[fi]'hfiLtOrig, fplan, (orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty,
        rfl, hEntry, hfOrig, List.getElem?_eq_getElem hb0NonEmpty⟩

/-- **Per-Output Concrete AArch64 Artifact Certificate Theorem (`v2_aarch64_concrete_artifact_correct`).** -/
theorem v2_aarch64_concrete_artifact_correct
    (orig opt : ModuleV2) (cert : OptCert) (plan : AArch64Plan) (codeBytes : List UInt8)
    (fi entryIdx staticPeakBytes : Nat)
    (hIr : validateIrOpt orig opt cert = true)
    (hA64 : validateAArch64V2 opt plan codeBytes = true)
    (hEntry : (plan.funcs[fi]?).map (·.entryIdx) = some entryIdx)
    (hPeak : staticPeakStack (planFrameWeightA64 plan) orig fi = some staticPeakBytes) :
    AArch64V2BytesCorrect orig fi entryIdx codeBytes staticPeakBytes := by
  rcases concrete_orig_entry hIr hA64 hEntry with ⟨fOrig, fplan, b0Orig, hfp, hEnt, hfOrig, hb0Orig⟩
  subst hEnt
  refine ⟨fOrig, b0Orig, hfOrig, hb0Orig, ?_⟩
  intro args initMem finalMem retVal fuel basePc memBase st0 stackBudget
    hArgsMask hEval hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0
    hSpAlign hLrAlign hLrOut hBudgetLe hBudgetStatic hCodeStack hMemStack hX0 hArgs
  have hEvalOpt : evalModuleV2 opt fi args initMem fuel = .ok (retVal, finalMem) :=
    validateIrOpt_sound _ _ _ hIr fi args initMem fuel hEval
  have hPeakOpt : evalFuncV2Peak (planFrameWeightA64 plan) opt fi args initMem fuel ≤ stackBudget := by
    rw [validateIrOpt_peak_eq _ _ _ _ hIr fi args initMem fuel hEval]
    exact Nat.le_trans (evalFuncV2Peak_le_staticPeakStack hPeak args initMem fuel) hBudgetStatic
  rcases validateIrOpt_func_sig hIr hfOrig hb0Orig with ⟨hMemEq, fOpt, b0Opt, hfOpt, hb0Opt, _, hPT⟩
  have hArgsMaskOpt := argsMask_of_paramTypesMatch hPT hArgsMask
  have hRes := validateAArch64V2_sound hA64 hfOpt hfp hb0Opt hArgsMaskOpt hEvalOpt
    hBaseAlign hBaseBound hMemAlign (by rw [← hMemEq]; exact hMemBound)
    (by rw [← hMemEq]; exact hCodeMem) hCode hLin hPc0 hSpAlign hLrAlign hLrOut
    hBudgetLe hPeakOpt hCodeStack (by rw [← hMemEq]; exact hMemStack)
    (by rw [← hMemEq]; exact hX0) (by rw [← hMemEq]; exact hArgs)
  rcases hRes with ⟨steps, stFinal, hRun, hPc, hSp, hCallee, hFp, hX0R, hCodeF, hLinF, hOutF⟩
  exact ⟨steps, stFinal, hRun, hPc, hSp, hCallee, hFp, hX0R, hCodeF, hLinF, by rw [hMemEq]; exact hOutF⟩

/-- **End-to-End Trapped Soundness of the Extracted Rust Two-Gate AArch64 Pipeline (`rust_v2_aarch64_pipeline_bytes_trapped`).** -/
theorem rust_v2_aarch64_pipeline_bytes_trapped
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RA64Plan) (codeBytes : Slice Std.U8)
    {fi : Nat} {fOrig : FunctionV2} {fplan : AArch64FuncPlan} {b0Orig : BlockV2}
    {args : List UInt64} {initMem : List UInt8} {fuel : Nat}
    {basePc memBase : UInt64} {st0 : MachineState} {stackBudget : Nat}
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_aarch64_pipeline orig opt cert plan codeBytes = ok true)
    (hfOrig : (liftModuleV2 orig).functions[fi]? = some fOrig)
    (hfp : (liftAArch64Plan plan).funcs[fi]? = some fplan)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v)
    (hEval : evalModuleV2 (liftModuleV2 orig) fi args initMem fuel = .error .trapped)
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + (bytesToList codeBytes.val).length ≤ 2 ^ 64)
    (hMemAlign : memBase.toNat % 8 = 0)
    (hMemBound : memBase.toNat + (liftModuleV2 orig).memSize ≤ 2 ^ 64)
    (hCodeMem : MemDisjoint64 basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize))
    (hCode : CodeLoaded st0.mem basePc (bytesToList codeBytes.val))
    (hLin : LinearMemLoaded st0.mem memBase initMem)
    (hPc0 : st0.pc = basePc + UInt64.ofNat (fplan.entryIdx * 4))
    (hSpAlign : st0.sp.toNat % 16 = 0)
    (hLrAlign : (readRegZr st0 regLr).toNat % 4 = 0)
    (hBudgetLe : stackBudget ≤ st0.sp.toNat)
    (hBudgetPeak : evalFuncV2Peak (planFrameWeightA64 (liftAArch64Plan plan)) (liftModuleV2 orig) fi args initMem fuel ≤ stackBudget)
    (hCodeStack : MemDisjoint64 basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hMemStack : MemDisjoint64 memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hX0 : (liftModuleV2 orig).memSize > 0 → readRegZr st0 regX0 = memBase)
    (hArgs : ∀ (k : Nat) (v : UInt64), args[k]? = some v →
      readRegZr st0 ((if (liftModuleV2 orig).memSize > 0 then regX1 else regX0) + k) = v) :
    ∃ (steps : Nat) (trapPc : UInt64) (stFinal : MachineState),
      trapPc.toNat % 4 = 0 ∧
      basePc.toNat ≤ trapPc.toNat ∧
      trapPc.toNat + 4 ≤ basePc.toNat + (bytesToList codeBytes.val).length ∧
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified trapPc stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = trapPc ∧
      CodeLoaded stFinal.mem basePc (bytesToList codeBytes.val) ∧
      MemEqOutside2 stFinal.mem st0.mem
        (st0.sp.toNat - stackBudget) st0.sp.toNat
        memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize) ∧
      readWordLE stFinal.mem trapPc = some 0x14000000 ∧
      decodeA64Word 0x14000000 = some (.b 0) ∧
      stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 } := by
  have ⟨hIr, hA64⟩ := validate_v2_aarch64_pipeline_refines orig opt cert plan codeBytes hPipe
  have hEvalOpt : evalModuleV2 (liftModuleV2 opt) fi args initMem fuel = .error .trapped :=
    validateIrOpt_sound_trapped _ _ _ hIr fi args initMem fuel hEval
  have hPeakOpt : evalFuncV2Peak (planFrameWeightA64 (liftAArch64Plan plan)) (liftModuleV2 opt) fi args initMem fuel ≤ stackBudget := by
    rw [validateIrOpt_peak_eq_trapped _ _ _ _ hIr fi args initMem fuel hEval]; exact hBudgetPeak
  rcases validateIrOpt_func_sig hIr hfOrig hb0Orig with ⟨hMemEq, fOpt, b0Opt, hfOpt, hb0Opt, _, hPT⟩
  have hArgsMaskOpt := argsMask_of_paramTypesMatch hPT hArgsMask
  have hRes := validateAArch64V2_sound_trapped hA64 hfOpt hfp hb0Opt hArgsMaskOpt hEvalOpt
    hBaseAlign hBaseBound hMemAlign (by rw [← hMemEq]; exact hMemBound)
    (by rw [← hMemEq]; exact hCodeMem) hCode hLin hPc0 hSpAlign hLrAlign
    hBudgetLe hPeakOpt hCodeStack (by rw [← hMemEq]; exact hMemStack)
    (by rw [← hMemEq]; exact hX0) (by rw [← hMemEq]; exact hArgs)
  rcases hRes with ⟨steps, trapPc, stFinal, hTAl, hTLo, hTHi, hRun, hTPc, hCodeF, hOutF, hTW, hTDec, hTStep⟩
  exact ⟨steps, trapPc, stFinal, hTAl, hTLo, hTHi, hRun, hTPc, hCodeF, by rw [hMemEq]; exact hOutF, hTW, hTDec, hTStep⟩

/-- **End-to-End Trapped Agreement Between Rust `eval_v2_module` and Raw AArch64 Bytes (`rust_v2_aarch64_pipeline_bytes_trapped_of_rust_eval`).** -/
theorem rust_v2_aarch64_pipeline_bytes_trapped_of_rust_eval
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RA64Plan) (codeBytes : Slice Std.U8)
    (fi : Std.U32) (args : Slice Std.U64) (initMem : Slice Std.U8) (fuel : Std.U32)
    {fOrig : FunctionV2} {fplan : AArch64FuncPlan} {b0Orig : BlockV2}
    {basePc memBase : UInt64} {st0 : MachineState} {stackBudget : Nat}
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_aarch64_pipeline orig opt cert plan codeBytes = ok true)
    (hfOrig : (liftModuleV2 orig).functions[fi.val]? = some fOrig)
    (hfp : (liftAArch64Plan plan).funcs[fi.val]? = some fplan)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → (u64sToList args.val)[j]? = some v →
      fOrig.valueTypes[p]? = some ty → maskVal ty v = v)
    (hRustEval : magnetite_ir_v2.eval_v2_module orig fi args initMem fuel = ok (.Err .Trapped))
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + (bytesToList codeBytes.val).length ≤ 2 ^ 64)
    (hMemAlign : memBase.toNat % 8 = 0)
    (hMemBound : memBase.toNat + (liftModuleV2 orig).memSize ≤ 2 ^ 64)
    (hCodeMem : MemDisjoint64 basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize))
    (hCode : CodeLoaded st0.mem basePc (bytesToList codeBytes.val))
    (hLin : LinearMemLoaded st0.mem memBase (bytesToList initMem.val))
    (hPc0 : st0.pc = basePc + UInt64.ofNat (fplan.entryIdx * 4))
    (hSpAlign : st0.sp.toNat % 16 = 0)
    (hLrAlign : (readRegZr st0 regLr).toNat % 4 = 0)
    (hBudgetLe : stackBudget ≤ st0.sp.toNat)
    (hBudgetPeak : evalFuncV2Peak (planFrameWeightA64 (liftAArch64Plan plan))
      (liftModuleV2 orig) fi.val (u64sToList args.val) (bytesToList initMem.val) fuel.val ≤ stackBudget)
    (hCodeStack : MemDisjoint64 basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hMemStack : MemDisjoint64 memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hX0 : (liftModuleV2 orig).memSize > 0 → readRegZr st0 regX0 = memBase)
    (hArgs : ∀ (k : Nat) (v : UInt64), (u64sToList args.val)[k]? = some v →
      readRegZr st0 ((if (liftModuleV2 orig).memSize > 0 then regX1 else regX0) + k) = v) :
    ∃ (steps : Nat) (trapPc : UInt64) (stFinal : MachineState),
      trapPc.toNat % 4 = 0 ∧
      basePc.toNat ≤ trapPc.toNat ∧
      trapPc.toNat + 4 ≤ basePc.toNat + (bytesToList codeBytes.val).length ∧
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified trapPc stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = trapPc ∧
      CodeLoaded stFinal.mem basePc (bytesToList codeBytes.val) ∧
      MemEqOutside2 stFinal.mem st0.mem
        (st0.sp.toNat - stackBudget) st0.sp.toNat
        memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize) ∧
      readWordLE stFinal.mem trapPc = some 0x14000000 ∧
      decodeA64Word 0x14000000 = some (.b 0) ∧
      stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 } := by
  have hEval := eval_v2_module_trapped_spec orig fi args initMem fuel hRustEval
  exact rust_v2_aarch64_pipeline_bytes_trapped orig opt cert plan codeBytes hPipe hfOrig hfp hb0Orig
    hArgsMask hEval hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0
    hSpAlign hLrAlign hBudgetLe hBudgetPeak hCodeStack hMemStack hX0 hArgs

/-- Concrete artifact trapped property for per-output AArch64 Lean certificates. -/
def AArch64V2BytesTrapped (orig : ModuleV2) (fi entryIdx : Nat) (codeBytes : List UInt8)
    (peakBytes : Nat) : Prop :=
  ∃ fOrig b0Orig,
    orig.functions[fi]? = some fOrig ∧
    fOrig.blocks[0]? = some b0Orig ∧
    (∀ (args : List UInt64) (initMem : List UInt8) (fuel : Nat)
       (basePc memBase : UInt64) (st0 : MachineState) (stackBudget : Nat),
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
        b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v) →
      evalModuleV2 orig fi args initMem fuel = .error .trapped →
      basePc.toNat % 4 = 0 →
      basePc.toNat + codeBytes.length ≤ 2 ^ 64 →
      memBase.toNat % 8 = 0 →
      memBase.toNat + orig.memSize ≤ 2 ^ 64 →
      MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length)
        memBase.toNat (memBase.toNat + orig.memSize) →
      CodeLoaded st0.mem basePc codeBytes →
      LinearMemLoaded st0.mem memBase initMem →
      st0.pc = basePc + UInt64.ofNat (entryIdx * 4) →
      st0.sp.toNat % 16 = 0 →
      (readRegZr st0 regLr).toNat % 4 = 0 →
      stackBudget ≤ st0.sp.toNat →
      peakBytes ≤ stackBudget →
      MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length)
        (st0.sp.toNat - stackBudget) st0.sp.toNat →
      MemDisjoint64 memBase.toNat (memBase.toNat + orig.memSize)
        (st0.sp.toNat - stackBudget) st0.sp.toNat →
      (orig.memSize > 0 → readRegZr st0 regX0 = memBase) →
      (∀ (k : Nat) (v : UInt64), args[k]? = some v →
        readRegZr st0 ((if orig.memSize > 0 then regX1 else regX0) + k) = v) →
      ∃ (steps : Nat) (trapPc : UInt64) (stFinal : MachineState),
        trapPc.toNat % 4 = 0 ∧
        basePc.toNat ≤ trapPc.toNat ∧
        trapPc.toNat + 4 ≤ basePc.toNat + codeBytes.length ∧
        (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified trapPc stepFuel st0 = .ok stFinal) ∧
        stFinal.pc = trapPc ∧
        CodeLoaded stFinal.mem basePc codeBytes ∧
        MemEqOutside2 stFinal.mem st0.mem
          (st0.sp.toNat - stackBudget) st0.sp.toNat
          memBase.toNat (memBase.toNat + orig.memSize) ∧
        readWordLE stFinal.mem trapPc = some 0x14000000 ∧
        decodeA64Word 0x14000000 = some (.b 0) ∧
        stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 })

/-- **Per-Output Concrete AArch64 Artifact Trapped Theorem (`v2_aarch64_concrete_artifact_trapped`).** -/
theorem v2_aarch64_concrete_artifact_trapped
    (orig opt : ModuleV2) (cert : OptCert) (plan : AArch64Plan) (codeBytes : List UInt8)
    (fi entryIdx peakBytes : Nat)
    (hIr : validateIrOpt orig opt cert = true)
    (hA64 : validateAArch64V2 opt plan codeBytes = true)
    (hEntry : (plan.funcs[fi]?).map (·.entryIdx) = some entryIdx)
    (hPeak : staticPeakStack (planFrameWeightA64 plan) orig fi = some peakBytes) :
    AArch64V2BytesTrapped orig fi entryIdx codeBytes peakBytes := by
  rcases concrete_orig_entry hIr hA64 hEntry with ⟨fOrig, fplan, b0Orig, hfp, hEnt, hfOrig, hb0Orig⟩
  subst hEnt
  refine ⟨fOrig, b0Orig, hfOrig, hb0Orig, ?_⟩
  intro args initMem fuel basePc memBase st0 stackBudget
    hArgsMask hEval hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0
    hSpAlign hLrAlign hBudgetLe hBudgetStatic hCodeStack hMemStack hX0 hArgs
  have hEvalOpt : evalModuleV2 opt fi args initMem fuel = .error .trapped :=
    validateIrOpt_sound_trapped _ _ _ hIr fi args initMem fuel hEval
  have hPeakOpt : evalFuncV2Peak (planFrameWeightA64 plan) opt fi args initMem fuel ≤ stackBudget := by
    rw [validateIrOpt_peak_eq_trapped _ _ _ _ hIr fi args initMem fuel hEval]
    exact Nat.le_trans (evalFuncV2Peak_le_staticPeakStack hPeak args initMem fuel) hBudgetStatic
  rcases validateIrOpt_func_sig hIr hfOrig hb0Orig with ⟨hMemEq, fOpt, b0Opt, hfOpt, hb0Opt, _, hPT⟩
  have hArgsMaskOpt := argsMask_of_paramTypesMatch hPT hArgsMask
  have hRes := validateAArch64V2_sound_trapped hA64 hfOpt hfp hb0Opt hArgsMaskOpt hEvalOpt
    hBaseAlign hBaseBound hMemAlign (by rw [← hMemEq]; exact hMemBound)
    (by rw [← hMemEq]; exact hCodeMem) hCode hLin hPc0 hSpAlign hLrAlign
    hBudgetLe hPeakOpt hCodeStack (by rw [← hMemEq]; exact hMemStack)
    (by rw [← hMemEq]; exact hX0) (by rw [← hMemEq]; exact hArgs)
  rcases hRes with ⟨steps, trapPc, stFinal, hTAl, hTLo, hTHi, hRun, hTPc, hCodeF, hOutF, hTW, hTDec, hTStep⟩
  exact ⟨steps, trapPc, stFinal, hTAl, hTLo, hTHi, hRun, hTPc, hCodeF, by rw [hMemEq]; exact hOutF, hTW, hTDec, hTStep⟩

end Magnetite.Proofs.AArch64V2EndToEnd
