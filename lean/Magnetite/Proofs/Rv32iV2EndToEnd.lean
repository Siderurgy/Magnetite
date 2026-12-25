import Magnetite.Proofs.V2OptValidator
import Magnetite.Proofs.Rv32iV2Validator
import Magnetite.Proofs.V2EvalRefinement
import Magnetite.Proofs.V2IrOptRefinement
import Magnetite.Proofs.Rv32iV2ValRefinement

/-!
# End-to-End Verification Theorems for the MiniIR v2 Two-Gate Translation-Validation RV32I Pipeline

## Architecture & Trust Boundary (What is proved, what is assumed, and what is NOT claimed)

Magnetite's v2 compiler pipeline separates **untrusted optimization & code generation** from
**formally verified translation validation**:

* **Untrusted (outside the TCB):**
  - `crates/magnetite-v2-opt`: constant folding, algebraic & CSE peephole simplification, dead-code
    and dead-block elimination, jump threading / trampoline folding, block renumbering, linear-scan
    register allocation, and RV32I instruction emission. Any bug in these passes (or in the
    emitted Gate 1 witness `OptCert` or Gate 2 plan `Rv32iPlan`) can only cause Gate 1 or Gate 2
    to reject the output; it can NEVER produce an accepted RV32I binary that disagrees with `orig`.
  - `crates/rustc_codegen_magnetite` (MIR → MiniIR v2 frontend) and external frontends emitting
    versioned `.mni2` wire modules: translate source programs into `MiniIR v2`. Frontend lowering
    is outside these Lean theorems; the theorems begin at `orig : MiniIR v2` (or its Rust
    `eval_v2_module` result / verified `decode_module_v2` wire module) and end at the exact raw
    RV32I `.text` machine-code bytes.
* **Verified (inside the TCB, proved in Lean 4 on the Aeneas extraction):**
  - Binary MiniIR v2 interchange codec (`magnetite_ir_v2::codec::{encode_module_v2, decode_module_v2}`):
    Rust `#![no_std]` `#![forbid(unsafe_code)]` versioned binary codec (`MINI_IR_V2_VERSION = 2`,
    fail-closed on unknown version or unknown `feature_flags` outside `{0, MINI_IR_V2_FEATURE_TRAP}`),
    proved round-trip exact and fail-closed on the Aeneas extraction (`Magnetite.Proofs.V2CodecRoundTrip` +
    `Magnetite.Proofs.V2CodecRefinement`).
  - Gate 1 (`magnetite_v2_validator::ir_opt::validate_ir_opt`): Rust `#![no_std]`
    `#![forbid(unsafe_code)]` witness-driven CFG + symbolic IR equivalence validator taking an
    untrusted `OptCert` witness (`Dead`, actively hop-referenced `FoldedTrampoline`, `Live {
    opt_block, edge1_hops, edge2_hops }`) and proving forward bounded-fuel semantic simulation
    for both returning executions (`orig = .ok` at `fuel` implies `opt = .ok` at `fuel`) and
    explicit traps (`orig = .error .trapped` implies `opt = .error .trapped`, with `.trap`
    requiring empty edge hops), exact peak call-stack preservation (`evalFuncV2Peak`, including
    trapped callees), and dead-block unreachability (`Magnetite.Proofs.V2IrOptRefinement` +
    `Magnetite.Proofs.V2OptValidator`).
  - Gate 2 (`magnetite_v2_validator::rv32i_val::validate_rv32i_v2`): Rust `#![no_std]`
    `#![forbid(unsafe_code)]` direct-binary RV32I `.text` register-allocation, prologue/epilogue,
    edge-move, and symbolic machine-execution validator (`Magnetite.Proofs.Rv32iV2IsaSymRefinement`
    + `Magnetite.Proofs.Rv32iV2ValRefinement` + `Magnetite.Proofs.Rv32iV2Validator`). Explicit
    `TermV2.trap` blocks lower inline to `jal x0, 0` (`0x0000006F`) after executing block effects
    (no epilogue) and are proved to spin cleanly at a trap PC inside `[basePc, basePc + codeBytes.length)`.
  - Composed entry point (`magnetite_v2_validator::validate_v2_pipeline`): runs Gate 1 then Gate 2
    on `(orig, opt, cert, plan, code_bytes)`.
  - Branch traceability (`magnetite_v2_validator::ir_opt::extract_ir_branch_provenance` +
    `magnetite_v2_validator::rv32i_trace::extract_rv32i_v2_branch_trace`): maps every
    `TermV2.brIf` in `orig` either to a surviving RV32I `beq`/`bne` instruction decoded directly
    from `code_bytes` at its exact `.text` offset (with `then`/`else` edge and block PC offsets)
    or to a proved Gate 1 elimination outcome (`ConstantFolded`, `SameTargetFolded` with identical
    resolved `opt` target and symbolic arguments, `JumpThreaded` referenced as an active hop from
    a `Live` block and resolving effect-free to an unconditional `Jump` on every entering `Live`
    edge, or unreachable `DeadBlock`), proved sound and total on the Aeneas extraction
    (`Magnetite.Proofs.Rv32iV2BranchTrace` + `Magnetite.Proofs.Rv32iV2TraceRefinement`).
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
  `false`. Within the Aeneas model, `validate_v2_pipeline` returning `ok true` guarantees no panic
  occurred along that execution.
* **Specifications.** `Magnetite.MiniIRv2.Spec` and `Magnetite.Rv32i.{Syntax,Encode,Semantics}`
  are hand-written models of MiniIR v2 (CFG/SSA with block parameters, `u8..u64`/`i8..i64`,
  wrapping integer arithmetic, multi-function calls, loops, and bounded byte-addressed linear
  memory) and the RV32I base integer ISA (RISC-V Unprivileged ISA Specification v20191213,
  32-bit registers `x0..x31`, 4-byte aligned little-endian instruction words, unified von Neumann
  byte-addressed little-endian memory where instruction fetch, stack accesses, and linear memory
  loads/stores share `st.mem`). They are not mechanically derived from the official Sail
  specification. Only the base RV32I instructions are modeled (no M/A/F/D/C extensions, CSRs,
  interrupts, or MMIO).
* **Preconditions on runtime memory layout & call-stack budget.** Execution theorems explicitly
  require:
  1. Code bytes loaded at aligned `basePc` (`basePc + codeBytes.length ≤ 2^32`);
  2. Linear memory (when `orig.memSize > 0`) loaded at aligned `memBase` (`memBase + orig.memSize ≤ 2^32`),
     passed in `a0`, disjoint from code and stack;
  3. 16-byte aligned initial `sp` with disjoint stack `[sp0 - stackBudget, sp0)` covering the
     exact peak active call-stack bytes
     `evalFuncV2Peak (planFrameWeight (liftRv32iPlan plan)) (liftModuleV2 orig) fi args initMem fuel ≤ stackBudget`
     (intra-function jumps and loop iterations consume zero stack, and sequential calls reuse stack
     space via `max`; in particular the target-independent call-depth bound
     `evalModuleV2CallDepth (liftModuleV2 orig) fi args initMem fuel * 1024 ≤ stackBudget`
     always suffices, provided as `rust_v2_pipeline_bytes_correct_of_call_depth`).
     For any non-recursive (acyclic) call graph, no execution reasoning is needed at all:
     `staticPeakStack (planFrameWeight ...) orig fi = some peakBytes` yields an exact static byte
     bound (`rust_v2_pipeline_bytes_correct_of_static_peak`), and `(staticCallDepth orig fi).isSome`
     bounds call depth statically by `orig.functions.length`
     (`rust_v2_pipeline_bytes_correct_of_acyclic`).
     For recursive modules, per-output certificates (`v2_concrete_recursive_artifact_correct`)
     provide a conditional call-depth bound `evalModuleV2CallDepth orig fi args initMem fuel * maxFrameBytes ≤ stackBudget`
     using the plan's exact maximum frame size (dischargeable from a fuel bound via
     `evalModuleV2CallDepth_le_fuel`), rather than a static stack bound;
  4. 4-byte aligned `ra` lying outside `[basePc, basePc + codeBytes.length)`;
  5. Entry arguments properly masked to their declared `IntTy` bit widths and placed in ILP32
     argument registers (`a0..a7` when `memSize = 0`, `a1..a7` when `memSize > 0`).
* **Proof checking.** The Lean 4 kernel is sound. `lean4lean` independently rechecks all
  `Magnetite.*` modules; the Aeneas library, Mathlib, and Lean core are taken from `.olean` files.
  `AxiomAudit.lean` verifies that every theorem depends only on the standard Lean axioms
  `[propext, Classical.choice, Quot.sound]` (no `sorry`, no `admit`, no `bv_decide`, no
  `Lean.ofReduceBool` / `Lean.trustCompiler`).
* **Build, certificates & deployment.** `rustc`, LLVM, the linker, ELF packaging (`ET_REL`),
  ELF symbol names and offsets (derived from the untrusted plan and checked by independent ELF
  parsing tests rather than proved), startup code, loaders, simulators, and physical hardware
  are outside the theorem. For per-output Lean certificates emitted by `magnetite-cli`
  (`crates/magnetite-cli/src/cert_v2.rs`), the Lean 4 kernel and `lean4lean` directly verify
  `validateIrOpt`, `validateRv32iV2`, and the stack-bound predicate on the rendered Lean terms
  `certOrigModule` and `certArtifactBytes`, while trusting that `cert_v2.rs` faithfully rendered
  the Rust `ModuleV2` AST and raw `.bin` bytes into those Lean terms. The theorem targets only
  the exact unmodified raw `.text` byte slice `codeBytes`; any unverified post-processing
  (linker relaxation, binary rewriting, re-assembly) invalidates the guarantee unless the final
  bytes are re-validated. Dual-engine runtime tests against the pinned official Sail RISC-V
  reference simulator (`sail-riscv` v0.17), `rrs-lib`, and `riscv-decode` provide compatibility
  evidence, not proof.

Not claimed:
* **Behavior when MiniIR v2 evaluation returns a non-trap `.error`:** explicit `.error .trapped`
  (`TermV2.trap`, such as lowered Rust `Assert` failures) IS proved to spin cleanly forever at an
  inline `jal x0, 0` (`0x0000006F`) trap PC inside `.text` without returning to `ra`
  (`rust_v2_pipeline_bytes_trapped`, `rust_v2_pipeline_bytes_trapped_of_call_depth`,
  `rust_v2_pipeline_bytes_trapped_of_static_peak`, `rust_v2_pipeline_bytes_trapped_of_rust_eval`,
  `v2_concrete_artifact_trapped`). For non-trap `.error` cases — out-of-bounds or misaligned
  linear-memory access, invalid module/arity, or insufficient fuel — the machine code remains
  unconstrained (note in particular that `rustc_codegen_magnetite` lowers raw pointer dereferences
  onto linear memory without emitting runtime bounds or alignment checks).
* **Static stack bounds for recursive modules:** recursive modules receive a conditional
  call-depth stack bound (`evalModuleV2CallDepth * maxFrameBytes ≤ stackBudget`, dischargeable
  via `evalModuleV2CallDepth_le_fuel` when a fuel bound is known), not a static stack bound.
* **ELF symbol table correctness:** `ET_REL` headers and symbol offsets (`st_value`, `st_size`)
  are outside the Lean proofs and verified separately by independent ELF parsing tests.
* **Completeness of the translation validators:** an optimization or register plan outside the
  validators' symbolic/plan rules may be rejected with `false`, which is fail-closed and safe.
* **WCET on pipelined/cached hardware**, **semantic correctness of `rustc`'s frontend or
  `rustc_codegen_magnetite` MIR lowering**, or **certification credit**.

## Structure

Composes:
1. `validate_v2_pipeline_refines` (`Magnetite.Proofs.Rv32iV2ValRefinement`): Aeneas refinement
   of Rust `validate_v2_pipeline` to `validateIrOpt ∧ validateRv32iV2`.
2. `validateIrOpt_sound` (`Magnetite.Proofs.V2OptValidator`): Gate 1 forward bounded-fuel
   semantic simulation (`evalModuleV2 orig = .ok v → evalModuleV2 opt = .ok v`) and
   `validateIrOpt_peak_eq` (exact active call-stack peak preservation).
3. `validateRv32iV2_sound` (`Magnetite.Proofs.Rv32iV2Validator`): Gate 2 direct-binary RV32I
   semantic preservation under unified von Neumann memory semantics `runUntilPcUnified`.
4. `eval_v2_module_spec` (`Magnetite.Proofs.V2EvalRefinement`): Aeneas refinement of Rust
   `magnetite_ir_v2::eval_v2_module` to `evalModuleV2`.

Notice that the untrusted intermediate module `opt` disappears from all semantic conclusions:
every execution guarantee is stated directly in terms of the original MiniIR v2 module `orig`
and the final raw RV32I `.text` bytes `codeBytes`.
-/

namespace Magnetite.Proofs.Rv32iV2EndToEnd

open Aeneas Aeneas.Std Result
open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.Rv32i.Encode
open Magnetite.Rv32i.Semantics
open Magnetite.Rv32i.V2ValidatorSpec
open Magnetite.Proofs.V2OptValidator
open Magnetite.Proofs.Rv32iV2SymAlg
open Magnetite.Proofs.Rv32iV2Lowering
open Magnetite.Proofs.Rv32iV2Validator
open Magnetite.Proofs.V2EvalRefinement
open Magnetite.Proofs.V2IrOptRefinement
open Magnetite.Proofs.Rv32iV2IsaSymRefinement
open Magnetite.Proofs.Rv32iV2ValRefinement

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

private theorem flattenU64Args_eq_of_paramTypesMatch {f1 f2 : FunctionV2} :
    ∀ {p1 p2 : List Nat} (args : List UInt64),
      paramTypesMatch f1 p1 f2 p2 = true →
      flattenU64Args f1 p1 args = flattenU64Args f2 p2 args
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [paramTypesMatch] at h
  | _ :: _, [], _, h => by simp [paramTypesMatch] at h
  | a :: ps1, b :: ps2, [], _ => rfl
  | a :: ps1, b :: ps2, v :: vs, h => by
      have hTail : paramTypesMatch f1 ps1 f2 ps2 = true := by
        unfold paramTypesMatch at h ⊢
        simp only [Bool.and_eq_true, beq_iff_eq, List.length_cons, Nat.add_right_cancel_iff,
          List.zip_cons_cons, List.all_cons] at h ⊢
        exact ⟨h.1, h.2.2⟩
      have ⟨_, hGet⟩ := paramTypesMatch_getElem? h
      rcases hGet 0 a b rfl rfl with ⟨ty, ht1, ht2⟩
      simp only [flattenU64Args, ht1, ht2]
      rw [flattenU64Args_eq_of_paramTypesMatch vs hTail]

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

/-! ### Top-Level End-to-End Theorems on the Extracted Rust Pipeline -/

/--
**End-to-End Correctness of the Extracted Rust Two-Gate Translation-Validation Pipeline.**

Suppose the Charon+Aeneas-extracted Rust validator `magnetite_v2_validator::validate_v2_pipeline`
accepts `(orig, opt, plan, codeBytes)` — where `opt`, `plan`, and `codeBytes` may have been
produced by ANY untrusted optimizer, register allocator, and code generator (such as
`crates/magnetite-v2-opt`).

Then for EVERY function `fi` of `orig` and EVERY input `(args, initMem)` on which
`evalModuleV2 (liftModuleV2 orig) fi args initMem fuel = .ok (retVal, finalMem)`, executing the
exact raw RV32I `.text` machine-code bytes `codeBytes` directly from unified von Neumann memory
(`runUntilPcUnified`) under the standard ILP32 calling convention and disjoint code/memory/stack
layout:
1. Terminates cleanly at `pc = ra` within a finite step bound (no traps, no illegal instructions,
   no unaligned accesses, no out-of-bounds memory accesses);
2. Restores `sp` and every RV32I callee-saved register (`s0..s11`);
3. Returns `a0 = lo32 retVal` (and `a1 = hi32 retVal` for 64-bit return types);
4. Preserves the loaded `.text` bytes untouched in unified memory (`CodeLoaded`);
5. Produces the exact `finalMem` in linear memory (`LinearMemLoaded`); and
6. Leaves all memory outside the bounded stack budget `[sp0 - stackBudget, sp0)` and linear memory
   `[memBase, memBase + orig.memSize)` byte-for-byte unchanged (`MemEqOutside2`).
-/
theorem rust_v2_pipeline_bytes_correct
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8)
    {fi : Nat} {fOrig : FunctionV2} {fplan : Rv32iFuncPlan} {b0Orig : BlockV2}
    {args : List UInt64} {initMem finalMem : List UInt8} {retVal : UInt64} {fuel : Nat}
    {basePc memBase : UInt32} {st0 : MachineState} {stackBudget : Nat}
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_pipeline orig opt cert plan codeBytes = ok true)
    (hfOrig : (liftModuleV2 orig).functions[fi]? = some fOrig)
    (hfp : (liftRv32iPlan plan).funcs[fi]? = some fplan)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v)
    (hEval : evalModuleV2 (liftModuleV2 orig) fi args initMem fuel = .ok (retVal, finalMem))
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + (bytesToList codeBytes.val).length ≤ 4294967296)
    (hMemAlign : memBase.toNat % 4 = 0)
    (hMemBound : memBase.toNat + (liftModuleV2 orig).memSize ≤ 4294967296)
    (hCodeMem : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize))
    (hCode : CodeLoaded st0.mem basePc (bytesToList codeBytes.val))
    (hLin : LinearMemLoaded st0.mem memBase initMem)
    (hPc0 : st0.pc = basePc + UInt32.ofNat fplan.entryIdx * 4)
    (hSpAlign : (readReg st0 regSp).toNat % 16 = 0)
    (hRaAlign : (readReg st0 regRa).toNat % 4 = 0)
    (hRaOut : (readReg st0 regRa).toNat < basePc.toNat ∨
      basePc.toNat + (bytesToList codeBytes.val).length ≤ (readReg st0 regRa).toNat)
    (hBudgetLe : stackBudget ≤ (readReg st0 regSp).toNat)
    (hBudgetPeak : evalFuncV2Peak (planFrameWeight (liftRv32iPlan plan)) (liftModuleV2 orig) fi args initMem fuel ≤ stackBudget)
    (hCodeStack : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hMemStack : MemDisjoint memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hA0 : (liftModuleV2 orig).memSize > 0 → readReg st0 regA0 = memBase)
    (hFlat : let flat := flattenU64Args fOrig b0Orig.params args
             let startReg := if (liftModuleV2 orig).memSize > 0 then regA1 else regA0
             ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) :
    ∃ (steps : Nat) (stFinal : MachineState),
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified (readReg st0 regRa) stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = readReg st0 regRa ∧
      readReg stFinal regSp = readReg st0 regSp ∧
      (∀ r, isCalleeSavedReg r = true → readReg stFinal r = readReg st0 r) ∧
      readReg stFinal regA0 = lo32 retVal ∧
      (fOrig.retTy.is64 = true → readReg stFinal regA1 = hi32 retVal) ∧
      CodeLoaded stFinal.mem basePc (bytesToList codeBytes.val) ∧
      LinearMemLoaded stFinal.mem memBase finalMem ∧
      MemEqOutside2 stFinal.mem st0.mem
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
        memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize) := by
  have ⟨hIr, hRv⟩ := validate_v2_pipeline_refines orig opt cert plan codeBytes hPipe
  have hEvalOpt : evalModuleV2 (liftModuleV2 opt) fi args initMem fuel = .ok (retVal, finalMem) :=
    validateIrOpt_sound _ _ _ hIr fi args initMem fuel hEval
  have hPeakOpt : evalFuncV2Peak (planFrameWeight (liftRv32iPlan plan)) (liftModuleV2 opt) fi args initMem fuel ≤ stackBudget := by
    rw [validateIrOpt_peak_eq _ _ _ _ hIr fi args initMem fuel hEval]; exact hBudgetPeak
  rcases validateIrOpt_func_sig hIr hfOrig hb0Orig with ⟨hMemEq, fOpt, b0Opt, hfOpt, hb0Opt, hRetEq, hPT⟩
  have ⟨hPLenEq, hPTGet⟩ := paramTypesMatch_getElem? hPT
  have hArgsMaskOpt : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Opt.params[j]? = some p → args[j]? = some v → fOpt.valueTypes[p]? = some ty → maskVal ty v = v := by
    intro j p v ty hpOpt hv htyOpt
    have hjLt : j < b0Orig.params.length := by
      have := (List.getElem?_eq_some_iff.mp hpOpt).1; omega
    have hpOrig : b0Orig.params[j]? = some (b0Orig.params[j]'hjLt) := List.getElem?_eq_getElem hjLt
    rcases hPTGet j _ p hpOrig hpOpt with ⟨ty', htyOrig, htyOpt'⟩
    rw [htyOpt] at htyOpt'; cases htyOpt'
    exact hArgsMask j _ v ty hpOrig hv htyOrig
  have hFlatEq : flattenU64Args fOpt b0Opt.params args = flattenU64Args fOrig b0Orig.params args :=
    (flattenU64Args_eq_of_paramTypesMatch args hPT).symm
  have hFlatOpt : let flat := flattenU64Args fOpt b0Opt.params args
      let startReg := if (liftModuleV2 opt).memSize > 0 then regA1 else regA0
      ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w := by
    dsimp only; rw [hFlatEq, ← hMemEq]; exact hFlat
  have hRes := validateRv32iV2_sound hRv hfOpt hfp hb0Opt hArgsMaskOpt hEvalOpt
    hBaseAlign hBaseBound hMemAlign (by rw [← hMemEq]; exact hMemBound)
    (by rw [← hMemEq]; exact hCodeMem) hCode hLin hPc0 hSpAlign hRaAlign hRaOut
    hBudgetLe hPeakOpt hCodeStack (by rw [← hMemEq]; exact hMemStack)
    (by rw [← hMemEq]; exact hA0) hFlatOpt
  rcases hRes with ⟨steps, stFinal, hRun, hPc, hSp, hCallee, hA0R, hA1R, hCodeF, hLinF, hOutF⟩
  exact ⟨steps, stFinal, hRun, hPc, hSp, hCallee, hA0R,
    by rw [hRetEq]; exact hA1R, hCodeF, hLinF, by rw [hMemEq]; exact hOutF⟩

/--
**Target-Independent Call-Depth Corollary (`rust_v2_pipeline_bytes_correct_of_call_depth`).**

Every function accepted by Gate 2 has frame size `≤ 1024` bytes, so reserving
`evalModuleV2CallDepth (liftModuleV2 orig) fi args initMem fuel * 1024` bytes of disjoint stack
suffices regardless of how many loop iterations or branches the execution performs.
-/
theorem rust_v2_pipeline_bytes_correct_of_call_depth
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8)
    {fi : Nat} {fOrig : FunctionV2} {fplan : Rv32iFuncPlan} {b0Orig : BlockV2}
    {args : List UInt64} {initMem finalMem : List UInt8} {retVal : UInt64} {fuel : Nat}
    {basePc memBase : UInt32} {st0 : MachineState} {stackBudget : Nat}
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_pipeline orig opt cert plan codeBytes = ok true)
    (hfOrig : (liftModuleV2 orig).functions[fi]? = some fOrig)
    (hfp : (liftRv32iPlan plan).funcs[fi]? = some fplan)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v)
    (hEval : evalModuleV2 (liftModuleV2 orig) fi args initMem fuel = .ok (retVal, finalMem))
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + (bytesToList codeBytes.val).length ≤ 4294967296)
    (hMemAlign : memBase.toNat % 4 = 0)
    (hMemBound : memBase.toNat + (liftModuleV2 orig).memSize ≤ 4294967296)
    (hCodeMem : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize))
    (hCode : CodeLoaded st0.mem basePc (bytesToList codeBytes.val))
    (hLin : LinearMemLoaded st0.mem memBase initMem)
    (hPc0 : st0.pc = basePc + UInt32.ofNat fplan.entryIdx * 4)
    (hSpAlign : (readReg st0 regSp).toNat % 16 = 0)
    (hRaAlign : (readReg st0 regRa).toNat % 4 = 0)
    (hRaOut : (readReg st0 regRa).toNat < basePc.toNat ∨
      basePc.toNat + (bytesToList codeBytes.val).length ≤ (readReg st0 regRa).toNat)
    (hBudgetLe : stackBudget ≤ (readReg st0 regSp).toNat)
    (hBudgetDepth : evalModuleV2CallDepth (liftModuleV2 orig) fi args initMem fuel * 1024 ≤ stackBudget)
    (hCodeStack : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hMemStack : MemDisjoint memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hA0 : (liftModuleV2 orig).memSize > 0 → readReg st0 regA0 = memBase)
    (hFlat : let flat := flattenU64Args fOrig b0Orig.params args
             let startReg := if (liftModuleV2 orig).memSize > 0 then regA1 else regA0
             ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) :
    ∃ (steps : Nat) (stFinal : MachineState),
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified (readReg st0 regRa) stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = readReg st0 regRa ∧
      readReg stFinal regSp = readReg st0 regSp ∧
      (∀ r, isCalleeSavedReg r = true → readReg stFinal r = readReg st0 r) ∧
      readReg stFinal regA0 = lo32 retVal ∧
      (fOrig.retTy.is64 = true → readReg stFinal regA1 = hi32 retVal) ∧
      CodeLoaded stFinal.mem basePc (bytesToList codeBytes.val) ∧
      LinearMemLoaded stFinal.mem memBase finalMem ∧
      MemEqOutside2 stFinal.mem st0.mem
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
        memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize) := by
  have ⟨hIr, hRv⟩ := validate_v2_pipeline_refines orig opt cert plan codeBytes hPipe
  have hPeakLe : evalFuncV2Peak (planFrameWeight (liftRv32iPlan plan)) (liftModuleV2 orig) fi args initMem fuel ≤ stackBudget := by
    have hD := validateRv32iV2_peakStack_le_callDepth hRv fi args initMem fuel
    rw [validateIrOpt_peak_eq (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert)
      (planFrameWeight (liftRv32iPlan plan)) hIr fi args initMem fuel hEval] at hD
    unfold evalModuleV2CallDepth at hD hBudgetDepth
    rw [validateIrOpt_peak_eq (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert)
      (fun _ => 1) hIr fi args initMem fuel hEval] at hD
    exact Nat.le_trans hD hBudgetDepth
  exact rust_v2_pipeline_bytes_correct orig opt cert plan codeBytes hPipe hfOrig hfp hb0Orig hArgsMask
    hEval hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0
    hSpAlign hRaAlign hRaOut hBudgetLe hPeakLe hCodeStack hMemStack hA0 hFlat

/--
**End-to-End Agreement Between Rust `eval_v2_module` and Verified RV32I Machine Code.**

Composes `rust_v2_pipeline_bytes_correct` with `eval_v2_module_spec`: whenever the extracted Rust
reference evaluator `magnetite_ir_v2::eval_v2_module` produces `Ok out` on `orig` and the extracted
Rust validator `magnetite_v2_validator::validate_v2_pipeline` accepts `(orig, opt, plan, codeBytes)`,
executing the raw RV32I `.text` bytes `codeBytes` under unified memory semantics yields the exact
Rust evaluator output `(out.value, out.mem)`.
-/
theorem rust_v2_pipeline_bytes_correct_of_rust_eval
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8)
    (fi : Std.U32) (args : Slice Std.U64) (initMem : Slice Std.U8) (fuel : Std.U32)
    (out : magnetite_ir_v2.EvalOutcomeV2)
    {fOrig : FunctionV2} {fplan : Rv32iFuncPlan} {b0Orig : BlockV2}
    {basePc memBase : UInt32} {st0 : MachineState} {stackBudget : Nat}
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_pipeline orig opt cert plan codeBytes = ok true)
    (hRustEval : magnetite_ir_v2.eval_v2_module orig fi args initMem fuel = ok (.Ok out))
    (hfOrig : (liftModuleV2 orig).functions[fi.val]? = some fOrig)
    (hfp : (liftRv32iPlan plan).funcs[fi.val]? = some fplan)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → (u64sToList args.val)[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v)
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + (bytesToList codeBytes.val).length ≤ 4294967296)
    (hMemAlign : memBase.toNat % 4 = 0)
    (hMemBound : memBase.toNat + (liftModuleV2 orig).memSize ≤ 4294967296)
    (hCodeMem : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize))
    (hCode : CodeLoaded st0.mem basePc (bytesToList codeBytes.val))
    (hLin : LinearMemLoaded st0.mem memBase (bytesToList initMem.val))
    (hPc0 : st0.pc = basePc + UInt32.ofNat fplan.entryIdx * 4)
    (hSpAlign : (readReg st0 regSp).toNat % 16 = 0)
    (hRaAlign : (readReg st0 regRa).toNat % 4 = 0)
    (hRaOut : (readReg st0 regRa).toNat < basePc.toNat ∨
      basePc.toNat + (bytesToList codeBytes.val).length ≤ (readReg st0 regRa).toNat)
    (hBudgetLe : stackBudget ≤ (readReg st0 regSp).toNat)
    (hBudgetPeak : evalFuncV2Peak (planFrameWeight (liftRv32iPlan plan)) (liftModuleV2 orig)
      fi.val (u64sToList args.val) (bytesToList initMem.val) fuel.val ≤ stackBudget)
    (hCodeStack : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hMemStack : MemDisjoint memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hA0 : (liftModuleV2 orig).memSize > 0 → readReg st0 regA0 = memBase)
    (hFlat : let flat := flattenU64Args fOrig b0Orig.params (u64sToList args.val)
             let startReg := if (liftModuleV2 orig).memSize > 0 then regA1 else regA0
             ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) :
    ∃ (steps : Nat) (stFinal : MachineState),
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified (readReg st0 regRa) stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = readReg st0 regRa ∧
      readReg stFinal regSp = readReg st0 regSp ∧
      (∀ r, isCalleeSavedReg r = true → readReg stFinal r = readReg st0 r) ∧
      readReg stFinal regA0 = lo32 (u64ToUInt64 out.value) ∧
      (fOrig.retTy.is64 = true → readReg stFinal regA1 = hi32 (u64ToUInt64 out.value)) ∧
      CodeLoaded stFinal.mem basePc (bytesToList codeBytes.val) ∧
      LinearMemLoaded stFinal.mem memBase (bytesToList out.mem.val) ∧
      MemEqOutside2 stFinal.mem st0.mem
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
        memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize) :=
  rust_v2_pipeline_bytes_correct orig opt cert plan codeBytes hPipe hfOrig hfp hb0Orig hArgsMask
    (eval_v2_module_spec orig fi args initMem fuel out hRustEval)
    hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0
    hSpAlign hRaAlign hRaOut hBudgetLe hBudgetPeak hCodeStack hMemStack hA0 hFlat

/--
**Static Peak-Stack Corollary for Non-Recursive (Acyclic) Modules.**

When the static call graph rooted at `fi` in `orig` is acyclic, `staticPeakStack` computes a
concrete static upper bound `peakBytes` on active call-stack bytes directly from `orig` and
`plan` — requiring ZERO execution reasoning to discharge the stack-budget hypothesis regardless
of loops or fuel.
-/
theorem rust_v2_pipeline_bytes_correct_of_static_peak
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8)
    {fi peakBytes : Nat} {fOrig : FunctionV2} {fplan : Rv32iFuncPlan} {b0Orig : BlockV2}
    {args : List UInt64} {initMem finalMem : List UInt8} {retVal : UInt64} {fuel : Nat}
    {basePc memBase : UInt32} {st0 : MachineState} {stackBudget : Nat}
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_pipeline orig opt cert plan codeBytes = ok true)
    (hfOrig : (liftModuleV2 orig).functions[fi]? = some fOrig)
    (hfp : (liftRv32iPlan plan).funcs[fi]? = some fplan)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v)
    (hEval : evalModuleV2 (liftModuleV2 orig) fi args initMem fuel = .ok (retVal, finalMem))
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + (bytesToList codeBytes.val).length ≤ 4294967296)
    (hMemAlign : memBase.toNat % 4 = 0)
    (hMemBound : memBase.toNat + (liftModuleV2 orig).memSize ≤ 4294967296)
    (hCodeMem : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize))
    (hCode : CodeLoaded st0.mem basePc (bytesToList codeBytes.val))
    (hLin : LinearMemLoaded st0.mem memBase initMem)
    (hPc0 : st0.pc = basePc + UInt32.ofNat fplan.entryIdx * 4)
    (hSpAlign : (readReg st0 regSp).toNat % 16 = 0)
    (hRaAlign : (readReg st0 regRa).toNat % 4 = 0)
    (hRaOut : (readReg st0 regRa).toNat < basePc.toNat ∨
      basePc.toNat + (bytesToList codeBytes.val).length ≤ (readReg st0 regRa).toNat)
    (hBudgetLe : stackBudget ≤ (readReg st0 regSp).toNat)
    (hStaticPeak : staticPeakStack (planFrameWeight (liftRv32iPlan plan)) (liftModuleV2 orig) fi = some peakBytes)
    (hBudgetStatic : peakBytes ≤ stackBudget)
    (hCodeStack : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hMemStack : MemDisjoint memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hA0 : (liftModuleV2 orig).memSize > 0 → readReg st0 regA0 = memBase)
    (hFlat : let flat := flattenU64Args fOrig b0Orig.params args
             let startReg := if (liftModuleV2 orig).memSize > 0 then regA1 else regA0
             ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) :
    ∃ (steps : Nat) (stFinal : MachineState),
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified (readReg st0 regRa) stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = readReg st0 regRa ∧
      readReg stFinal regSp = readReg st0 regSp ∧
      (∀ r, isCalleeSavedReg r = true → readReg stFinal r = readReg st0 r) ∧
      readReg stFinal regA0 = lo32 retVal ∧
      (fOrig.retTy.is64 = true → readReg stFinal regA1 = hi32 retVal) ∧
      CodeLoaded stFinal.mem basePc (bytesToList codeBytes.val) ∧
      LinearMemLoaded stFinal.mem memBase finalMem ∧
      MemEqOutside2 stFinal.mem st0.mem
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
        memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize) :=
  rust_v2_pipeline_bytes_correct orig opt cert plan codeBytes hPipe hfOrig hfp hb0Orig hArgsMask
    hEval hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0
    hSpAlign hRaAlign hRaOut hBudgetLe
    (Nat.le_trans (evalFuncV2Peak_le_staticPeakStack hStaticPeak args initMem fuel) hBudgetStatic)
    hCodeStack hMemStack hA0 hFlat

/--
**Target-Independent Static Acyclicity Corollary (`rust_v2_pipeline_bytes_correct_of_acyclic`).**

For ANY non-recursive (acyclic) `MiniIR v2` module rooted at `fi` (`(staticCallDepth orig fi).isSome`),
active call depth never exceeds `(liftModuleV2 orig).functions.length`, so reserving
`(liftModuleV2 orig).functions.length * 1024` bytes of disjoint stack ALWAYS suffices — with zero
plan inspection and zero execution reasoning, regardless of loop iteration counts or fuel.
-/
theorem rust_v2_pipeline_bytes_correct_of_acyclic
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8)
    {fi : Nat} {fOrig : FunctionV2} {fplan : Rv32iFuncPlan} {b0Orig : BlockV2}
    {args : List UInt64} {initMem finalMem : List UInt8} {retVal : UInt64} {fuel : Nat}
    {basePc memBase : UInt32} {st0 : MachineState} {stackBudget : Nat}
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_pipeline orig opt cert plan codeBytes = ok true)
    (hfOrig : (liftModuleV2 orig).functions[fi]? = some fOrig)
    (hfp : (liftRv32iPlan plan).funcs[fi]? = some fplan)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v)
    (hEval : evalModuleV2 (liftModuleV2 orig) fi args initMem fuel = .ok (retVal, finalMem))
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + (bytesToList codeBytes.val).length ≤ 4294967296)
    (hMemAlign : memBase.toNat % 4 = 0)
    (hMemBound : memBase.toNat + (liftModuleV2 orig).memSize ≤ 4294967296)
    (hCodeMem : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize))
    (hCode : CodeLoaded st0.mem basePc (bytesToList codeBytes.val))
    (hLin : LinearMemLoaded st0.mem memBase initMem)
    (hPc0 : st0.pc = basePc + UInt32.ofNat fplan.entryIdx * 4)
    (hSpAlign : (readReg st0 regSp).toNat % 16 = 0)
    (hRaAlign : (readReg st0 regRa).toNat % 4 = 0)
    (hRaOut : (readReg st0 regRa).toNat < basePc.toNat ∨
      basePc.toNat + (bytesToList codeBytes.val).length ≤ (readReg st0 regRa).toNat)
    (hBudgetLe : stackBudget ≤ (readReg st0 regSp).toNat)
    (hAcyclic : (staticCallDepth (liftModuleV2 orig) fi).isSome = true)
    (hBudgetFuncs : (liftModuleV2 orig).functions.length * 1024 ≤ stackBudget)
    (hCodeStack : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hMemStack : MemDisjoint memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hA0 : (liftModuleV2 orig).memSize > 0 → readReg st0 regA0 = memBase)
    (hFlat : let flat := flattenU64Args fOrig b0Orig.params args
             let startReg := if (liftModuleV2 orig).memSize > 0 then regA1 else regA0
             ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) :
    ∃ (steps : Nat) (stFinal : MachineState),
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified (readReg st0 regRa) stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = readReg st0 regRa ∧
      readReg stFinal regSp = readReg st0 regSp ∧
      (∀ r, isCalleeSavedReg r = true → readReg stFinal r = readReg st0 r) ∧
      readReg stFinal regA0 = lo32 retVal ∧
      (fOrig.retTy.is64 = true → readReg stFinal regA1 = hi32 retVal) ∧
      CodeLoaded stFinal.mem basePc (bytesToList codeBytes.val) ∧
      LinearMemLoaded stFinal.mem memBase finalMem ∧
      MemEqOutside2 stFinal.mem st0.mem
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
        memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize) :=
  rust_v2_pipeline_bytes_correct_of_call_depth orig opt cert plan codeBytes hPipe hfOrig hfp hb0Orig
    hArgsMask hEval hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0
    hSpAlign hRaAlign hRaOut hBudgetLe
    (Nat.le_trans
      (Nat.mul_le_mul_right 1024 (evalModuleV2CallDepth_le_funcs_len hAcyclic args initMem fuel))
      hBudgetFuncs)
    hCodeStack hMemStack hA0 hFlat

/-! ### Per-Output Concrete Artifact Certificate Theorem -/

/--
Standalone correctness predicate for a concrete emitted RV32I `.text` binary `codeBytes`
implementing entry function `fi` (at instruction index `entryIdx`) of an acyclic `MiniIR v2`
module `orig`, with statically proved peak stack usage `staticPeakBytes`.

Neither the untrusted optimized IR `opt` nor the register-allocation `plan` nor any semantic
stack hypothesis appears in this statement.
-/
def Rv32iV2BytesCorrect (orig : ModuleV2) (fi entryIdx : Nat) (codeBytes : List UInt8)
    (staticPeakBytes : Nat) : Prop :=
  ∃ fOrig b0Orig,
    orig.functions[fi]? = some fOrig ∧
    fOrig.blocks[0]? = some b0Orig ∧
    (∀ (args : List UInt64) (initMem finalMem : List UInt8) (retVal : UInt64) (fuel : Nat)
       (basePc memBase : UInt32) (st0 : MachineState) (stackBudget : Nat),
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
        b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v) →
      evalModuleV2 orig fi args initMem fuel = .ok (retVal, finalMem) →
      basePc.toNat % 4 = 0 →
      basePc.toNat + codeBytes.length ≤ 4294967296 →
      memBase.toNat % 4 = 0 →
      memBase.toNat + orig.memSize ≤ 4294967296 →
      MemDisjoint basePc.toNat (basePc.toNat + codeBytes.length)
        memBase.toNat (memBase.toNat + orig.memSize) →
      CodeLoaded st0.mem basePc codeBytes →
      LinearMemLoaded st0.mem memBase initMem →
      st0.pc = basePc + UInt32.ofNat entryIdx * 4 →
      (readReg st0 regSp).toNat % 16 = 0 →
      (readReg st0 regRa).toNat % 4 = 0 →
      ((readReg st0 regRa).toNat < basePc.toNat ∨
        basePc.toNat + codeBytes.length ≤ (readReg st0 regRa).toNat) →
      stackBudget ≤ (readReg st0 regSp).toNat →
      staticPeakBytes ≤ stackBudget →
      MemDisjoint basePc.toNat (basePc.toNat + codeBytes.length)
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat →
      MemDisjoint memBase.toNat (memBase.toNat + orig.memSize)
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat →
      (orig.memSize > 0 → readReg st0 regA0 = memBase) →
      (let flat := flattenU64Args fOrig b0Orig.params args
       let startReg := if orig.memSize > 0 then regA1 else regA0
       ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) →
      ∃ (steps : Nat) (stFinal : MachineState),
        (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified (readReg st0 regRa) stepFuel st0 = .ok stFinal) ∧
        stFinal.pc = readReg st0 regRa ∧
        readReg stFinal regSp = readReg st0 regSp ∧
        (∀ r, isCalleeSavedReg r = true → readReg stFinal r = readReg st0 r) ∧
        readReg stFinal regA0 = lo32 retVal ∧
        (fOrig.retTy.is64 = true → readReg stFinal regA1 = hi32 retVal) ∧
        CodeLoaded stFinal.mem basePc codeBytes ∧
        LinearMemLoaded stFinal.mem memBase finalMem ∧
        MemEqOutside2 stFinal.mem st0.mem
          ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
          memBase.toNat (memBase.toNat + orig.memSize))

/--
**Per-Output Concrete Artifact Certificate Theorem (`v2_concrete_artifact_correct`).**

Instantiated by generated Lean certificates (`magnetite-cli compile-rv32i-v2 ... --emit-cert`)
for acyclic modules purely via Lean kernel reduction (`rfl`) on `validateIrOpt`, `validateRv32iV2`,
`plan.funcs[fi]?`, and `staticPeakStack`. Because both translation validators and the static
peak-stack check execute directly inside the Lean 4 kernel (and are rechecked by `lean4lean`),
the untrusted optimizer, Rust validator binary, and Charon/Aeneas drop out of the per-artifact
proof (trusting `cert_v2.rs` to faithfully print the Rust `ModuleV2` and `.bin` bytes as Lean
terms).
-/
theorem v2_concrete_artifact_correct
    (orig opt : ModuleV2) (cert : OptCert) (plan : Rv32iPlan) (codeBytes : List UInt8)
    (fi entryIdx staticPeakBytes : Nat)
    (hIr : validateIrOpt orig opt cert = true)
    (hRv : validateRv32iV2 opt plan codeBytes = true)
    (hEntry : (plan.funcs[fi]?).map (·.entryIdx) = some entryIdx)
    (hPeak : staticPeakStack (planFrameWeight plan) orig fi = some staticPeakBytes) :
    Rv32iV2BytesCorrect orig fi entryIdx codeBytes staticPeakBytes := by
  cases hfp : plan.funcs[fi]? with
  | none => simp [hfp] at hEntry
  | some fplan =>
      simp only [hfp, Option.map_some, Option.some.injEq] at hEntry
      subst hEntry
      have hOrigVal : validateModuleV2 orig = true := by
        unfold validateIrOpt at hIr
        simp only [Bool.and_eq_true] at hIr
        exact hIr.1.1.1.1.1.1
      have hFLenEq : orig.functions.length = opt.functions.length := by
        unfold validateIrOpt at hIr
        simp only [Bool.and_eq_true, beq_iff_eq] at hIr
        exact hIr.1.1.2
      have hPlanLen : plan.funcs.length = opt.functions.length := by
        unfold validateRv32iV2 at hRv
        cases hvo : validateModuleV2 opt with
        | false => simp [hvo] at hRv
        | true =>
            simp only [hvo, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRv
            by_cases hne : (plan.funcs.length != opt.functions.length) = true
            · simp [hne] at hRv
            · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
              exact hne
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
        · have hne : (orig.functions[fi]'hfiLtOrig).blocks ≠ [] := by
            intro hnil; simp [hnil] at hEmpty
          exact List.length_pos_of_ne_nil hne
      have hb0Orig : (orig.functions[fi]'hfiLtOrig).blocks[0]? =
          some ((orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty) :=
        List.getElem?_eq_getElem hb0NonEmpty
      refine ⟨orig.functions[fi]'hfiLtOrig, (orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty,
        hfOrig, hb0Orig, ?_⟩
      intro args initMem finalMem retVal fuel basePc memBase st0 stackBudget
        hArgsMask hEval hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0
        hSpAlign hRaAlign hRaOut hBudgetLe hBudgetStatic hCodeStack hMemStack hA0 hFlat
      have hEvalOpt : evalModuleV2 opt fi args initMem fuel = .ok (retVal, finalMem) :=
        validateIrOpt_sound _ _ _ hIr fi args initMem fuel hEval
      have hPeakOpt : evalFuncV2Peak (planFrameWeight plan) opt fi args initMem fuel ≤ stackBudget := by
        rw [validateIrOpt_peak_eq _ _ _ _ hIr fi args initMem fuel hEval]
        exact Nat.le_trans (evalFuncV2Peak_le_staticPeakStack hPeak args initMem fuel) hBudgetStatic
      rcases validateIrOpt_func_sig hIr hfOrig hb0Orig with ⟨hMemEq, fOpt, b0Opt, hfOpt, hb0Opt, hRetEq, hPT⟩
      have ⟨hPLenEq, hPTGet⟩ := paramTypesMatch_getElem? hPT
      have hArgsMaskOpt : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
          b0Opt.params[j]? = some p → args[j]? = some v → fOpt.valueTypes[p]? = some ty → maskVal ty v = v := by
        intro j p v ty hpOpt hv htyOpt
        have hjLt : j < ((orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty).params.length := by
          have := (List.getElem?_eq_some_iff.mp hpOpt).1; omega
        have hpOrig : ((orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty).params[j]? =
            some (((orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty).params[j]'hjLt) :=
          List.getElem?_eq_getElem hjLt
        rcases hPTGet j _ p hpOrig hpOpt with ⟨ty', htyOrig, htyOpt'⟩
        rw [htyOpt] at htyOpt'; cases htyOpt'
        exact hArgsMask j _ v ty hpOrig hv htyOrig
      have hFlatEq : flattenU64Args fOpt b0Opt.params args =
          flattenU64Args (orig.functions[fi]'hfiLtOrig)
            ((orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty).params args :=
        (flattenU64Args_eq_of_paramTypesMatch args hPT).symm
      have hFlatOpt : let flat := flattenU64Args fOpt b0Opt.params args
          let startReg := if opt.memSize > 0 then regA1 else regA0
          ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w := by
        dsimp only; rw [hFlatEq, ← hMemEq]; exact hFlat
      have hRes := validateRv32iV2_sound hRv hfOpt hfp hb0Opt hArgsMaskOpt hEvalOpt
        hBaseAlign hBaseBound hMemAlign (by rw [← hMemEq]; exact hMemBound)
        (by rw [← hMemEq]; exact hCodeMem) hCode hLin hPc0 hSpAlign hRaAlign hRaOut
        hBudgetLe hPeakOpt hCodeStack (by rw [← hMemEq]; exact hMemStack)
        (by rw [← hMemEq]; exact hA0) hFlatOpt
      rcases hRes with ⟨steps, stFinal, hRun, hPc, hSp, hCallee, hA0R, hA1R, hCodeF, hLinF, hOutF⟩
      exact ⟨steps, stFinal, hRun, hPc, hSp, hCallee, hA0R,
        by rw [hRetEq]; exact hA1R, hCodeF, hLinF, by rw [hMemEq]; exact hOutF⟩

private theorem foldl_max_ge_init (fs : List Rv32iFuncPlan) (init : Nat) :
    init ≤ fs.foldl (fun acc fp => max acc fp.frameBytes) init := by
  induction fs generalizing init with
  | nil => exact Nat.le_refl _
  | cons fp rest ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_ge_mem {fs : List Rv32iFuncPlan} {fp : Rv32iFuncPlan}
    (hmem : fp ∈ fs) (init : Nat) :
    fp.frameBytes ≤ fs.foldl (fun acc x => max acc x.frameBytes) init := by
  induction fs generalizing init with
  | nil => cases hmem
  | cons x rest ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init rest _)
      · exact ih hrest _

theorem planFrameWeight_le_planMaxFrameBytes (plan : Rv32iPlan) {fi : Nat}
    (hfi : fi < plan.funcs.length) :
    planFrameWeight plan fi ≤ planMaxFrameBytes plan := by
  unfold planFrameWeight planMaxFrameBytes
  rw [List.getElem?_eq_getElem hfi]
  exact foldl_max_ge_mem (List.getElem_mem hfi) 0

/--
Standalone correctness predicate for a concrete emitted RV32I `.text` binary `codeBytes`
implementing a (possibly recursive) `MiniIR v2` module `orig` at entry function `fi`
(`entryIdx`), parameterised by runtime active call depth multiplied by the plan's exact
maximum frame size `maxFrameBytes`.

Recursive modules receive this conditional call-depth stack bound (dischargeable from a fuel
bound via `evalModuleV2CallDepth_le_fuel`), rather than a static stack bound.
-/
def Rv32iV2RecursiveBytesCorrect (orig : ModuleV2) (fi entryIdx : Nat) (codeBytes : List UInt8)
    (maxFrameBytes : Nat) : Prop :=
  ∃ fOrig b0Orig,
    orig.functions[fi]? = some fOrig ∧
    fOrig.blocks[0]? = some b0Orig ∧
    (∀ (args : List UInt64) (initMem finalMem : List UInt8) (retVal : UInt64) (fuel : Nat)
       (basePc memBase : UInt32) (st0 : MachineState) (stackBudget : Nat),
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
        b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v) →
      evalModuleV2 orig fi args initMem fuel = .ok (retVal, finalMem) →
      basePc.toNat % 4 = 0 →
      basePc.toNat + codeBytes.length ≤ 4294967296 →
      memBase.toNat % 4 = 0 →
      memBase.toNat + orig.memSize ≤ 4294967296 →
      MemDisjoint basePc.toNat (basePc.toNat + codeBytes.length)
        memBase.toNat (memBase.toNat + orig.memSize) →
      CodeLoaded st0.mem basePc codeBytes →
      LinearMemLoaded st0.mem memBase initMem →
      st0.pc = basePc + UInt32.ofNat entryIdx * 4 →
      (readReg st0 regSp).toNat % 16 = 0 →
      (readReg st0 regRa).toNat % 4 = 0 →
      ((readReg st0 regRa).toNat < basePc.toNat ∨
        basePc.toNat + codeBytes.length ≤ (readReg st0 regRa).toNat) →
      stackBudget ≤ (readReg st0 regSp).toNat →
      evalModuleV2CallDepth orig fi args initMem fuel * maxFrameBytes ≤ stackBudget →
      MemDisjoint basePc.toNat (basePc.toNat + codeBytes.length)
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat →
      MemDisjoint memBase.toNat (memBase.toNat + orig.memSize)
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat →
      (orig.memSize > 0 → readReg st0 regA0 = memBase) →
      (let flat := flattenU64Args fOrig b0Orig.params args
       let startReg := if orig.memSize > 0 then regA1 else regA0
       ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) →
      ∃ (steps : Nat) (stFinal : MachineState),
        (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified (readReg st0 regRa) stepFuel st0 = .ok stFinal) ∧
        stFinal.pc = readReg st0 regRa ∧
        readReg stFinal regSp = readReg st0 regSp ∧
        (∀ r, isCalleeSavedReg r = true → readReg stFinal r = readReg st0 r) ∧
        readReg stFinal regA0 = lo32 retVal ∧
        (fOrig.retTy.is64 = true → readReg stFinal regA1 = hi32 retVal) ∧
        CodeLoaded stFinal.mem basePc codeBytes ∧
        LinearMemLoaded stFinal.mem memBase finalMem ∧
        MemEqOutside2 stFinal.mem st0.mem
          ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
          memBase.toNat (memBase.toNat + orig.memSize))

/--
**Per-Output Depth-Parameterised Certificate Theorem for Recursive Modules.**

Instantiated by generated Lean certificates for recursive modules via pure kernel reduction
(`rfl`) on `validateIrOpt`, `validateRv32iV2`, `plan.funcs[fi]?`, and `planMaxFrameBytes`.
Uses the exact maximum frame size `maxFrameBytes` across `plan` rather than the blanket 1024-byte
upper bound.
-/
theorem v2_concrete_recursive_artifact_correct
    (orig opt : ModuleV2) (cert : OptCert) (plan : Rv32iPlan) (codeBytes : List UInt8)
    (fi entryIdx maxFrameBytes : Nat)
    (hIr : validateIrOpt orig opt cert = true)
    (hRv : validateRv32iV2 opt plan codeBytes = true)
    (hEntry : (plan.funcs[fi]?).map (·.entryIdx) = some entryIdx)
    (hMaxFrame : planMaxFrameBytes plan = maxFrameBytes) :
    Rv32iV2RecursiveBytesCorrect orig fi entryIdx codeBytes maxFrameBytes := by
  cases hfp : plan.funcs[fi]? with
  | none => simp [hfp] at hEntry
  | some fplan =>
      simp only [hfp, Option.map_some, Option.some.injEq] at hEntry
      subst hEntry
      have hOrigVal : validateModuleV2 orig = true := by
        unfold validateIrOpt at hIr
        simp only [Bool.and_eq_true] at hIr
        exact hIr.1.1.1.1.1.1
      have hFLenEq : orig.functions.length = opt.functions.length := by
        unfold validateIrOpt at hIr
        simp only [Bool.and_eq_true, beq_iff_eq] at hIr
        exact hIr.1.1.2
      have hPlanLen : plan.funcs.length = opt.functions.length := by
        unfold validateRv32iV2 at hRv
        cases hvo : validateModuleV2 opt with
        | false => simp [hvo] at hRv
        | true =>
            simp only [hvo, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRv
            by_cases hne : (plan.funcs.length != opt.functions.length) = true
            · simp [hne] at hRv
            · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
              exact hne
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
        · have hne : (orig.functions[fi]'hfiLtOrig).blocks ≠ [] := by
            intro hnil; simp [hnil] at hEmpty
          exact List.length_pos_of_ne_nil hne
      have hb0Orig : (orig.functions[fi]'hfiLtOrig).blocks[0]? =
          some ((orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty) :=
        List.getElem?_eq_getElem hb0NonEmpty
      refine ⟨orig.functions[fi]'hfiLtOrig, (orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty,
        hfOrig, hb0Orig, ?_⟩
      intro args initMem finalMem retVal fuel basePc memBase st0 stackBudget
        hArgsMask hEval hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0
        hSpAlign hRaAlign hRaOut hBudgetLe hBudgetDepth hCodeStack hMemStack hA0 hFlat
      have hEvalOpt : evalModuleV2 opt fi args initMem fuel = .ok (retVal, finalMem) :=
        validateIrOpt_sound _ _ _ hIr fi args initMem fuel hEval
      have hPeakOpt : evalFuncV2Peak (planFrameWeight plan) opt fi args initMem fuel ≤ stackBudget := by
        rw [validateIrOpt_peak_eq _ _ _ _ hIr fi args initMem fuel hEval]
        have hBound : ∀ i, i < orig.functions.length → planFrameWeight plan i ≤ maxFrameBytes := by
          intro i hi
          rw [← hMaxFrame]
          exact planFrameWeight_le_planMaxFrameBytes plan (by omega)
        exact Nat.le_trans
          (evalFuncV2Peak_le_callDepth_mul hBound fi args initMem fuel)
          hBudgetDepth
      rcases validateIrOpt_func_sig hIr hfOrig hb0Orig with ⟨hMemEq, fOpt, b0Opt, hfOpt, hb0Opt, hRetEq, hPT⟩
      have ⟨hPLenEq, hPTGet⟩ := paramTypesMatch_getElem? hPT
      have hArgsMaskOpt : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
          b0Opt.params[j]? = some p → args[j]? = some v → fOpt.valueTypes[p]? = some ty → maskVal ty v = v := by
        intro j p v ty hpOpt hv htyOpt
        have hjLt : j < ((orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty).params.length := by
          have := (List.getElem?_eq_some_iff.mp hpOpt).1; omega
        have hpOrig : ((orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty).params[j]? =
            some (((orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty).params[j]'hjLt) :=
          List.getElem?_eq_getElem hjLt
        rcases hPTGet j _ p hpOrig hpOpt with ⟨ty', htyOrig, htyOpt'⟩
        rw [htyOpt] at htyOpt'; cases htyOpt'
        exact hArgsMask j _ v ty hpOrig hv htyOrig
      have hFlatEq : flattenU64Args fOpt b0Opt.params args =
          flattenU64Args (orig.functions[fi]'hfiLtOrig)
            ((orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty).params args :=
        (flattenU64Args_eq_of_paramTypesMatch args hPT).symm
      have hFlatOpt : let flat := flattenU64Args fOpt b0Opt.params args
          let startReg := if opt.memSize > 0 then regA1 else regA0
          ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w := by
        dsimp only; rw [hFlatEq, ← hMemEq]; exact hFlat
      have hRes := validateRv32iV2_sound hRv hfOpt hfp hb0Opt hArgsMaskOpt hEvalOpt
        hBaseAlign hBaseBound hMemAlign (by rw [← hMemEq]; exact hMemBound)
        (by rw [← hMemEq]; exact hCodeMem) hCode hLin hPc0 hSpAlign hRaAlign hRaOut
        hBudgetLe hPeakOpt hCodeStack (by rw [← hMemEq]; exact hMemStack)
        (by rw [← hMemEq]; exact hA0) hFlatOpt
      rcases hRes with ⟨steps, stFinal, hRun, hPc, hSp, hCallee, hA0R, hA1R, hCodeF, hLinF, hOutF⟩
      exact ⟨steps, stFinal, hRun, hPc, hSp, hCallee, hA0R,
        by rw [hRetEq]; exact hA1R, hCodeF, hLinF, by rw [hMemEq]; exact hOutF⟩

/-! ## End-to-End Trap-Endpoint Theorems (`TermV2.trap` → inline `jal x0, 0`) -/

/--
**End-to-End Trap Preservation for the Extracted Rust `validate_v2_pipeline`.**

Whenever `magnetite_v2_validator::validate_v2_pipeline` returns `ok true` and
`evalModuleV2 (liftModuleV2 orig) fi args initMem fuel = .error .trapped` within the peak active
call-stack budget, executing the exact raw `.text` bytes `codeBytes` reaches a 4-byte-aligned
`trapPc` strictly inside `[basePc, basePc + codeBytes.length)` holding `0x0000006F` (`jal x0, 0`),
preserves `.text` and memory outside stack and linear memory, and spins cleanly forever at `trapPc`.
-/
theorem rust_v2_pipeline_bytes_trapped
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8)
    (fi : Nat) (fOrig : FunctionV2) (fplan : Rv32iFuncPlan) (b0Orig : BlockV2)
    (args : List UInt64) (initMem : List UInt8) (fuel : Nat)
    (basePc memBase : UInt32) (st0 : MachineState) (stackBudget : Nat)
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_pipeline
      orig opt cert plan codeBytes = ok true)
    (hfOrig : (liftModuleV2 orig).functions[fi]? = some fOrig)
    (hfp : (liftRv32iPlan plan).funcs[fi]? = some fplan)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v)
    (hEval : evalModuleV2 (liftModuleV2 orig) fi args initMem fuel = .error .trapped)
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + (bytesToList codeBytes.val).length ≤ 4294967296)
    (hMemAlign : memBase.toNat % 4 = 0)
    (hMemBound : memBase.toNat + (liftModuleV2 orig).memSize ≤ 4294967296)
    (hCodeMem : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize))
    (hCode : CodeLoaded st0.mem basePc (bytesToList codeBytes.val))
    (hLin : LinearMemLoaded st0.mem memBase initMem)
    (hPc0 : st0.pc = basePc + UInt32.ofNat fplan.entryIdx * 4)
    (hSpAlign : (readReg st0 regSp).toNat % 16 = 0)
    (hRaAlign : (readReg st0 regRa).toNat % 4 = 0)
    (hBudgetLe : stackBudget ≤ (readReg st0 regSp).toNat)
    (hBudgetPeak : evalFuncV2Peak (planFrameWeight (liftRv32iPlan plan))
      (liftModuleV2 orig) fi args initMem fuel ≤ stackBudget)
    (hCodeStack : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hMemStack : MemDisjoint memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hA0 : (liftModuleV2 orig).memSize > 0 → readReg st0 regA0 = memBase)
    (hFlat : let flat := flattenU64Args fOrig b0Orig.params args
             let startReg := if (liftModuleV2 orig).memSize > 0 then regA1 else regA0
             ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) :
    ∃ (steps : Nat) (trapPc : UInt32) (stFinal : MachineState),
      trapPc.toNat % 4 = 0 ∧
      basePc.toNat ≤ trapPc.toNat ∧
      trapPc.toNat + 4 ≤ basePc.toNat + (bytesToList codeBytes.val).length ∧
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified trapPc stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = trapPc ∧
      CodeLoaded stFinal.mem basePc (bytesToList codeBytes.val) ∧
      MemEqOutside2 stFinal.mem st0.mem
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
        memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize) ∧
      readWordLE stFinal.mem trapPc = some 0x0000006F ∧
      decodeInstr 0x0000006F = some (.jal regZero 0) ∧
      stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 } := by
  have ⟨hIr, hRv⟩ := validate_v2_pipeline_refines orig opt cert plan codeBytes hPipe
  have hEvalOpt := validateIrOpt_sound_trapped _ _ _ hIr fi args initMem fuel hEval
  have hPeakOpt : evalFuncV2Peak (planFrameWeight (liftRv32iPlan plan))
      (liftModuleV2 opt) fi args initMem fuel ≤ stackBudget := by
    rw [validateIrOpt_peak_eq_trapped _ _ _ _ hIr fi args initMem fuel hEval]; exact hBudgetPeak
  rcases validateIrOpt_func_sig hIr hfOrig hb0Orig with ⟨hMemEq, fOpt, b0Opt, hfOpt, hb0Opt, _, hPT⟩
  have ⟨hPLenEq, hPTGet⟩ := paramTypesMatch_getElem? hPT
  have hArgsMaskOpt : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Opt.params[j]? = some p → args[j]? = some v → fOpt.valueTypes[p]? = some ty → maskVal ty v = v := by
    intro j p v ty hpOpt hv htyOpt
    have hjLt : j < b0Orig.params.length := by
      have := (List.getElem?_eq_some_iff.mp hpOpt).1; omega
    have hpOrig : b0Orig.params[j]? = some (b0Orig.params[j]'hjLt) := List.getElem?_eq_getElem hjLt
    rcases hPTGet j _ p hpOrig hpOpt with ⟨ty', htyOrig, htyOpt'⟩
    rw [htyOpt] at htyOpt'; cases htyOpt'
    exact hArgsMask j _ v ty hpOrig hv htyOrig
  have hFlatEq := (flattenU64Args_eq_of_paramTypesMatch args hPT).symm
  have hFlatOpt : let flat := flattenU64Args fOpt b0Opt.params args
      let startReg := if (liftModuleV2 opt).memSize > 0 then regA1 else regA0
      ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w := by
    dsimp only; rw [hFlatEq, ← hMemEq]; exact hFlat
  rcases validateRv32iV2_sound_trapped hRv hfOpt hfp hb0Opt hArgsMaskOpt hEvalOpt
      hBaseAlign hBaseBound hMemAlign (by rw [← hMemEq]; exact hMemBound)
      (by rw [← hMemEq]; exact hCodeMem) hCode hLin hPc0 hSpAlign hRaAlign
      hBudgetLe hPeakOpt hCodeStack (by rw [← hMemEq]; exact hMemStack)
      (by rw [← hMemEq]; exact hA0) hFlatOpt with
    ⟨steps, trapPc, stFinal, hTAl, hTLo, hTHi, hUntil, hTPc, hTCode, hTOut, hTWord, hTDec, hTPark⟩
  exact ⟨steps, trapPc, stFinal, hTAl, hTLo, hTHi, hUntil, hTPc, hTCode, by rw [hMemEq]; exact hTOut,
    hTWord, hTDec, hTPark⟩

/-- Trap-endpoint specialization using the target-independent call-depth bound
    `evalModuleV2CallDepth * 1024 ≤ stackBudget`. -/
theorem rust_v2_pipeline_bytes_trapped_of_call_depth
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8)
    (fi : Nat) (fOrig : FunctionV2) (fplan : Rv32iFuncPlan) (b0Orig : BlockV2)
    (args : List UInt64) (initMem : List UInt8) (fuel : Nat)
    (basePc memBase : UInt32) (st0 : MachineState) (stackBudget : Nat)
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_pipeline
      orig opt cert plan codeBytes = ok true)
    (hfOrig : (liftModuleV2 orig).functions[fi]? = some fOrig)
    (hfp : (liftRv32iPlan plan).funcs[fi]? = some fplan)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v)
    (hEval : evalModuleV2 (liftModuleV2 orig) fi args initMem fuel = .error .trapped)
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + (bytesToList codeBytes.val).length ≤ 4294967296)
    (hMemAlign : memBase.toNat % 4 = 0)
    (hMemBound : memBase.toNat + (liftModuleV2 orig).memSize ≤ 4294967296)
    (hCodeMem : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize))
    (hCode : CodeLoaded st0.mem basePc (bytesToList codeBytes.val))
    (hLin : LinearMemLoaded st0.mem memBase initMem)
    (hPc0 : st0.pc = basePc + UInt32.ofNat fplan.entryIdx * 4)
    (hSpAlign : (readReg st0 regSp).toNat % 16 = 0)
    (hRaAlign : (readReg st0 regRa).toNat % 4 = 0)
    (hBudgetLe : stackBudget ≤ (readReg st0 regSp).toNat)
    (hBudgetDepth : evalModuleV2CallDepth (liftModuleV2 orig) fi args initMem fuel * 1024 ≤ stackBudget)
    (hCodeStack : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hMemStack : MemDisjoint memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hA0 : (liftModuleV2 orig).memSize > 0 → readReg st0 regA0 = memBase)
    (hFlat : let flat := flattenU64Args fOrig b0Orig.params args
             let startReg := if (liftModuleV2 orig).memSize > 0 then regA1 else regA0
             ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) :
    ∃ (steps : Nat) (trapPc : UInt32) (stFinal : MachineState),
      trapPc.toNat % 4 = 0 ∧
      basePc.toNat ≤ trapPc.toNat ∧
      trapPc.toNat + 4 ≤ basePc.toNat + (bytesToList codeBytes.val).length ∧
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified trapPc stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = trapPc ∧
      CodeLoaded stFinal.mem basePc (bytesToList codeBytes.val) ∧
      MemEqOutside2 stFinal.mem st0.mem
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
        memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize) ∧
      readWordLE stFinal.mem trapPc = some 0x0000006F ∧
      decodeInstr 0x0000006F = some (.jal regZero 0) ∧
      stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 } := by
  have ⟨hIr, hRv⟩ := validate_v2_pipeline_refines orig opt cert plan codeBytes hPipe
  have hFLenEq : (liftModuleV2 orig).functions.length = (liftModuleV2 opt).functions.length := by
    unfold validateIrOpt at hIr; simp only [Bool.and_eq_true, beq_iff_eq] at hIr; exact hIr.1.1.2
  have hPeakLe : evalFuncV2Peak (planFrameWeight (liftRv32iPlan plan))
      (liftModuleV2 orig) fi args initMem fuel ≤ stackBudget := by
    rw [← validateIrOpt_peak_eq_trapped _ _ _ _ hIr fi args initMem fuel hEval]
    have hOptEv := validateIrOpt_sound_trapped _ _ _ hIr fi args initMem fuel hEval
    have hCallLe := validateRv32iV2_peakStack_le_callDepth hRv fi args initMem fuel
    have hDepthEq : evalModuleV2CallDepth (liftModuleV2 opt) fi args initMem fuel =
        evalModuleV2CallDepth (liftModuleV2 orig) fi args initMem fuel :=
      validateIrOpt_peak_eq_trapped _ _ _ (fun _ => 1) hIr fi args initMem fuel hEval
    rw [hDepthEq] at hCallLe
    exact Nat.le_trans hCallLe hBudgetDepth
  exact rust_v2_pipeline_bytes_trapped orig opt cert plan codeBytes fi fOrig fplan b0Orig
    args initMem fuel basePc memBase st0 stackBudget hPipe hfOrig hfp hb0Orig hArgsMask hEval
    hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0 hSpAlign hRaAlign
    hBudgetLe hPeakLe hCodeStack hMemStack hA0 hFlat

/-- Trap-endpoint specialization using `staticPeakStack` on any acyclic call graph. -/
theorem rust_v2_pipeline_bytes_trapped_of_static_peak
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8)
    (fi : Nat) (fOrig : FunctionV2) (fplan : Rv32iFuncPlan) (b0Orig : BlockV2)
    (args : List UInt64) (initMem : List UInt8) (fuel : Nat)
    (basePc memBase : UInt32) (st0 : MachineState) (stackBudget peakBytes : Nat)
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_pipeline
      orig opt cert plan codeBytes = ok true)
    (hfOrig : (liftModuleV2 orig).functions[fi]? = some fOrig)
    (hfp : (liftRv32iPlan plan).funcs[fi]? = some fplan)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v)
    (hEval : evalModuleV2 (liftModuleV2 orig) fi args initMem fuel = .error .trapped)
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + (bytesToList codeBytes.val).length ≤ 4294967296)
    (hMemAlign : memBase.toNat % 4 = 0)
    (hMemBound : memBase.toNat + (liftModuleV2 orig).memSize ≤ 4294967296)
    (hCodeMem : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize))
    (hCode : CodeLoaded st0.mem basePc (bytesToList codeBytes.val))
    (hLin : LinearMemLoaded st0.mem memBase initMem)
    (hPc0 : st0.pc = basePc + UInt32.ofNat fplan.entryIdx * 4)
    (hSpAlign : (readReg st0 regSp).toNat % 16 = 0)
    (hRaAlign : (readReg st0 regRa).toNat % 4 = 0)
    (hBudgetLe : stackBudget ≤ (readReg st0 regSp).toNat)
    (hStatic : staticPeakStack (planFrameWeight (liftRv32iPlan plan)) (liftModuleV2 orig) fi = some peakBytes)
    (hPeakLeBudget : peakBytes ≤ stackBudget)
    (hCodeStack : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hMemStack : MemDisjoint memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hA0 : (liftModuleV2 orig).memSize > 0 → readReg st0 regA0 = memBase)
    (hFlat : let flat := flattenU64Args fOrig b0Orig.params args
             let startReg := if (liftModuleV2 orig).memSize > 0 then regA1 else regA0
             ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) :
    ∃ (steps : Nat) (trapPc : UInt32) (stFinal : MachineState),
      trapPc.toNat % 4 = 0 ∧
      basePc.toNat ≤ trapPc.toNat ∧
      trapPc.toNat + 4 ≤ basePc.toNat + (bytesToList codeBytes.val).length ∧
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified trapPc stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = trapPc ∧
      CodeLoaded stFinal.mem basePc (bytesToList codeBytes.val) ∧
      MemEqOutside2 stFinal.mem st0.mem
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
        memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize) ∧
      readWordLE stFinal.mem trapPc = some 0x0000006F ∧
      decodeInstr 0x0000006F = some (.jal regZero 0) ∧
      stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 } :=
  rust_v2_pipeline_bytes_trapped orig opt cert plan codeBytes fi fOrig fplan b0Orig
    args initMem fuel basePc memBase st0 stackBudget hPipe hfOrig hfp hb0Orig hArgsMask hEval
    hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0 hSpAlign hRaAlign
    hBudgetLe (Nat.le_trans (evalFuncV2Peak_le_staticPeakStack hStatic args initMem fuel) hPeakLeBudget)
    hCodeStack hMemStack hA0 hFlat

/-- End-to-end trap agreement with the extracted Rust reference evaluator `eval_v2_module`. -/
theorem rust_v2_pipeline_bytes_trapped_of_rust_eval
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8)
    (fi : Std.U32) (fOrig : FunctionV2) (fplan : Rv32iFuncPlan) (b0Orig : BlockV2)
    (args : Slice Std.U64) (initMem : Slice Std.U8) (fuel : Std.U32)
    (basePc memBase : UInt32) (st0 : MachineState) (stackBudget : Nat)
    (hPipe : magnetite_ir_v2.magnetite_v2_validator.validate_v2_pipeline
      orig opt cert plan codeBytes = ok true)
    (hfOrig : (liftModuleV2 orig).functions[fi.val]? = some fOrig)
    (hfp : (liftRv32iPlan plan).funcs[fi.val]? = some fplan)
    (hb0Orig : fOrig.blocks[0]? = some b0Orig)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0Orig.params[j]? = some p → (u64sToList args.val)[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v)
    (hRustEval : magnetite_ir_v2.eval_v2_module orig fi args initMem fuel = ok (.Err .Trapped))
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + (bytesToList codeBytes.val).length ≤ 4294967296)
    (hMemAlign : memBase.toNat % 4 = 0)
    (hMemBound : memBase.toNat + (liftModuleV2 orig).memSize ≤ 4294967296)
    (hCodeMem : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize))
    (hCode : CodeLoaded st0.mem basePc (bytesToList codeBytes.val))
    (hLin : LinearMemLoaded st0.mem memBase (bytesToList initMem.val))
    (hPc0 : st0.pc = basePc + UInt32.ofNat fplan.entryIdx * 4)
    (hSpAlign : (readReg st0 regSp).toNat % 16 = 0)
    (hRaAlign : (readReg st0 regRa).toNat % 4 = 0)
    (hBudgetLe : stackBudget ≤ (readReg st0 regSp).toNat)
    (hBudgetPeak : evalFuncV2Peak (planFrameWeight (liftRv32iPlan plan))
      (liftModuleV2 orig) fi.val (u64sToList args.val) (bytesToList initMem.val) fuel.val ≤ stackBudget)
    (hCodeStack : MemDisjoint basePc.toNat (basePc.toNat + (bytesToList codeBytes.val).length)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hMemStack : MemDisjoint memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize)
      ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat)
    (hA0 : (liftModuleV2 orig).memSize > 0 → readReg st0 regA0 = memBase)
    (hFlat : let flat := flattenU64Args fOrig b0Orig.params (u64sToList args.val)
             let startReg := if (liftModuleV2 orig).memSize > 0 then regA1 else regA0
             ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) :
    ∃ (steps : Nat) (trapPc : UInt32) (stFinal : MachineState),
      trapPc.toNat % 4 = 0 ∧
      basePc.toNat ≤ trapPc.toNat ∧
      trapPc.toNat + 4 ≤ basePc.toNat + (bytesToList codeBytes.val).length ∧
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified trapPc stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = trapPc ∧
      CodeLoaded stFinal.mem basePc (bytesToList codeBytes.val) ∧
      MemEqOutside2 stFinal.mem st0.mem
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
        memBase.toNat (memBase.toNat + (liftModuleV2 orig).memSize) ∧
      readWordLE stFinal.mem trapPc = some 0x0000006F ∧
      decodeInstr 0x0000006F = some (.jal regZero 0) ∧
      stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 } :=
  rust_v2_pipeline_bytes_trapped orig opt cert plan codeBytes fi.val fOrig fplan b0Orig
    (u64sToList args.val) (bytesToList initMem.val) fuel.val basePc memBase st0 stackBudget
    hPipe hfOrig hfp hb0Orig hArgsMask (eval_v2_module_trapped_spec orig fi args initMem fuel hRustEval)
    hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0 hSpAlign hRaAlign
    hBudgetLe hBudgetPeak hCodeStack hMemStack hA0 hFlat

/-- Pure-spec trap predicate for concrete artifacts (used by boot images and per-output certificates). -/
def Rv32iV2BytesTrapped (orig : ModuleV2) (fi entryIdx : Nat) (codeBytes : List UInt8)
    (peakBytes : Nat) : Prop :=
  ∃ fOrig b0Orig,
    orig.functions[fi]? = some fOrig ∧
    fOrig.blocks[0]? = some b0Orig ∧
    (∀ (args : List UInt64) (initMem : List UInt8) (fuel : Nat)
       (basePc memBase : UInt32) (st0 : MachineState) (stackBudget : Nat),
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
        b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v) →
      evalModuleV2 orig fi args initMem fuel = .error .trapped →
      basePc.toNat % 4 = 0 →
      basePc.toNat + codeBytes.length ≤ 4294967296 →
      memBase.toNat % 4 = 0 →
      memBase.toNat + orig.memSize ≤ 4294967296 →
      MemDisjoint basePc.toNat (basePc.toNat + codeBytes.length)
        memBase.toNat (memBase.toNat + orig.memSize) →
      CodeLoaded st0.mem basePc codeBytes →
      LinearMemLoaded st0.mem memBase initMem →
      st0.pc = basePc + UInt32.ofNat entryIdx * 4 →
      (readReg st0 regSp).toNat % 16 = 0 →
      (readReg st0 regRa).toNat % 4 = 0 →
      stackBudget ≤ (readReg st0 regSp).toNat →
      peakBytes ≤ stackBudget →
      MemDisjoint basePc.toNat (basePc.toNat + codeBytes.length)
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat →
      MemDisjoint memBase.toNat (memBase.toNat + orig.memSize)
        ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat →
      (orig.memSize > 0 → readReg st0 regA0 = memBase) →
      (let flat := flattenU64Args fOrig b0Orig.params args
       let startReg := if orig.memSize > 0 then regA1 else regA0
       ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w) →
      ∃ (steps : Nat) (trapPc : UInt32) (stFinal : MachineState),
        trapPc.toNat % 4 = 0 ∧
        basePc.toNat ≤ trapPc.toNat ∧
        trapPc.toNat + 4 ≤ basePc.toNat + codeBytes.length ∧
        (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified trapPc stepFuel st0 = .ok stFinal) ∧
        stFinal.pc = trapPc ∧
        CodeLoaded stFinal.mem basePc codeBytes ∧
        MemEqOutside2 stFinal.mem st0.mem
          ((readReg st0 regSp).toNat - stackBudget) (readReg st0 regSp).toNat
          memBase.toNat (memBase.toNat + orig.memSize) ∧
        readWordLE stFinal.mem trapPc = some 0x0000006F ∧
        decodeInstr 0x0000006F = some (.jal regZero 0) ∧
        stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 })

/-- Per-output concrete artifact trap-endpoint theorem. -/
theorem v2_concrete_artifact_trapped
    (orig opt : ModuleV2) (cert : OptCert) (plan : Rv32iPlan) (codeBytes : List UInt8)
    (fi entryIdx peakBytes : Nat)
    (hIr : validateIrOpt orig opt cert = true)
    (hRv : validateRv32iV2 opt plan codeBytes = true)
    (hEntry : (plan.funcs[fi]?).map (·.entryIdx) = some entryIdx)
    (hStatic : staticPeakStack (planFrameWeight plan) orig fi = some peakBytes) :
    Rv32iV2BytesTrapped orig fi entryIdx codeBytes peakBytes := by
  cases hfp : plan.funcs[fi]? with
  | none => simp [hfp] at hEntry
  | some fplan =>
      simp only [hfp, Option.map_some, Option.some.injEq] at hEntry
      subst hEntry
      have hOrigVal : validateModuleV2 orig = true := by
        unfold validateIrOpt at hIr; simp only [Bool.and_eq_true] at hIr; exact hIr.1.1.1.1.1.1
      have hFLenEq : orig.functions.length = opt.functions.length := by
        unfold validateIrOpt at hIr; simp only [Bool.and_eq_true, beq_iff_eq] at hIr; exact hIr.1.1.2
      have hPlanLen : plan.funcs.length = opt.functions.length := by
        unfold validateRv32iV2 at hRv
        cases hvo : validateModuleV2 opt with
        | false => simp [hvo] at hRv
        | true =>
            simp only [hvo, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRv
            by_cases hne : (plan.funcs.length != opt.functions.length) = true
            · simp [hne] at hRv
            · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne; exact hne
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
        · exact List.length_pos_of_ne_nil (fun hnil => by simp [hnil] at hEmpty)
      have hb0Orig : (orig.functions[fi]'hfiLtOrig).blocks[0]? =
          some ((orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty) :=
        List.getElem?_eq_getElem hb0NonEmpty
      refine ⟨orig.functions[fi]'hfiLtOrig, (orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty,
        hfOrig, hb0Orig, ?_⟩
      intro args initMem fuel basePc memBase st0 stackBudget
        hArgsMask hEval hBaseAlign hBaseBound hMemAlign hMemBound hCodeMem hCode hLin hPc0
        hSpAlign hRaAlign hBudgetLe hPeakLeBudget hCodeStack hMemStack hA0 hFlat
      have hEvalOpt := validateIrOpt_sound_trapped _ _ _ hIr fi args initMem fuel hEval
      have hPeakOpt : evalFuncV2Peak (planFrameWeight plan) opt fi args initMem fuel ≤ stackBudget := by
        rw [validateIrOpt_peak_eq_trapped _ _ _ _ hIr fi args initMem fuel hEval]
        exact Nat.le_trans (evalFuncV2Peak_le_staticPeakStack hStatic args initMem fuel) hPeakLeBudget
      rcases validateIrOpt_func_sig hIr hfOrig hb0Orig with ⟨hMemEq, fOpt, b0Opt, hfOpt, hb0Opt, _, hPT⟩
      have ⟨hPLenEq, hPTGet⟩ := paramTypesMatch_getElem? hPT
      have hArgsMaskOpt : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
          b0Opt.params[j]? = some p → args[j]? = some v → fOpt.valueTypes[p]? = some ty → maskVal ty v = v := by
        intro j p v ty hpOpt hv htyOpt
        have hjLt : j < ((orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty).params.length := by
          have := (List.getElem?_eq_some_iff.mp hpOpt).1; omega
        have hpOrig : ((orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty).params[j]? =
            some (((orig.functions[fi]'hfiLtOrig).blocks[0]'hb0NonEmpty).params[j]'hjLt) :=
          List.getElem?_eq_getElem hjLt
        rcases hPTGet j _ p hpOrig hpOpt with ⟨ty', htyOrig, htyOpt'⟩
        rw [htyOpt] at htyOpt'; cases htyOpt'
        exact hArgsMask j _ v ty hpOrig hv htyOrig
      have hFlatEq := (flattenU64Args_eq_of_paramTypesMatch args hPT).symm
      have hFlatOpt : let flat := flattenU64Args fOpt b0Opt.params args
          let startReg := if opt.memSize > 0 then regA1 else regA0
          ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg st0 (startReg + k) = w := by
        dsimp only; rw [hFlatEq, ← hMemEq]; exact hFlat
      rcases validateRv32iV2_sound_trapped hRv hfOpt hfp hb0Opt hArgsMaskOpt hEvalOpt
          hBaseAlign hBaseBound hMemAlign (by rw [← hMemEq]; exact hMemBound)
          (by rw [← hMemEq]; exact hCodeMem) hCode hLin hPc0 hSpAlign hRaAlign
          hBudgetLe hPeakOpt hCodeStack (by rw [← hMemEq]; exact hMemStack)
          (by rw [← hMemEq]; exact hA0) hFlatOpt with
        ⟨steps, trapPc, stFinal, hTAl, hTLo, hTHi, hUntil, hTPc, hTCode, hTOut, hTWord, hTDec, hTPark⟩
      exact ⟨steps, trapPc, stFinal, hTAl, hTLo, hTHi, hUntil, hTPc, hTCode, by rw [hMemEq]; exact hTOut,
        hTWord, hTDec, hTPark⟩

end Magnetite.Proofs.Rv32iV2EndToEnd
