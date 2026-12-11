import Magnetite.Proofs.Rv32iRefinement
import Magnetite.Proofs.Rv32iEncodeRoundTrip
import Magnetite.Proofs.Rv32iSemanticPreservation
import Magnetite.Proofs.EvalRefinement

/-!
# End-to-End Verification Theorems for the Rust RV32I Native Machine-Code Backend

## What is assumed, and what is not claimed

The theorems below are only as strong as the following, none of which they prove:

* **Extraction.** Charon and Aeneas translate `crates/magnetite-rv32i-core` and
  `crates/magnetite-ir` faithfully, and the Aeneas Lean library models Rust scalars, `Vec`,
  and slices correctly. `scripts/extract-rust.sh --check` only rules out drift between
  the Rust source and `Magnetite.Extracted.MagnetiteCore`.
* **Resource exhaustion.** The extracted model has unbounded stack and heap. The Rust functions
  recurse on `Expr`, and the well-formedness check runs before the node-count limit, so a
  sufficiently deep input overflows the native stack and aborts instead of returning `Err`.
  Allocation failure likewise aborts. "Never panics" here means: in the Aeneas model.
  `magnetite_ir::eval_module` also builds its local vector before checking its size, so its
  refinement assumes `param_count + local_count` fits in `usize`; this always holds for
  supported RV32I modules (at most 20 locals).
* **Specifications.** `Magnetite.MiniIR.Spec` and `Magnetite.Rv32i.{Syntax,Encode,Semantics}`
  are hand-written models of MiniIR v1 and the RV32I base integer ISA (RISC-V Unprivileged ISA
  Specification v20191213, 32-bit registers `x0..x31`, 4-byte aligned little-endian instruction
  words, unified von Neumann byte-addressed little-endian memory where instruction fetch and
  data loads/stores share `st.mem`). They are not mechanically derived from the official Sail
  specification. Only the base RV32I instructions are modeled (no M/A/F/D/C extensions, CSRs,
  traps beyond the modeled fault cases, or MMIO). Execution theorems explicitly require the
  stack frame `[initSp - frameBytes, initSp)` to be disjoint from the loaded `.text` range
  `[basePc, basePc + code.length)`.
* **Proof checking.** The Lean kernel is sound. `lean4lean` rechecks the `Magnetite.*` modules
  only; the Aeneas library, Mathlib, and Lean core are taken from their compiled `.olean` files.
* **Build.** `rustc`, LLVM, and the linker compile the Rust source correctly.
* **Deployment.** Whatever executes the emitted bytes (silicon CPU, microarchitecture, simulator,
  ELF loader, startup code, linker script, stack allocator, interrupt/DMA isolation) is outside
  the theorem. The theorem applies only to the exact emitted raw `.text` bytes; any unverified
  post-processing (re-assembling, linker relaxation, binary rewriting) invalidates the guarantee
  unless the resulting final bytes are separately verified. The optional relocatable ELF32 object
  (`ET_REL`) emitted by `magnetite-cli` carries the exact unmodified `.text` bytes in its `.text`
  section and exports the function symbol for linking with caller/startup code; the ELF container
  itself is not formally verified. Dual-engine runtime tests against the pinned official RISC-V
  Sail reference simulator (`sail-riscv` v0.17), `rrs-lib`, and `riscv-decode` are compatibility
  evidence, not proof.

Not claimed: that the bounded instruction count gives a worst-case execution time (WCET) on
pipelined/cached hardware; that the DAL-A branch-traceability table by itself constitutes DO-178C
certification credit or MC/DC coverage; or that executing on an emulator proves hardware compliance.

## Structure

Composes:
1. Direct Aeneas implementation refinement on `magnetite_rv32i_core::compile_module_with_config`
   (`Magnetite.Proofs.Rv32iRefinement`)
2. Complete RV32I 32-bit instruction encoder/decoder round-trip across all 6 formats R/I/S/B/U/J
   (`Magnetite.Proofs.Rv32iEncodeRoundTrip`)
3. RV32I byte-level operational semantics, ILP32 ABI preservation (`sp`, `ra`, `s0..s11`),
   bounded stack-frame isolation (`[initSp - frameBytes, initSp)`), bounded instruction count,
   DAL-A branch traceability (`branchTable`), and semantic preservation
   (`Magnetite.Proofs.Rv32iSemanticPreservation`)
4. Refinement of the Rust reference evaluator `magnetite_ir::eval_module` to
   `MiniIR.evalModule` (`Magnetite.Proofs.EvalRefinement`)

Every theorem targets the final emitted RV32I machine-code `.text` byte vector produced directly
by the extracted Rust compiler core — never stopping at `.s` assembly text.
-/

namespace Magnetite.Proofs.Rv32iEndToEnd

open Aeneas Aeneas.Std Result
open magnetite_ir.magnetite_rv32i_core
open Magnetite.MiniIR
open Magnetite.Rv32i
open Magnetite.Rv32i.Encode
open Magnetite.Rv32i.Semantics
open Magnetite.Rv32i.Compiler
open Magnetite.Proofs.Rv32iEncodeRoundTrip
open Magnetite.Proofs.Rv32iSemanticPreservation
open Magnetite.Proofs.RustRefinement
open Magnetite.Proofs.Rv32iRefinement
open Magnetite.Proofs.EvalRefinement

/--
  End-to-end semantic specification for a concrete RV32I `.text` byte sequence `code`,
  stack frame size `frameBytes`, and DAL-A branch-traceability table `branchTable`
  compiled from a supported MiniIR module `irMod` with single function `f`.
-/
def Rv32iBytesCorrect
    (irMod : MiniIR.Module) (f : MiniIR.Function)
    (code : List UInt8) (frameBytes : Nat)
    (branchTable : List Magnetite.Rv32i.BranchTraceEntry) : Prop :=
  frameBytes % 16 = 0 ∧
  frameBytes ≤ 336 ∧
  code.length % 4 = 0 ∧
  code.length ≤ 4096 ∧
  ∃ prog : List Instr,
    decodeProgram code = some prog ∧
    (∀ i ∈ prog, i.wf) ∧
    prog.length * 4 = code.length ∧
    branchTable.length = ifCount f.body ∧
    (∀ k (hk : k < branchTable.length), branchTable[k].ifIndex = k) ∧
    (∀ entry ∈ branchTable,
      entry.beqPcOffset % 4 = 0 ∧
      entry.elsePcOffset % 4 = 0 ∧
      entry.joinPcOffset % 4 = 0 ∧
      entry.beqPcOffset + 8 ≤ entry.elsePcOffset ∧
      entry.elsePcOffset ≤ entry.joinPcOffset ∧
      entry.joinPcOffset ≤ code.length ∧
      (fetchWordAt code entry.beqPcOffset >>= decodeInstr) =
        some (.beq regA0 regZero (UInt32.ofNat (entry.elsePcOffset - entry.beqPcOffset))) ∧
      (fetchWordAt code (entry.elsePcOffset - 4) >>= decodeInstr) =
        some (.jal regZero (UInt32.ofNat (entry.joinPcOffset - (entry.elsePcOffset - 4))))) ∧
    ∀ (args : List UInt32) (basePc initSp ra : UInt32) (st0 : MachineState)
      (hargsLen : args.length = f.paramCount),
      basePc.toNat % 4 = 0 →
      basePc.toNat + code.length < 4294967296 →
      initSp.toNat % 16 = 0 →
      frameBytes ≤ initSp.toNat →
      (initSp.toNat ≤ basePc.toNat ∨ basePc.toNat + code.length ≤ initSp.toNat - frameBytes) →
      CodeLoaded st0.mem basePc code →
      ra.toNat % 4 = 0 →
      (ra.toNat < basePc.toNat ∨ basePc.toNat + code.length ≤ ra.toNat) →
      st0.pc = basePc →
      readReg st0 regSp = initSp →
      readReg st0 regRa = ra →
      (∀ k (hk : k < f.paramCount), readReg st0 (10 + k) = args[k]'(by omega)) →
      ∃ res stFinal,
        MiniIR.evalModule irMod args = some res ∧
        runUntilPcUnified ra (prog.length + 1) st0 = .ok stFinal ∧
        stFinal.pc = ra ∧
        readReg stFinal regA0 = res ∧
        readReg stFinal regSp = initSp ∧
        readReg stFinal regRa = ra ∧
        (∀ r ∈ calleeSavedRegs, readReg stFinal r = readReg st0 r) ∧
        (∀ addr : UInt32,
          (addr.toNat < initSp.toNat - frameBytes ∨ initSp.toNat ≤ addr.toNat) →
          stFinal.mem addr = st0.mem addr) ∧
        CodeLoaded stFinal.mem basePc code ∧
        stFinal.steps ≤ st0.steps + prog.length

/--
  Helper: any artifact produced by the Lean reference compiler `compileToRv32i` satisfies
  the complete binary-to-execution and DAL-A branch-traceability theorem `Rv32iBytesCorrect`.
-/
theorem compileToRv32i_correct
    (irMod : MiniIR.Module) (f : MiniIR.Function) (spec : CompiledRv32iSpec)
    (hf : irMod.functions = [f])
    (hcomp : compileToRv32i irMod = some spec) :
    Rv32iBytesCorrect irMod f spec.codeBytes spec.frameBytes spec.branchTable := by
  rcases compileToRv32i_instrs_wf irMod spec hcomp with ⟨hwf, hdec⟩
  rcases branchTable_sound_and_complete irMod f spec hf hcomp with ⟨hbtLen, hbtIdx, hbtSound⟩
  have hcodeLen : spec.codeBytes.length = spec.instrs.length * 4 := by
    rcases compileToRv32i_eq_some hcomp with ⟨_, _, _, _, _, _, _, rfl⟩
    exact encodeProgram_length _
  have hbounds : spec.frameBytes % 16 = 0 ∧ spec.frameBytes ≤ 336 ∧ spec.codeBytes.length ≤ 4096 := by
    rcases compileToRv32i_eq_some hcomp with ⟨f', bi, _, _, hf', hsf, hce, rfl⟩
    rw [hf] at hf'; injection hf' with hfeq; subst hfeq
    rcases hsf with ⟨_, hp, hl, _, _, hnod, hstk, _⟩
    simp only [maxParams, maxExtraLocals, maxStackDepth, rv32iMaxExprNodes] at hp hl hnod hstk
    have hfb := computeFrameBytes_props (f.paramCount + f.localCount) (stackDepth f.body) (by omega) (by omega)
    have hpro := compilePrologue_length f.paramCount f.localCount
      (computeFrameBytes (f.paramCount + f.localCount) (stackDepth f.body)) hp
    have hbi := compileExpr_length (f.paramCount + f.localCount) 0 f.body bi hce
    have hepi := compileEpilogue_length (computeFrameBytes (f.paramCount + f.localCount) (stackDepth f.body))
    have hbd := exprInstrCount_bound f.body
    have hlen := encodeProgram_length
      (compilePrologue f.paramCount f.localCount (computeFrameBytes (f.paramCount + f.localCount) (stackDepth f.body)) ++
       bi ++ compileEpilogue (computeFrameBytes (f.paramCount + f.localCount) (stackDepth f.body)))
    simp only [List.length_append] at hlen
    dsimp only
    exact ⟨hfb.1, hfb.2.2, by omega⟩
  refine ⟨hbounds.1, hbounds.2.1, by omega, hbounds.2.2,
          spec.instrs, hdec, hwf, hcodeLen.symm, hbtLen, hbtIdx, hbtSound, ?_⟩
  intro args basePc initSp ra st0 hargsLen hbaseAlign hbaseBound hspAlign hspRoom hdisj hload
        hraAlign hraOut hpc0 hsp0 hra0 hargsRegs
  exact rv32i_compiled_exec_unified_correct irMod f spec args basePc initSp ra st0 hf hcomp
    hargsLen hbaseAlign hbaseBound hspAlign hspRoom hdisj hload hraAlign hraOut hpc0 hsp0 hra0 hargsRegs

/--
  Main Milestone 2 Theorem — End-to-End Correctness of the Rust RV32I Backend Core:
  For EVERY Rust `magnetite_ir::Module` `m` and `Rv32iConfig` `cfg` satisfying
  `ValidRv32iConfig (toRv32iConfig cfg)` and `SupportedRv32iModule (toIRModule m)` (with function `f`),
  calling the Aeneas-extracted Rust compiler `magnetite_rv32i_core::compile_module_with_config m cfg`:
  1. terminates without panicking and returns `Ok(compiled)`;
  2. emits a compact, 4-byte-aligned RV32I `.text` binary (`≤ 4096` bytes) with a 16-byte-aligned
     stack frame (`≤ 336` bytes);
  3. decodes cleanly under the RV32I binary instruction grammar into well-formed instructions;
  4. emits an exact DAL-A branch-traceability table mapping every `Expr::IfElse` node to its
     emitted `beq` and join `jal` PC offsets in `compiled.code_bytes`;
  5. on EVERY admitted input `args`, aligned `basePc`, 16-byte-aligned `initSp`, and return
     address `ra` outside `.text`, executes directly on the raw emitted `.text` bytes without
     trapping, terminates within `prog.length` instructions, reaches `pc = ra`, returns
     `a0 = MiniIR.evalModule (toIRModule m) args`, restores `sp`, `ra`, and all 12 callee-saved
     registers `s0..s11`, and touches ONLY its bounded stack frame `[initSp - frameBytes, initSp)`.
-/
theorem rust_rv32i_end_to_end_correct
    (m : magnetite_ir.Module) (cfg : magnetite_ir.magnetite_rv32i_core.Rv32iConfig) (f : MiniIR.Function)
    (hcfg : ValidRv32iConfig (toRv32iConfig cfg))
    (hsupp : SupportedRv32iModule (toIRModule m))
    (hf : (toIRModule m).functions = [f]) :
    ∃ compiled,
      compile_module_with_config m cfg = ok (.Ok compiled) ∧
      Rv32iBytesCorrect (toIRModule m) f
        (bytesToList compiled.code_bytes.val)
        compiled.frame_bytes.val
        (toBranchTraceList compiled.branch_table.val) := by
  rcases result_eq_ok_of_spec (compile_module_with_config_spec m cfg) with ⟨r, hrEq, hrSpec⟩
  cases r with
  | Err err =>
      exact False.elim (hrSpec ⟨hcfg, hsupp⟩)
  | Ok compiled =>
      rcases hrSpec with ⟨_, _, spec, hcomp, hbytes, hfb, hbt⟩
      refine ⟨compiled, hrEq, ?_⟩
      rw [hbytes, hfb, hbt]
      exact compileToRv32i_correct (toIRModule m) f spec hf hcomp

/--
  Explicit Rejection of Unsupported Inputs and Configurations:
  For EVERY Rust `magnetite_ir::Module` `m` and `Rv32iConfig` `cfg` outside the declared
  RV32I supported domain or pinned configuration, `compile_module_with_config m cfg` terminates
  without panicking and explicitly returns `Err(err)`.
-/
theorem rust_rv32i_rejects_unsupported
    (m : magnetite_ir.Module) (cfg : magnetite_ir.magnetite_rv32i_core.Rv32iConfig)
    (hunsupp : ¬ (ValidRv32iConfig (toRv32iConfig cfg) ∧ SupportedRv32iModule (toIRModule m))) :
    ∃ err, compile_module_with_config m cfg = ok (.Err err) := by
  rcases result_eq_ok_of_spec (compile_module_with_config_spec m cfg) with ⟨r, hrEq, hrSpec⟩
  cases r with
  | Err err =>
      exact ⟨err, hrEq⟩
  | Ok compiled =>
      exact False.elim (hunsupp ⟨hrSpec.1, hrSpec.2.1⟩)

/--
  Exact Supported-Domain Completeness and Soundness (`↔` characterization) directly on
  the Rust RV32I compiler core `compile_module_with_config`.
-/
theorem rust_rv32i_supported_iff
    (m : magnetite_ir.Module) (cfg : magnetite_ir.magnetite_rv32i_core.Rv32iConfig) :
    (∃ compiled, compile_module_with_config m cfg = ok (.Ok compiled)) ↔
    (ValidRv32iConfig (toRv32iConfig cfg) ∧ SupportedRv32iModule (toIRModule m)) := by
  constructor
  · rintro ⟨compiled, hok⟩
    rcases result_eq_ok_of_spec (compile_module_with_config_spec m cfg) with ⟨r, hrEq, hrSpec⟩
    rw [hok] at hrEq
    have hEq := Result.ok_injective hrEq
    subst hEq
    exact ⟨hrSpec.1, hrSpec.2.1⟩
  · rintro ⟨hcfg, hsupp⟩
    rcases result_eq_ok_of_spec (compile_module_with_config_spec m cfg) with ⟨r, hrEq, hrSpec⟩
    cases r with
    | Err err => exact False.elim (hrSpec ⟨hcfg, hsupp⟩)
    | Ok compiled => exact ⟨compiled, hrEq⟩

/--
  Evaluator refinement specialized to RV32I-supported modules (at most 20 locals, always fits in `usize`).
-/
theorem eval_module_spec_of_supported_rv32i (m : magnetite_ir.Module) (args : Slice Std.U32)
    (hsupp : SupportedRv32iModule (toIRModule m)) :
    magnetite_ir.eval_module m args ⦃ res =>
      EvalAgrees res (evalModule (toIRModule m) (u32sToList args.val)) ⦄ := by
  apply eval_module_spec
  intro f hf
  rcases hsupp with ⟨_, _, f', hf', _, hpar, hloc, _⟩
  have hfs : (toIRModule m).functions = [toIRFunction f] := by simp [toIRModule, hf]
  rw [hfs] at hf'
  injection hf' with hfeq
  subst hfeq
  have hpar' : f.param_count.val ≤ 4 := hpar
  have hloc' : f.local_count.val ≤ 16 := hloc
  have hu32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  have hu64 : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> omega

/--
  Agreement of the Compiled RV32I Artifact with the Rust Reference Evaluator:
  For EVERY RV32I-supported Rust `magnetite_ir::Module` `m` and admitted Rust argument slice `args`,
  the Aeneas-extracted Rust evaluator `magnetite_ir::eval_module m args` terminates with `Ok(v)`,
  and executing the raw RV32I `.text` bytes emitted by `compile_module_with_config m cfg` under the
  ILP32 calling convention terminates at `pc = ra` with `a0 = v`, restoring `sp`, `ra`, and `s0..s11`
  and isolating all memory outside `[initSp - frame_bytes, initSp)`.
-/
theorem rust_rv32i_agrees_with_rust_evaluator
    (m : magnetite_ir.Module) (cfg : magnetite_ir.magnetite_rv32i_core.Rv32iConfig) (f : MiniIR.Function)
    (args : Slice Std.U32) (basePc initSp ra : UInt32) (st0 : MachineState)
    (hcfg : ValidRv32iConfig (toRv32iConfig cfg))
    (hsupp : SupportedRv32iModule (toIRModule m))
    (hf : (toIRModule m).functions = [f])
    (hargs : args.val.length = f.paramCount)
    (hbaseAlign : basePc.toNat % 4 = 0)
    (hbaseBound : basePc.toNat + 4096 < 4294967296)
    (hspAlign : initSp.toNat % 16 = 0)
    (hspRoom : 336 ≤ initSp.toNat)
    (hdisj : initSp.toNat ≤ basePc.toNat ∨ basePc.toNat + 4096 ≤ initSp.toNat - 336)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : ra.toNat < basePc.toNat ∨ basePc.toNat + 4096 ≤ ra.toNat)
    (hpc0 : st0.pc = basePc)
    (hsp0 : readReg st0 regSp = initSp)
    (hra0 : readReg st0 regRa = ra)
    (hargsRegs : ∀ k (hk : k < f.paramCount), readReg st0 (10 + k) = (u32sToList args.val)[k]'(by simp [u32sToList, hargs]; exact hk)) :
    ∃ compiled v prog,
      compile_module_with_config m cfg = ok (.Ok compiled) ∧
      magnetite_ir.eval_module m args = ok (.Ok v) ∧
      decodeProgram (bytesToList compiled.code_bytes.val) = some prog ∧
      (CodeLoaded st0.mem basePc (bytesToList compiled.code_bytes.val) →
        ∃ stFinal,
          runUntilPcUnified ra (prog.length + 1) st0 = .ok stFinal ∧
          stFinal.pc = ra ∧
          readReg stFinal regA0 = u32ToUInt32 v ∧
          readReg stFinal regSp = initSp ∧
          readReg stFinal regRa = ra ∧
          (∀ r ∈ calleeSavedRegs, readReg stFinal r = readReg st0 r) ∧
          (∀ addr : UInt32,
            (addr.toNat < initSp.toNat - compiled.frame_bytes.val ∨ initSp.toNat ≤ addr.toNat) →
            stFinal.mem addr = st0.mem addr) ∧
          CodeLoaded stFinal.mem basePc (bytesToList compiled.code_bytes.val) ∧
          stFinal.steps ≤ st0.steps + prog.length) := by
  rcases rust_rv32i_end_to_end_correct m cfg f hcfg hsupp hf with
    ⟨compiled, hcomp, _, hfbLe, _, hcodeLe, prog, hdec, _, _, _, _, _, hall⟩
  have hlen : (u32sToList args.val).length = f.paramCount := by simp [u32sToList, hargs]
  rcases result_eq_ok_of_spec (eval_module_spec_of_supported_rv32i m args hsupp) with ⟨r, hrEq, hrSpec⟩
  have hevalSome : ∃ res, MiniIR.evalModule (toIRModule m) (u32sToList args.val) = some res :=
    evalModule_total (toIRModule m) f (u32sToList args.val)
      (supportedRv32i_implies_supportedMiniIR (toIRModule m) hsupp) hf hlen
  rcases hevalSome with ⟨res0, heval0⟩
  cases r with
  | Err err => simp [EvalAgrees, heval0] at hrSpec
  | Ok v =>
      have hv0 : res0 = u32ToUInt32 v := by simpa [EvalAgrees, heval0] using hrSpec
      refine ⟨compiled, v, prog, hcomp, hrEq, hdec, fun hload => ?_⟩
      rcases hall (u32sToList args.val) basePc initSp ra st0 hlen hbaseAlign (by omega)
          hspAlign (by omega) (by omega) hload hraAlign (by omega) hpc0 hsp0 hra0 hargsRegs with
        ⟨res, stFinal, heval, hrun, hpcF, ha0F, hspF, hraF, hcsF, hmemF, hloadF, hstepsF⟩
      rw [heval0] at heval; injection heval with hresEq; subst hresEq; rw [hv0] at ha0F
      exact ⟨stFinal, hrun, hpcF, ha0F, hspF, hraF, hcsF, hmemF, hloadF, hstepsF⟩

/--
  Per-Output RV32I Artifact Certificate Binding Theorem:
  Binds a concrete Rust input IR module `m`, concrete `Rv32iConfig` `cfg`, exact emitted
  `.text` bytes `artifactBytes`, exact `artifactFrameBytes`, and exact DAL-A
  `artifactBranchTable` directly to:
  1. the extracted Rust compiler `compile_module_with_config m cfg` producing those exact outputs, and
  2. `Rv32iBytesCorrect` (decoding, DAL-A branch traceability, termination, ILP32 ABI & stack
     isolation, and MiniIR semantic agreement on all admitted inputs) on `artifactBytes`.
-/
theorem rust_rv32i_concrete_artifact_correct
    (m : magnetite_ir.Module) (cfg : magnetite_ir.magnetite_rv32i_core.Rv32iConfig) (f : MiniIR.Function)
    (artifactBytes : List UInt8) (artifactFrameBytes : Nat)
    (artifactBranchTable : List Magnetite.Rv32i.BranchTraceEntry)
    (hcfg : ValidRv32iConfig (toRv32iConfig cfg))
    (hf : (toIRModule m).functions = [f])
    (hspec : (compileToRv32i (toIRModule m)).map (fun s => (s.codeBytes, s.frameBytes, s.branchTable)) =
             some (artifactBytes, artifactFrameBytes, artifactBranchTable)) :
    (∃ compiled,
      compile_module_with_config m cfg = ok (.Ok compiled) ∧
      bytesToList compiled.code_bytes.val = artifactBytes ∧
      compiled.frame_bytes.val = artifactFrameBytes ∧
      toBranchTraceList compiled.branch_table.val = artifactBranchTable) ∧
    Rv32iBytesCorrect (toIRModule m) f artifactBytes artifactFrameBytes artifactBranchTable := by
  cases hcomp : compileToRv32i (toIRModule m) with
  | none => simp [hcomp] at hspec
  | some spec =>
      simp only [hcomp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hspec
      rcases hspec with ⟨hbytesEq, hfbEq, hbtEq⟩
      have hsupp : SupportedRv32iModule (toIRModule m) :=
        (compileToRv32i_isSome_iff (toIRModule m)).mp (by simp [hcomp])
      rcases result_eq_ok_of_spec (compile_module_with_config_spec m cfg) with ⟨r, hrEq, hrSpec⟩
      cases r with
      | Err err =>
          exact False.elim (hrSpec ⟨hcfg, hsupp⟩)
      | Ok compiled =>
          rcases hrSpec with ⟨_, _, spec', hcomp', hcb, hfb, hbt⟩
          rw [hcomp] at hcomp'
          injection hcomp' with hsEq
          subst hsEq
          rw [hbytesEq] at hcb
          rw [hfbEq] at hfb
          rw [hbtEq] at hbt
          refine ⟨⟨compiled, hrEq, hcb, hfb, hbt⟩, ?_⟩
          rw [← hbytesEq, ← hfbEq, ← hbtEq]
          exact compileToRv32i_correct (toIRModule m) f spec hf hcomp

end Magnetite.Proofs.Rv32iEndToEnd
