import Magnetite.AArch64.V2BootImageSpec
import Magnetite.Proofs.AArch64V2EncodeRoundTrip
import Magnetite.Proofs.AArch64V2Validator
import Magnetite.Proofs.V2OptValidator

/-!
# Soundness Proof for Standalone Bootable AArch64 (`A64`) Flat Images (`AArch64V2BootImage`)

Proves that whenever `buildAArch64V2BootImage orig opt cert plan codeBytes cfg = some bootImg`,
loading the flat image `bootImg.imageBytes = startup_stub ++ codeBytes` verbatim at
`cfg.imageBase` and starting execution directly at reset (`st0.pc = cfg.imageBase`, with
arbitrary reset registers `st0.regs`), with 64-bit entry arguments loaded little-endian at
`cfg.argsBase` and initial linear memory loaded at `cfg.memBase`, composes the startup stub
execution with `validateIrOpt_sound` and `validateAArch64V2_sound` (or `_trapped`) to reach
`haltPc = cfg.imageBase + haltOffset` (or a trapping `b .` instruction inside `codeBytes`)
cleanly with:
* `x0 = retVal`;
* `sp = cfg.stackTop`;
* `LinearMemLoaded stFinal.mem cfg.memBase finalMem`;
* `CodeLoaded stFinal.mem cfg.imageBase bootImg.imageBytes` (entire flat image unchanged);
* `MemEqOutside2` preserving all memory outside `[stackTop - stackBudget, stackTop)` and
  `[memBase, memBase + orig.memSize)`;
* clean forever-parking at `haltPc` / `trapPc` (`stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 }`).

Standard Lean axioms only (no `sorry`, no `admit`, no `native_decide`, no `bv_decide`).
-/

namespace Magnetite.Proofs.AArch64V2BootImage

open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.AArch64
open Magnetite.AArch64.Encode
open Magnetite.AArch64.Semantics
open Magnetite.AArch64.V2ValidatorSpec
open Magnetite.AArch64.V2BootImageSpec
open Magnetite.Proofs.AArch64V2EncodeRoundTrip
open Magnetite.Proofs.AArch64V2Validator
open Magnetite.Proofs.V2OptValidator

/-! ## 1. Entry Arguments, Frame Weight & Boot-Image Correctness Predicates -/

/-- Entry 64-bit arguments are stored little-endian in unified memory starting at `argsBase`. -/
def ArgsLoadedA64 (mem : Memory) (argsBase : UInt64) (args : List UInt64) : Prop :=
  ∀ k (hk : k < args.length),
    readDWordLE mem (argsBase + UInt64.ofNat (8 * k)) = some args[k]

/-- Per-function stack-frame weight from an `AArch64Plan` (alias for `planFrameWeightA64`). -/
abbrev bootPlanFrameWeightA64 (plan : AArch64Plan) (fi : Nat) : Nat :=
  planFrameWeightA64 plan fi

/-- Standalone reset-to-halt correctness predicate for a concrete bootable AArch64 flat image
    `imageBytes` loaded at `cfg.imageBase` with halt instruction (`b .`) at `cfg.imageBase + haltOffset`. -/
def AArch64V2BootImageCorrect (orig : ModuleV2) (cfg : AArch64BootImageConfig)
    (imageBytes : List UInt8) (haltOffset : Nat) : Prop :=
  ∃ fOrig b0Orig,
    orig.functions[orig.entryFunc]? = some fOrig ∧
    fOrig.blocks[0]? = some b0Orig ∧
    haltOffset + 4 ≤ imageBytes.length ∧
    (∀ (args : List UInt64) (initMem finalMem : List UInt8) (retVal : UInt64) (fuel : Nat)
       (st0 : MachineState),
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
        b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v) →
      evalModuleV2 orig orig.entryFunc args initMem fuel = .ok (retVal, finalMem) →
      CodeLoaded st0.mem cfg.imageBase imageBytes →
      ArgsLoadedA64 st0.mem cfg.argsBase args →
      LinearMemLoaded st0.mem cfg.memBase initMem →
      st0.pc = cfg.imageBase →
      let haltPc := cfg.imageBase + UInt64.ofNat haltOffset
      ∃ (steps : Nat) (stFinal : MachineState),
        (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified haltPc stepFuel st0 = .ok stFinal) ∧
        stFinal.pc = haltPc ∧
        stFinal.sp = cfg.stackTop ∧
        readRegZr stFinal regX0 = retVal ∧
        CodeLoaded stFinal.mem cfg.imageBase imageBytes ∧
        LinearMemLoaded stFinal.mem cfg.memBase finalMem ∧
        MemEqOutside2 stFinal.mem st0.mem
          (cfg.stackTop.toNat - cfg.stackBudget.toNat) cfg.stackTop.toNat
          cfg.memBase.toNat (cfg.memBase.toNat + orig.memSize) ∧
        stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 })

/-- Standalone reset-to-trap correctness predicate for a concrete bootable AArch64 flat image
    `imageBytes` loaded at `cfg.imageBase` with halt instruction at `cfg.imageBase + haltOffset`. -/
def AArch64V2BootImageTrapped (orig : ModuleV2) (cfg : AArch64BootImageConfig)
    (imageBytes : List UInt8) (stubBytesLen haltOffset : Nat) : Prop :=
  ∃ fOrig b0Orig,
    orig.functions[orig.entryFunc]? = some fOrig ∧
    fOrig.blocks[0]? = some b0Orig ∧
    haltOffset + 4 ≤ stubBytesLen ∧
    stubBytesLen ≤ imageBytes.length ∧
    (∀ (args : List UInt64) (initMem : List UInt8) (fuel : Nat) (st0 : MachineState),
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
        b0Orig.params[j]? = some p → args[j]? = some v → fOrig.valueTypes[p]? = some ty → maskVal ty v = v) →
      evalModuleV2 orig orig.entryFunc args initMem fuel = .error .trapped →
      CodeLoaded st0.mem cfg.imageBase imageBytes →
      ArgsLoadedA64 st0.mem cfg.argsBase args →
      LinearMemLoaded st0.mem cfg.memBase initMem →
      st0.pc = cfg.imageBase →
      let haltPc := cfg.imageBase + UInt64.ofNat haltOffset
      ∃ (steps : Nat) (trapPc : UInt64) (stFinal : MachineState),
        trapPc.toNat % 4 = 0 ∧
        cfg.imageBase.toNat + stubBytesLen ≤ trapPc.toNat ∧
        trapPc.toNat + 4 ≤ cfg.imageBase.toNat + imageBytes.length ∧
        trapPc ≠ haltPc ∧
        (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified trapPc stepFuel st0 = .ok stFinal) ∧
        stFinal.pc = trapPc ∧
        CodeLoaded stFinal.mem cfg.imageBase imageBytes ∧
        MemEqOutside2 stFinal.mem st0.mem
          (cfg.stackTop.toNat - cfg.stackBudget.toNat) cfg.stackTop.toNat
          cfg.memBase.toNat (cfg.memBase.toNat + orig.memSize) ∧
        readWordLE stFinal.mem trapPc = some 0x14000000 ∧
        decodeA64Word 0x14000000 = some (.b 0) ∧
        stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 })

/-! ## 2. Static Peak-Stack Soundness (`aarch64StaticPeakStackV2`) -/

private theorem staticPeakInstrsA64_ge_rest {orig : ModuleV2} {plan : AArch64Plan}
    {limit : Nat} {instr : InstrV2} {rest : List InstrV2} {total : Nat}
    (h : staticPeakInstrsA64 orig plan limit (instr :: rest) = some total) :
    ∃ rMax, staticPeakInstrsA64 orig plan limit rest = some rMax ∧ rMax ≤ total := by
  simp only [staticPeakInstrsA64, staticPeakInstrsA64Step] at h
  cases hr : staticPeakInstrsA64Step (staticPeakStackA64Aux orig plan limit) rest with
  | none => simp [hr] at h
  | some rMax =>
      simp only [hr] at h
      cases instr with
      | call _ callee _ =>
          simp only at h
          cases hc : staticPeakStackA64Aux orig plan limit callee with
          | none => simp [hc] at h
          | some cMax =>
              simp only [hc, Option.some.injEq] at h
              exact ⟨rMax, hr, by omega⟩
      | _ =>
          simp only [Option.some.injEq] at h
          exact ⟨rMax, hr, by omega⟩

private theorem staticPeakInstrsA64_call_le {orig : ModuleV2} {plan : AArch64Plan}
    {limit dst callee : Nat} {args : List Nat} {rest : List InstrV2} {total : Nat}
    (h : staticPeakInstrsA64 orig plan limit (.call dst callee args :: rest) = some total) :
    ∃ cPeak, staticPeakStackA64Aux orig plan limit callee = some cPeak ∧ cPeak ≤ total := by
  simp only [staticPeakInstrsA64, staticPeakInstrsA64Step] at h
  cases hr : staticPeakInstrsA64Step (staticPeakStackA64Aux orig plan limit) rest with
  | none => simp [hr] at h
  | some rMax =>
      simp only [hr] at h
      cases hc : staticPeakStackA64Aux orig plan limit callee with
      | none => simp [hc] at h
      | some cPeak =>
          simp only [hc, Option.some.injEq] at h
          exact ⟨cPeak, rfl, by omega⟩

private theorem staticPeakBlocksA64_mem_le {orig : ModuleV2} {plan : AArch64Plan}
    {limit : Nat} : ∀ {blocks : List BlockV2} {b : BlockV2} {total : Nat},
      b ∈ blocks →
      staticPeakBlocksA64 orig plan limit blocks = some total →
      ∃ bMax, staticPeakInstrsA64 orig plan limit b.instrs = some bMax ∧ bMax ≤ total
  | [], _, _, hmem, _ => by cases hmem
  | hd :: tl, b, total, hmem, h => by
      simp only [staticPeakBlocksA64, staticPeakBlocksA64Step] at h
      cases h1 : staticPeakInstrsA64Step (staticPeakStackA64Aux orig plan limit) hd.instrs with
      | none => simp [h1] at h
      | some bMax =>
          cases h2 : staticPeakBlocksA64Step (staticPeakStackA64Aux orig plan limit) tl with
          | none => simp [h1, h2] at h
          | some rMax =>
              simp only [h1, h2, Option.some.injEq] at h
              rcases List.mem_cons.mp hmem with rfl | htl
              · exact ⟨bMax, h1, by omega⟩
              · obtain ⟨bm, hbm, hle⟩ := staticPeakBlocksA64_mem_le htl h2
                exact ⟨bm, hbm, by omega⟩

/-- Soundness of `aarch64StaticPeakStackV2`: bounds `evalFuncV2Peak` for ALL `args`, `initMem`, `fuel`. -/
theorem evalFuncV2Peak_le_aarch64StaticPeakStack {orig : ModuleV2} {plan : AArch64Plan}
    {fi staticPeak : Nat}
    (hStatic : aarch64StaticPeakStackV2 orig plan fi = some staticPeak)
    (args : List UInt64) (initMem : List UInt8) (fuel : Nat) :
    evalFuncV2Peak (planFrameWeightA64 plan) orig fi args initMem fuel ≤ staticPeak := by
  have goAux : ∀ (limit fi sp : Nat),
      staticPeakStackA64Aux orig plan limit fi = some sp →
      ∀ (fFuel : Nat) (mem : List UInt8) (bi : Nat) (env : List UInt64),
        planFrameWeightA64 plan fi +
          evalV2CorePeak (planFrameWeightA64 plan) orig fFuel mem (.block fi bi env) ≤ sp := by
    intro limit
    induction limit with
    | zero => intro _ _ h; simp [staticPeakStackA64Aux] at h
    | succ lim ihLim =>
        intro fi sp hAux
        simp only [staticPeakStackA64Aux] at hAux
        cases hf : orig.functions[fi]? with
        | none => simp [hf] at hAux
        | some f =>
            cases hfp : plan.funcs[fi]? with
            | none => simp [hf, hfp] at hAux
            | some fp =>
                simp only [hf, hfp] at hAux
                cases hbl : staticPeakBlocksA64 orig plan lim f.blocks with
                | none => simp [hbl] at hAux
                | some subMax =>
                    simp only [hbl] at hAux
                    by_cases hgt : fp.frameBytes + subMax > u32Max
                    · simp [hgt] at hAux
                    · simp only [hgt, ↓reduceIte, Option.some.injEq] at hAux
                      subst hAux
                      have hCore : ∀ (fFuel : Nat) (remI : List InstrV2) (bi : Nat)
                          (mem' : List UInt8) (env' : List UInt64) {rMax : Nat},
                          staticPeakInstrsA64 orig plan lim remI = some rMax → rMax ≤ subMax →
                          evalV2CorePeak (planFrameWeightA64 plan) orig fFuel mem' (.instrs fi bi remI env') ≤ subMax := by
                        intro fFuel
                        refine Nat.strongRecOn fFuel fun fFuel ihFuel remI => ?_
                        induction remI with
                        | nil =>
                            intro bi mem' env' _ _ _
                            rw [evalV2CorePeak.eq_def]; dsimp only
                            rw [hf]; dsimp only
                            cases hbi : f.blocks[bi]? with
                            | none => exact Nat.zero_le _
                            | some b =>
                                dsimp only
                                cases b.term with
                                | ret _ | trap => exact Nat.zero_le _
                                | jump target args =>
                                    dsimp only
                                    cases fFuel with
                                    | zero => exact Nat.zero_le _
                                    | succ k =>
                                        dsimp only
                                        cases htb : f.blocks[target]? with
                                        | none => exact Nat.zero_le _
                                        | some tb =>
                                            dsimp only
                                            cases gatherArgs env' args with
                                            | error _ => exact Nat.zero_le _
                                            | ok na =>
                                                dsimp only
                                                cases bindParams f.valueTypes.length f.valueTypes tb.params na with
                                                | error _ => exact Nat.zero_le _
                                                | ok ne =>
                                                    dsimp only
                                                    obtain ⟨bm, hbm, hbmLe⟩ :=
                                                      staticPeakBlocksA64_mem_le (List.mem_of_getElem? htb) hbl
                                                    rw [evalV2CorePeak.eq_def]; dsimp only; rw [hf]; dsimp only; rw [htb]
                                                    exact ihFuel k (Nat.lt_succ_self k) tb.instrs target mem' ne hbm hbmLe
                                | brIf cond tt ta et ea =>
                                    dsimp only
                                    cases fFuel with
                                    | zero => exact Nat.zero_le _
                                    | succ k =>
                                        dsimp only
                                        cases env'[cond]? with
                                        | none => exact Nat.zero_le _
                                        | some cv =>
                                            dsimp only
                                            cases htb : f.blocks[(if (cv != 0) = true then (tt, ta) else (et, ea)).1]? with
                                            | none => exact Nat.zero_le _
                                            | some tb =>
                                                dsimp only
                                                cases gatherArgs env' (if (cv != 0) = true then (tt, ta) else (et, ea)).2 with
                                                | error _ => exact Nat.zero_le _
                                                | ok na =>
                                                    dsimp only
                                                    cases bindParams f.valueTypes.length f.valueTypes tb.params na with
                                                    | error _ => exact Nat.zero_le _
                                                    | ok ne =>
                                                        dsimp only
                                                        obtain ⟨bm, hbm, hbmLe⟩ :=
                                                          staticPeakBlocksA64_mem_le (List.mem_of_getElem? htb) hbl
                                                        rw [evalV2CorePeak.eq_def]; dsimp only; rw [hf]; dsimp only; rw [htb]
                                                        exact ihFuel k (Nat.lt_succ_self k) tb.instrs _ mem' ne hbm hbmLe
                        | cons instr rest ihR =>
                            intro bi mem' env' rMax hri hrle
                            obtain ⟨restMax, hrest, hrestLe⟩ := staticPeakInstrsA64_ge_rest hri
                            rw [evalV2CorePeak.eq_def]; dsimp only
                            cases instr with
                            | const _ _ _ =>
                                dsimp only; split
                                · exact ihR bi mem' _ hrest (Nat.le_trans hrestLe hrle)
                                · exact Nat.zero_le _
                            | copy _ src =>
                                dsimp only; cases env'[src]? <;> first
                                | exact Nat.zero_le _
                                | (dsimp only; split <;> first | exact ihR bi mem' _ hrest (Nat.le_trans hrestLe hrle) | exact Nat.zero_le _)
                            | binary _ _ _ lhs rhs =>
                                dsimp only; cases env'[lhs]? <;> first
                                | exact Nat.zero_le _
                                | (cases env'[rhs]? <;> first | exact Nat.zero_le _ | (dsimp only; split <;> first | exact ihR bi mem' _ hrest (Nat.le_trans hrestLe hrle) | exact Nat.zero_le _))
                            | cast _ _ _ _ src =>
                                dsimp only; cases env'[src]? <;> first
                                | exact Nat.zero_le _
                                | (dsimp only; split <;> first | exact ihR bi mem' _ hrest (Nat.le_trans hrestLe hrle) | exact Nat.zero_le _)
                            | load _ w _ _ addr =>
                                dsimp only
                                cases env'[addr]? with
                                | none => exact Nat.zero_le _
                                | some av =>
                                    dsimp only; split
                                    · cases memLoadLE mem' av.toUInt32 w with
                                      | error _ => exact Nat.zero_le _
                                      | ok lv => exact ihR bi mem' _ hrest (Nat.le_trans hrestLe hrle)
                                    · exact Nat.zero_le _
                            | store w addr val =>
                                dsimp only; cases env'[addr]? <;> first
                                | exact Nat.zero_le _
                                | (cases env'[val]? <;> first | exact Nat.zero_le _ | (dsimp only; cases memStoreLE mem' _ w _ <;> first | exact Nat.zero_le _ | exact ihR bi _ _ hrest (Nat.le_trans hrestLe hrle)))
                            | call dst callee args =>
                                obtain ⟨cPeak, hcp, hcpLe⟩ := staticPeakInstrsA64_call_le hri
                                dsimp only; split
                                · cases gatherArgs env' args with
                                  | error _ => exact Nat.zero_le _
                                  | ok ca =>
                                      cases fFuel with
                                      | zero => exact Nat.zero_le _
                                      | succ k =>
                                          dsimp only
                                          cases orig.functions[callee]? with
                                          | none => exact Nat.zero_le _
                                          | some cf =>
                                              dsimp only
                                              cases cf.blocks[0]? with
                                              | none => exact Nat.zero_le _
                                              | some cb0 =>
                                                  dsimp only
                                                  cases bindParams cf.valueTypes.length cf.valueTypes cb0.params ca with
                                                  | error _ => exact Nat.zero_le _
                                                  | ok cenv =>
                                                      dsimp only
                                                      have hCalleeLe : planFrameWeightA64 plan callee +
                                                          evalV2CorePeak (planFrameWeightA64 plan) orig k mem' (.block callee 0 cenv) ≤ subMax :=
                                                        Nat.le_trans (ihLim callee cPeak hcp k mem' 0 cenv) (Nat.le_trans hcpLe hrle)
                                                      cases evalV2Core orig k mem' (.block callee 0 cenv) with
                                                      | error e =>
                                                          cases e <;> try exact Nat.zero_le _
                                                          exact hCalleeLe
                                                      | ok res =>
                                                          rcases res with ⟨rv, m2, rf⟩
                                                          dsimp only
                                                          apply Nat.max_le.mpr
                                                          refine ⟨hCalleeLe, ?_⟩
                                                          exact ihFuel (min rf k) (by have := Nat.min_le_right rf k; omega)
                                                            rest bi m2 (env'.set dst rv) hrest (Nat.le_trans hrestLe hrle)
                                · exact Nat.zero_le _
                      intro fFuel mem bi env
                      change (match plan.funcs[fi]? with | some fp => fp.frameBytes | none => 0) + _ ≤ _
                      rw [hfp]
                      apply Nat.add_le_add_left
                      rw [evalV2CorePeak.eq_def]; dsimp only
                      rw [hf]; dsimp only
                      cases hb : f.blocks[bi]? with
                      | none => exact Nat.zero_le _
                      | some b =>
                          dsimp only
                          obtain ⟨bMax, hbm, hbmLe⟩ := staticPeakBlocksA64_mem_le (List.mem_of_getElem? hb) hbl
                          exact hCore fFuel b.instrs bi mem env hbm hbmLe
  unfold evalFuncV2Peak
  cases fuel with
  | zero => exact Nat.zero_le _
  | succ k =>
      dsimp only
      cases orig.functions[fi]? with
      | none => exact Nat.zero_le _
      | some f =>
          dsimp only
          cases f.blocks[0]? with
          | none => exact Nat.zero_le _
          | some b0 =>
              dsimp only
              cases bindParams f.valueTypes.length f.valueTypes b0.params args with
              | error _ => exact Nat.zero_le _
              | ok env0 => exact goAux orig.functions.length fi staticPeak hStatic k initMem 0 env0

/-! ## 3. Startup Stub Decoding & Execution Helpers -/

private theorem emitConst64FixedInstrs_length (rd : Reg) (val : UInt64) :
    (emitConst64FixedInstrs rd val).length = 4 := rfl

private theorem emitLoadArgsA64Instrs_length (startReg : Reg) :
    ∀ (k n : Nat), (emitLoadArgsA64Instrs startReg k n).length = n
  | _, 0 => rfl
  | k, n + 1 => by simp [emitLoadArgsA64Instrs, emitLoadArgsA64Instrs_length startReg (k + 1) n]

private theorem emitAArch64BootStubInstrs_length (cfg : AArch64BootImageConfig)
    (entryIdx : Nat) (hasMem : Bool) (argCount : Nat) :
    (emitAArch64BootStubInstrs cfg entryIdx hasMem argCount).length =
      bootSetupInstrCountA64 hasMem argCount + 2 := by
  unfold emitAArch64BootStubInstrs bootSetupInstrCountA64
  cases hasMem <;> by_cases ha : argCount > 0 <;>
    simp [emitConst64FixedInstrs, emitLoadArgsA64Instrs_length, ha] <;> omega

private theorem regionsDisjoint_to_memDisjoint64 {lo1 hi1 lo2 hi2 : Nat}
    (h : regionsDisjoint lo1 hi1 lo2 hi2 = true) :
    MemDisjoint64 lo1 hi1 lo2 hi2 := by
  unfold regionsDisjoint at h
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  intro a ⟨h1, h2, h3, h4⟩
  rcases h with ((e1 | e2) | l1) | l2 <;> omega

private theorem paramTypesMatch_getElem? {f1 f2 : FunctionV2} {p1 p2 : List Nat}
    (h : paramTypesMatch f1 p1 f2 p2 = true) :
    p1.length = p2.length ∧
      ∀ (j a b : Nat), p1[j]? = some a → p2[j]? = some b → f1.valueTypes[a]? = f2.valueTypes[b]? := by
  induction p1 generalizing p2 with
  | nil =>
      cases p2 with
      | nil => exact ⟨rfl, fun _ _ _ ha _ => by simp at ha⟩
      | cons _ _ => simp [paramTypesMatch] at h
  | cons a rest ih =>
      cases p2 with
      | nil => simp [paramTypesMatch] at h
      | cons b rest2 =>
          unfold paramTypesMatch at h
          simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.all_cons,
            Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨hlen, hhead, htail⟩ := h
          have hrest_eq : paramTypesMatch f1 rest f2 rest2 = true := by
            unfold paramTypesMatch; simp [hlen, htail]
          obtain ⟨_, hrest⟩ := ih hrest_eq
          refine ⟨congrArg Nat.succ hlen, fun j x y hx hy => ?_⟩
          cases j with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
              subst hx; subst hy
              cases hta : f1.valueTypes[a]? with
              | none => simp [hta] at hhead
              | some ta =>
                  cases htb : f2.valueTypes[b]? with
                  | none => simp [hta, htb] at hhead
                  | some tb =>
                      simp only [hta, htb, beq_iff_eq] at hhead
                      rw [hhead]
          | succ j' => exact hrest j' x y hx hy

private theorem validateIrOpt_func_sig {orig opt : ModuleV2} {cert : OptCert}
    {fi : Nat} {fOrig : FunctionV2} {b0Orig : BlockV2}
    (hIr : validateIrOpt orig opt cert = true)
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

private theorem encodeA64Bytes_length (instrs : List A64Instr) :
    (encodeA64Bytes instrs).length = instrs.length * 4 := by
  induction instrs with
  | nil => rfl
  | cons i rest ih =>
      simp only [encodeA64Bytes, wordToBytes4LE, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega

private theorem codeLoaded_append_left {mem : Memory} {base : UInt64} {a b : List UInt8}
    (h : CodeLoaded mem base (a ++ b)) :
    CodeLoaded mem base a := by
  intro i hi
  have := h i (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hi] at this

private theorem codeLoaded_append_right {mem : Memory} {base : UInt64} {a b : List UInt8}
    (_hBound : base.toNat + a.length + b.length ≤ 2 ^ 64)
    (h : CodeLoaded mem base (a ++ b)) :
    CodeLoaded mem (base + UInt64.ofNat a.length) b := by
  intro i hi
  rw [u64_add_ofNat_add]
  have := h (a.length + i) (by rw [List.length_append]; omega)
  simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at this
  exact this

private theorem codeLoaded_stub_step {basePc : UInt64} {stub code : List UInt8}
    {instrs : List A64Instr} {idx : Nat} {ins : A64Instr} {st : MachineState}
    (hEnc : encodeA64Bytes instrs = stub)
    (hWf : ∀ i ∈ instrs, wfA64Instr i = true)
    (hIns : instrs[idx]? = some ins)
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + stub.length + code.length ≤ 2 ^ 64)
    (hCode : CodeLoaded st.mem basePc (stub ++ code))
    (hPc : st.pc = basePc + UInt64.ofNat (idx * 4)) :
    stepUnified st = stepInstr st ins := by
  have hNe : instrs ≠ [] := by
    intro h; subst h; simp at hIns
  have hStubCode : CodeLoaded st.mem basePc stub := codeLoaded_append_left hCode
  have hdecStub : decodeA64Bytes stub = some instrs := by
    rw [← hEnc]
    exact decodeA64Bytes_encodeA64Bytes instrs hNe (fun i hi => hWf _ (List.getElem_mem hi))
  have ⟨w, hread, hdec⟩ :=
    readWordLE_of_codeLoaded hBaseAlign (by omega) hdecStub hStubCode hIns
  unfold stepUnified
  rw [hPc, show UInt64.ofNat (idx * 4) = UInt64.ofNat idx * 4 from by rw [Nat.mul_comm idx 4]; exact (u64_ofNat_mul4 idx).symm]
  simp only [hread, hdec]

private theorem mask64_combine (val : UInt64) :
    ((val &&& (0xFFFF : UInt64)) |||
     (((val >>> 16) &&& (0xFFFF : UInt64)) <<< 16) |||
     (((val >>> 32) &&& (0xFFFF : UInt64)) <<< 32) |||
     (((val >>> 48) &&& (0xFFFF : UInt64)) <<< 48)) = val := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 64
  · simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
      Nat.testBit_or, Nat.testBit_and,
      show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl,
      Nat.testBit_two_pow_sub_one,
      show (16 : UInt64).toNat % 64 = 16 from rfl,
      show (32 : UInt64).toNat % 64 = 32 from rfl,
      show (48 : UInt64).toNat % 64 = 48 from rfl,
      Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases h1 : i < 16
    · simp [h1, show ¬(16 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(48 ≤ i) by omega]
    · by_cases h2 : i < 32
      · simp [h1, show 16 ≤ i by omega, show ¬(32 ≤ i) by omega, show ¬(48 ≤ i) by omega,
          show i - 16 < 16 by omega, show 16 + (i - 16) = i by omega]
      · by_cases h3 : i < 48
        · simp [h1, show 16 ≤ i by omega, show 32 ≤ i by omega, show ¬(48 ≤ i) by omega,
            show ¬(i - 16 < 16) by omega, show i - 32 < 16 by omega, show 32 + (i - 32) = i by omega]
        · simp [h1, show 16 ≤ i by omega, show 32 ≤ i by omega, show 48 ≤ i by omega,
            show ¬(i - 16 < 16) by omega, show ¬(i - 32 < 16) by omega,
            show i - 48 < 16 by omega, show 48 + (i - 48) = i by omega]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))]

private theorem movz_movk3_value (val : UInt64) :
    let v0 := maskSf true ((val &&& 0xFFFF).toUInt16.toUInt64 <<< UInt64.ofNat (0 * 16))
    let v1 := maskSf true ((v0 &&& ~~~((0xFFFF : UInt64) <<< UInt64.ofNat (1 * 16))) |||
        (((val >>> 16) &&& 0xFFFF).toUInt16.toUInt64 <<< UInt64.ofNat (1 * 16)))
    let v2 := maskSf true ((v1 &&& ~~~((0xFFFF : UInt64) <<< UInt64.ofNat (2 * 16))) |||
        (((val >>> 32) &&& 0xFFFF).toUInt16.toUInt64 <<< UInt64.ofNat (2 * 16)))
    let v3 := maskSf true ((v2 &&& ~~~((0xFFFF : UInt64) <<< UInt64.ofNat (3 * 16))) |||
        (((val >>> 48) &&& 0xFFFF).toUInt16.toUInt64 <<< UInt64.ofNat (3 * 16)))
    v3 = val := by
  intro v0 v1 v2 v3
  have h16 : ∀ (x : UInt64), (x &&& 0xFFFF).toUInt16.toUInt64 = x &&& 0xFFFF := by
    intro x; apply UInt64.toNat_inj.mp
    simp only [UInt16.toNat_toUInt64, UInt64.toNat_toUInt16, UInt64.toNat_and]
    change (x.toNat &&& (2 ^ 16 - 1)) % 2 ^ 16 = x.toNat &&& (2 ^ 16 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  dsimp only [v3, v2, v1, v0, maskSf]
  rw [h16 val, h16 (val >>> 16), h16 (val >>> 32), h16 (val >>> 48)]
  have hcomb : (((val &&& (0xFFFF : UInt64)) <<< UInt64.ofNat (0 * 16)) &&& ~~~((0xFFFF : UInt64) <<< UInt64.ofNat (1 * 16)) |||
      ((val >>> 16 &&& (0xFFFF : UInt64)) <<< UInt64.ofNat (1 * 16))) &&& ~~~((0xFFFF : UInt64) <<< UInt64.ofNat (2 * 16)) |||
      ((val >>> 32 &&& (0xFFFF : UInt64)) <<< UInt64.ofNat (2 * 16)) =
      (val &&& (0xFFFF : UInt64)) ||| ((val >>> 16 &&& (0xFFFF : UInt64)) <<< 16) ||| ((val >>> 32 &&& (0xFFFF : UInt64)) <<< 32) := by
    apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 64
    · simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft,
        Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
        show (UInt64.ofNat (0 * 16)).toNat = 0 from rfl,
        show (UInt64.ofNat (1 * 16)).toNat = 16 from rfl,
        show (UInt64.ofNat (2 * 16)).toNat = 32 from rfl,
        show (16 : UInt64).toNat = 16 from rfl,
        show (32 : UInt64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by omega : 0 < 64),
        Nat.mod_eq_of_lt (by omega : 16 < 64),
        Nat.mod_eq_of_lt (by omega : 32 < 64),
        show (~~~((0xFFFF : UInt64) <<< UInt64.ofNat (1 * 16))).toNat.testBit i = !(decide (16 ≤ i) && decide (i < 32)) by
          rw [show (~~~((0xFFFF : UInt64) <<< UInt64.ofNat (1 * 16))) = 0xFFFFFFFF0000FFFF from rfl]; revert i hi; decide,
        show (~~~((0xFFFF : UInt64) <<< UInt64.ofNat (2 * 16))).toNat.testBit i = !(decide (32 ≤ i) && decide (i < 48)) by
          rw [show (~~~((0xFFFF : UInt64) <<< UInt64.ofNat (2 * 16))) = 0xFFFF0000FFFFFFFF from rfl]; revert i hi; decide,
        Nat.testBit_shiftLeft,
        show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      by_cases h1 : i < 16
      · simp [h1, show ¬(16 ≤ i) by omega, show ¬(32 ≤ i) by omega]
      · by_cases h2 : i < 32
        · simp [h1, h2, show 16 ≤ i by omega, show ¬(32 ≤ i) by omega, show i - 16 < 16 by omega]
        · by_cases h3 : i < 48
          · simp [h1, h2, h3, show 16 ≤ i by omega, show 32 ≤ i by omega, show ¬(i - 16 < 16) by omega, show i - 32 < 16 by omega]
          · simp [h1, h2, h3, show 16 ≤ i by omega, show ¬(i - 16 < 16) by omega, show ¬(i - 32 < 16) by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))]
  simp only [↓reduceIte]
  rw [show (UInt64.ofNat (0 * 16)) = (0 : UInt64) from rfl]
  rw [show ((val &&& (0xFFFF : UInt64)) <<< (0 : UInt64)) = val &&& (0xFFFF : UInt64) from by
    apply UInt64.toNat_inj.mp; simp]
  rw [show (((val &&& (0xFFFF : UInt64)) &&& ~~~((0xFFFF : UInt64) <<< UInt64.ofNat (1 * 16)) |||
      ((val >>> 16 &&& (0xFFFF : UInt64)) <<< UInt64.ofNat (1 * 16))) &&& ~~~((0xFFFF : UInt64) <<< UInt64.ofNat (2 * 16)) |||
      ((val >>> 32 &&& (0xFFFF : UInt64)) <<< UInt64.ofNat (2 * 16))) =
      (val &&& (0xFFFF : UInt64)) ||| ((val >>> 16 &&& (0xFFFF : UInt64)) <<< 16) ||| ((val >>> 32 &&& (0xFFFF : UInt64)) <<< 32) from by
    simpa [UInt64.toNat_shiftLeft] using hcomb]
  have hcomb2 : (((val &&& (0xFFFF : UInt64)) ||| ((val >>> 16 &&& (0xFFFF : UInt64)) <<< 16) ||| ((val >>> 32 &&& (0xFFFF : UInt64)) <<< 32)) &&&
      ~~~((0xFFFF : UInt64) <<< UInt64.ofNat (3 * 16))) ||| ((val >>> 48 &&& (0xFFFF : UInt64)) <<< UInt64.ofNat (3 * 16)) =
      (val &&& (0xFFFF : UInt64)) ||| ((val >>> 16 &&& (0xFFFF : UInt64)) <<< 16) ||| ((val >>> 32 &&& (0xFFFF : UInt64)) <<< 32) |||
      ((val >>> 48 &&& (0xFFFF : UInt64)) <<< 48) := by
    apply UInt64.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 64
    · simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft,
        Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
        show (UInt64.ofNat (3 * 16)).toNat = 48 from rfl,
        show (48 : UInt64).toNat = 48 from rfl,
        show (32 : UInt64).toNat = 32 from rfl,
        show (16 : UInt64).toNat = 16 from rfl,
        Nat.mod_eq_of_lt (by omega : 48 < 64),
        Nat.mod_eq_of_lt (by omega : 32 < 64),
        Nat.mod_eq_of_lt (by omega : 16 < 64),
        show (~~~((0xFFFF : UInt64) <<< UInt64.ofNat (3 * 16))).toNat.testBit i = decide (i < 48) by
          rw [show (~~~((0xFFFF : UInt64) <<< UInt64.ofNat (3 * 16))) = 0x0000FFFFFFFFFFFF from rfl]; revert i hi; decide,
        Nat.testBit_shiftLeft,
        show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      by_cases h3 : i < 48
      · simp [h3, show ¬(48 ≤ i) by omega]
      · simp [h3, show 48 ≤ i by omega, show ¬(i < 16) by omega,
          show ¬(i - 16 < 16) by omega, show ¬(i - 32 < 16) by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))]
  rw [hcomb2, mask64_combine]

private theorem runStepsUnified_add (n m : Nat) (st st1 : MachineState)
    (h1 : runStepsUnified n st = .ok st1) :
    runStepsUnified (n + m) st = runStepsUnified m st1 := by
  induction n generalizing st with
  | zero =>
      simp only [Nat.zero_add, runStepsUnified, ExecOutcome.ok.injEq] at h1 ⊢
      rw [h1]
  | succ k ih =>
      rw [Nat.succ_add]
      simp only [runStepsUnified] at h1 ⊢
      cases hs : stepUnified st with
      | ok s' => simp only [hs] at h1; exact ih s' h1
      | trap r => simp [hs] at h1
      | outOfFuel => simp [hs] at h1

private theorem emitConst64FixedInstrs_wf (rd : Reg) (val : UInt64) (hr : rd < 32) :
    ∀ i ∈ emitConst64FixedInstrs rd val, wfA64Instr i = true := by
  intro i hi
  simp only [emitConst64FixedInstrs, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> simp [wfA64Instr, hr]

private theorem emitLoadArgsA64Instrs_wf (startReg : Reg) :
    ∀ (k n : Nat), startReg + k + n ≤ 8 → k + n < 4096 →
      ∀ i ∈ emitLoadArgsA64Instrs startReg k n, wfA64Instr i = true
  | _, 0, _, _, _, hi => by cases hi
  | k, n + 1, hb, hlim, i, hi => by
      simp only [emitLoadArgsA64Instrs, List.mem_cons] at hi
      rcases hi with rfl | hrest
      · simp only [wfA64Instr, regX9, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hb) (by decide), by decide⟩, ?_⟩
        change k % 65536 < 4096; omega
      · exact emitLoadArgsA64Instrs_wf startReg (k + 1) n
          (Nat.le_trans (Nat.le_of_eq (by rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 n, ← Nat.add_assoc])) hb)
          (by omega) i hrest

private theorem emitAArch64BootStubInstrs_wf (cfg : AArch64BootImageConfig)
    (entryIdx : Nat) (hasMem : Bool) (argCount : Nat)
    (hMax : argCount ≤ if hasMem then 7 else 8)
    (hEnt : entryIdx < 0x01FFFFFE) :
    ∀ i ∈ emitAArch64BootStubInstrs cfg entryIdx hasMem argCount, wfA64Instr i = true := by
  intro i hi
  unfold emitAArch64BootStubInstrs at hi
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (((hsp | hadd) | harg) | hmem) | (rfl | rfl)
  · exact emitConst64FixedInstrs_wf regX9 cfg.stackTop (by decide) i hsp
  · subst hadd; decide
  · by_cases ha : argCount > 0
    · simp only [ha, ↓reduceIte, List.mem_append] at harg
      rcases harg with h1 | h2
      · exact emitConst64FixedInstrs_wf regX9 cfg.argsBase (by decide) i h1
      · cases hasMem <;> simp only [↓reduceIte, Bool.false_eq_true] at hMax h2
        · exact emitLoadArgsA64Instrs_wf regX0 0 argCount (by rw [regX0, Nat.zero_add]; exact hMax) (by rw [Nat.zero_add]; exact Nat.lt_of_le_of_lt hMax (by decide)) i h2
        · exact emitLoadArgsA64Instrs_wf regX1 0 argCount (by rw [regX1, Nat.add_zero, Nat.add_comm 1 argCount]; exact Nat.succ_le_succ hMax) (by rw [Nat.zero_add]; exact Nat.lt_of_le_of_lt hMax (by decide)) i h2
    · simp [ha] at harg
  · cases hasMem with
    | false => simp at hmem
    | true => exact emitConst64FixedInstrs_wf regX0 cfg.memBase (by decide) i hmem
  · simp only [wfA64Instr, decide_eq_true_eq]
    have : (UInt32.ofNat (2 + entryIdx)).toNat = (2 + entryIdx) % 2 ^ 32 := rfl
    rw [this]; omega
  · decide

/-- Execute `emitConst64FixedInstrs rd val` (4 instructions) and materialize `val` into `rd` (`rd < 31`). -/
private theorem exec_emitConst64FixedInstrs
    {instrs : List A64Instr} {stub code : List UInt8} {basePc val : UInt64}
    {rd : Reg} {offset : Nat} {st : MachineState}
    (hrd : rd < 31)
    (hEnc : encodeA64Bytes instrs = stub)
    (hWf : ∀ i ∈ instrs, wfA64Instr i = true)
    (hSlice : ∀ j (_hj : j < 4), instrs[offset + j]? = (emitConst64FixedInstrs rd val)[j]?)
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + stub.length + code.length ≤ 2 ^ 64)
    (hCode : CodeLoaded st.mem basePc (stub ++ code))
    (hPc : st.pc = basePc + UInt64.ofNat (offset * 4)) :
    ∃ st',
      runStepsUnified 4 st = .ok st' ∧
      st'.pc = basePc + UInt64.ofNat ((offset + 4) * 4) ∧
      st'.sp = st.sp ∧
      st'.mem = st.mem ∧
      st'.regs rd = val ∧
      (∀ r, r ≠ rd → st'.regs r = st.regs r) := by
  have hne31 : (rd == 31) = false := beq_false_of_ne (Nat.ne_of_lt hrd)
  have h0 := codeLoaded_stub_step hEnc hWf (hSlice 0 (by omega)) hBaseAlign hBaseBound hCode hPc
  have hpc1 : st.pc + 4 = basePc + UInt64.ofNat ((offset + 1) * 4) := by
    rw [hPc, show (4 : UInt64) = UInt64.ofNat 4 from rfl, u64_add_ofNat_add, show offset * 4 + 4 = (offset + 1) * 4 by omega]
  have hpc2 : (basePc + UInt64.ofNat ((offset + 1) * 4)) + 4 = basePc + UInt64.ofNat ((offset + 2) * 4) := by
    rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, u64_add_ofNat_add, show (offset + 1) * 4 + 4 = (offset + 2) * 4 by omega]
  have hpc3 : (basePc + UInt64.ofNat ((offset + 2) * 4)) + 4 = basePc + UInt64.ofNat ((offset + 3) * 4) := by
    rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, u64_add_ofNat_add, show (offset + 2) * 4 + 4 = (offset + 3) * 4 by omega]
  have hpc4 : (basePc + UInt64.ofNat ((offset + 3) * 4)) + 4 = basePc + UInt64.ofNat ((offset + 4) * 4) := by
    rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, u64_add_ofNat_add, show (offset + 3) * 4 + 4 = (offset + 4) * 4 by omega]
  let st1 : MachineState := { st with regs := fun k => if k == rd then maskSf true ((val &&& 0xFFFF).toUInt16.toUInt64 <<< UInt64.ofNat (0 * 16)) else st.regs k, pc := basePc + UInt64.ofNat ((offset + 1) * 4), steps := st.steps + 1 }
  have hs0 : stepUnified st = .ok st1 := by
    rw [h0]; unfold stepInstr; simp only [writeRegZr, hne31, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpc1, st1]
  have h1 := codeLoaded_stub_step (st := st1) hEnc hWf (hSlice 1 (by omega)) hBaseAlign hBaseBound hCode rfl
  let st2 : MachineState := { st1 with regs := fun k => if k == rd then maskSf true ((readRegZr st1 rd &&& ~~~((0xFFFF : UInt64) <<< UInt64.ofNat (1 * 16))) ||| (((val >>> 16) &&& 0xFFFF).toUInt16.toUInt64 <<< UInt64.ofNat (1 * 16))) else st1.regs k, pc := basePc + UInt64.ofNat ((offset + 2) * 4), steps := st1.steps + 1 }
  have hs1 : stepUnified st1 = .ok st2 := by
    rw [h1]; unfold stepInstr; simp only [writeRegZr, hne31, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpc2, st2, st1]
  have h2 := codeLoaded_stub_step (st := st2) hEnc hWf (hSlice 2 (by omega)) hBaseAlign hBaseBound hCode rfl
  let st3 : MachineState := { st2 with regs := fun k => if k == rd then maskSf true ((readRegZr st2 rd &&& ~~~((0xFFFF : UInt64) <<< UInt64.ofNat (2 * 16))) ||| (((val >>> 32) &&& 0xFFFF).toUInt16.toUInt64 <<< UInt64.ofNat (2 * 16))) else st2.regs k, pc := basePc + UInt64.ofNat ((offset + 3) * 4), steps := st2.steps + 1 }
  have hs2 : stepUnified st2 = .ok st3 := by
    rw [h2]; unfold stepInstr; simp only [writeRegZr, hne31, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpc3, st3, st2, st1]
  have h3 := codeLoaded_stub_step (st := st3) hEnc hWf (hSlice 3 (by omega)) hBaseAlign hBaseBound hCode rfl
  let st4 : MachineState := { st3 with regs := fun k => if k == rd then maskSf true ((readRegZr st3 rd &&& ~~~((0xFFFF : UInt64) <<< UInt64.ofNat (3 * 16))) ||| (((val >>> 48) &&& 0xFFFF).toUInt16.toUInt64 <<< UInt64.ofNat (3 * 16))) else st3.regs k, pc := basePc + UInt64.ofNat ((offset + 4) * 4), steps := st3.steps + 1 }
  have hs3 : stepUnified st3 = .ok st4 := by
    rw [h3]; unfold stepInstr; simp only [writeRegZr, hne31, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpc4, st4, st3, st2, st1]
  refine ⟨st4, by simp [runStepsUnified, hs0, hs1, hs2, hs3], rfl, rfl, rfl, ?_, ?_⟩
  · simp only [beq_self_eq_true, ↓reduceIte, readRegZr, hne31, Bool.false_eq_true, st4, st3, st2, st1]
    exact movz_movk3_value val
  · intro r hr
    simp [beq_false_of_ne hr, st4, st3, st2, st1]

/-- Execute `emitLoadArgsA64Instrs startReg k n` loading `n` 64-bit args from `x9 = argsBase`. -/
private theorem exec_emitLoadArgsA64Instrs
    {instrs : List A64Instr} {stub code : List UInt8} {basePc argsBase : UInt64}
    {mem : Memory} {startReg : Reg} {args : List UInt64}
    (hEnc : encodeA64Bytes instrs = stub)
    (hWf : ∀ i ∈ instrs, wfA64Instr i = true)
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + stub.length + code.length ≤ 2 ^ 64)
    (hArgs : ArgsLoadedA64 mem argsBase args) :
    ∀ {k n offset : Nat} {st : MachineState},
      startReg + k + n ≤ 8 →
      (hlen : k + n = args.length) →
      k + n < 4096 →
      st.mem = mem →
      st.regs regX9 = argsBase →
      (∀ j (_hj : j < n), instrs[offset + j]? = some (.ldrXImm (startReg + k + j) regX9 (UInt16.ofNat (k + j)))) →
      CodeLoaded st.mem basePc (stub ++ code) →
      st.pc = basePc + UInt64.ofNat (offset * 4) →
      ∃ st',
        runStepsUnified n st = .ok st' ∧
        st'.pc = basePc + UInt64.ofNat ((offset + n) * 4) ∧
        st'.sp = st.sp ∧
        st'.mem = mem ∧
        st'.regs regX9 = argsBase ∧
        (∀ j (hj : j < n), st'.regs (startReg + k + j) = args[k + j]'(by rw [← hlen]; omega)) ∧
        (∀ r, r < startReg + k ∨ startReg + k + n ≤ r → st'.regs r = st.regs r)
  | k, 0, offset, st, _, _, _, hmem, hx9, _, _, hpc =>
      ⟨st, rfl, by simpa using hpc, rfl, hmem, hx9, fun _ hj => by omega, fun _ _ => rfl⟩
  | k, n + 1, offset, st, hb, hlen, hlim, hmem, hx9, hslice, hcode, hpc => by
      have hins : instrs[offset]? = some (.ldrXImm (startReg + k) regX9 (UInt16.ofNat k)) := by
        simpa using hslice 0 (by omega)
      have hstep0 := codeLoaded_stub_step hEnc hWf hins hBaseAlign hBaseBound hcode hpc
      have hkLt : k < args.length := by omega
      have haddr : readRegSp st regX9 + UInt64.ofNat ((UInt16.ofNat k).toNat * 8) =
          argsBase + UInt64.ofNat (8 * k) := by
        have hk16 : (UInt16.ofNat k).toNat = k := by
          change k % 65536 = k; omega
        rw [readRegSp]; simp only [regX9, show (9 == 31) = false from rfl, Bool.false_eq_true, ↓reduceIte, hk16, Nat.mul_comm k 8]
        exact congrArg (· + UInt64.ofNat (8 * k)) hx9
      have hrd : readDWordLE st.mem (argsBase + UInt64.ofNat (8 * k)) = some (args[k]'hkLt) := by
        rw [hmem]; exact hArgs k hkLt
      have hpc1 : st.pc + 4 = basePc + UInt64.ofNat ((offset + 1) * 4) := by
        rw [hpc, show (4 : UInt64) = UInt64.ofNat 4 from rfl, u64_add_ofNat_add, show offset * 4 + 4 = (offset + 1) * 4 by omega]
      let rd := startReg + k
      have hrdLt8 : rd < 8 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos n)) hb
      have hrd31 : (rd == 31) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_trans hrdLt8 (by decide : 8 < 31)))
      let st1 : MachineState := { st with regs := writeRegZr st rd (args[k]'hkLt), pc := basePc + UInt64.ofNat ((offset + 1) * 4), steps := st.steps + 1 }
      have hs0 : stepUnified st = .ok st1 := by
        rw [hstep0]; unfold stepInstr; dsimp only; rw [haddr, hrd, hpc1]
      have hx91 : st1.regs regX9 = argsBase := by
        have hne9 : regX9 ≠ rd := Nat.ne_of_gt (Nat.lt_of_lt_of_le hrdLt8 (by decide : 8 ≤ regX9))
        simp [st1, writeRegZr, hrd31, beq_false_of_ne hne9, hx9]
      obtain ⟨st2, hrun, hpc2, hsp2, hmem2, hx92, hvals, hoth⟩ :=
        exec_emitLoadArgsA64Instrs hEnc hWf hBaseAlign hBaseBound hArgs
          (k := k + 1) (n := n) (offset := offset + 1) (st := st1)
          (Nat.le_trans (Nat.le_of_eq (show startReg + (k + 1) + n = startReg + k + (n + 1) by
            rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 n, ← Nat.add_assoc])) hb) (by omega) (by omega) hmem hx91
          (fun j hj => by
            have := hslice (j + 1) (by omega)
            have h1' : offset + (j + 1) = offset + 1 + j := by omega
            have h2a : startReg + k + (j + 1) = startReg + (k + 1) + j := by
              rw [Nat.add_assoc startReg k (j + 1), Nat.add_comm j 1, ← Nat.add_assoc k 1 j, ← Nat.add_assoc startReg (k + 1) j]
            have h3' : k + (j + 1) = k + 1 + j := by omega
            rw [← h1', ← h2a, ← h3']
            exact this)
          hcode rfl
      refine ⟨st2, by simp [runStepsUnified, hs0, hrun],
        by rwa [show offset + 1 + n = offset + (n + 1) by omega] at hpc2,
        hsp2, hmem2, hx92, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
            simp only [Nat.add_zero]
            rw [hoth (startReg + k) (Or.inl (Nat.add_lt_add_left (Nat.lt_succ_self k) startReg))]
            simp [st1, writeRegZr, hrd31, rd]
        | succ j' =>
            have h := hvals j' (by omega)
            have hidx : k + 1 + j' = k + (j' + 1) := by omega
            have hreg : startReg + (k + 1) + j' = startReg + k + (j' + 1) := by
              rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 j', ← Nat.add_assoc]
            rw [hreg] at h
            rw [h]; congr 1
      · intro r hr
        rw [hoth r (by
          rcases hr with h1 | h2
          · left; exact Nat.lt_trans h1 (Nat.add_lt_add_left (Nat.lt_succ_self k) startReg)
          · right; have heq : startReg + (k + 1) + n = startReg + k + (n + 1) := by
              rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 n, ← Nat.add_assoc]
            rw [heq]; exact h2)]
        have hnr : r ≠ rd := by
          rcases hr with h1 | h2
          · exact Nat.ne_of_lt h1
          · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos n)) h2)
        simp [st1, writeRegZr, hrd31, beq_false_of_ne hnr]

/-! ## 4. Top-Level Boot-Image Soundness Theorems (`buildAArch64V2BootImage`) -/

/-- Helper: execute the complete startup stub up to entry of `opt` at `basePc + entryIdx * 4`
    with `lr = haltPc = imageBase + haltOffset`. -/
private theorem exec_boot_stub_to_entry
    {cfg : AArch64BootImageConfig} {entryIdx : Nat} {hasMem : Bool}
    {args : List UInt64} {codeBytes : List UInt8} {st0 : MachineState}
    (hMax : args.length ≤ if hasMem then 7 else 8)
    (hEnt : entryIdx < 0x01FFFFFE)
    (hEntBound : entryIdx * 4 < codeBytes.length)
    (hImgAlign : cfg.imageBase.toNat % 4 = 0)
    (hImgBound : cfg.imageBase.toNat + (bootSetupInstrCountA64 hasMem args.length + 2) * 4 + codeBytes.length ≤ 2 ^ 64)
    (hCode : CodeLoaded st0.mem cfg.imageBase
      (emitAArch64BootStubBytes cfg entryIdx hasMem args.length ++ codeBytes))
    (hArgs : ArgsLoadedA64 st0.mem cfg.argsBase args)
    (hPc0 : st0.pc = cfg.imageBase) :
    let setup := bootSetupInstrCountA64 hasMem args.length
    let stubLen := (setup + 2) * 4
    let haltPc := cfg.imageBase + UInt64.ofNat ((setup + 1) * 4)
    let basePc := cfg.imageBase + UInt64.ofNat stubLen
    ∃ (steps : Nat) (stE : MachineState),
      runStepsUnified steps st0 = .ok stE ∧
      (∀ k, k < steps → ∀ s, runStepsUnified k st0 = .ok s →
        s.pc.toNat < cfg.imageBase.toNat + (setup + 1) * 4) ∧
      stE.mem = st0.mem ∧
      stE.sp = cfg.stackTop ∧
      stE.pc = basePc + UInt64.ofNat (entryIdx * 4) ∧
      readRegZr stE regLr = haltPc ∧
      (hasMem = true → readRegZr stE regX0 = cfg.memBase) ∧
      (∀ (k : Nat) (v : UInt64), args[k]? = some v →
        readRegZr stE ((if hasMem then regX1 else regX0) + k) = v) := by
  intro setup stubLen haltPc basePc
  let instrs := emitAArch64BootStubInstrs cfg entryIdx hasMem args.length
  let stub := encodeA64Bytes instrs
  have hlenI : instrs.length = setup + 2 := emitAArch64BootStubInstrs_length cfg entryIdx hasMem args.length
  have hlenS : stub.length = stubLen := by
    rw [encodeA64Bytes_length, hlenI]
  have hDec : ∀ i ∈ instrs, wfA64Instr i = true :=
    emitAArch64BootStubInstrs_wf cfg entryIdx hasMem args.length hMax hEnt
  have hBound' : cfg.imageBase.toNat + stub.length + codeBytes.length ≤ 2 ^ 64 := by
    rw [hlenS]; exact hImgBound
  -- Step 1: `movz/movk` stackTop into `x9`, then `add sp, x9, #0`.
  have hPc0' : st0.pc = cfg.imageBase + UInt64.ofNat (0 * 4) := by simpa using hPc0
  obtain ⟨st1, hr1, hp1, _, hm1, hx91, _⟩ :=
    exec_emitConst64FixedInstrs (instrs := instrs) (stub := stub) (code := codeBytes)
      (basePc := cfg.imageBase) (val := cfg.stackTop) (rd := regX9) (offset := 0) (st := st0)
      (by decide) rfl hDec
      (fun j hj => by
        unfold instrs emitAArch64BootStubInstrs
        have : j < (emitConst64FixedInstrs regX9 cfg.stackTop).length := by simpa [emitConst64FixedInstrs_length] using hj
        simp [List.getElem?_append_left, this, show 0 + j = j by omega])
      hImgAlign hBound' hCode hPc0'
  have hPcSeq : ∀ (i : A64Instr) (s : MachineState) (idx : Nat),
      instrs[idx]? = some i →
      (match i with | .movz _ _ _ _ | .movk _ _ _ _ | .addImm _ _ _ _ | .ldrXImm _ _ _ => True | _ => False) →
      CodeLoaded s.mem cfg.imageBase (stub ++ codeBytes) →
      s.pc = cfg.imageBase + UInt64.ofNat (idx * 4) →
      ∀ s', stepUnified s = .ok s' → s'.pc = cfg.imageBase + UInt64.ofNat ((idx + 1) * 4) ∧ s'.mem = s.mem := by
    intro i s idx hins hkind hc hp s' hs
    have hsu := codeLoaded_stub_step (instrs := instrs) (stub := stub) (code := codeBytes) rfl hDec hins hImgAlign hBound' hc hp
    rw [hsu] at hs
    have hpc1 : s.pc + 4 = cfg.imageBase + UInt64.ofNat ((idx + 1) * 4) := by
      rw [hp, show (4 : UInt64) = UInt64.ofNat 4 from rfl, u64_add_ofNat_add, show idx * 4 + 4 = (idx + 1) * 4 by omega]
    cases i <;> simp at hkind <;> unfold stepInstr at hs <;> dsimp only at hs
    · split at hs
      · cases hs
      · cases hs; exact ⟨hpc1, rfl⟩
    · split at hs
      · cases hs
      · cases hs; exact ⟨hpc1, rfl⟩
    · cases hs; exact ⟨hpc1, by unfold writeRegSp; split <;> rfl⟩
    · split at hs
      · cases hs; exact ⟨hpc1, rfl⟩
      · cases hs
  have hRangePc : ∀ (off n : Nat) (s0 : MachineState),
      (∀ j, j < n → ∃ i, instrs[off + j]? = some i ∧
        (match i with | .movz _ _ _ _ | .movk _ _ _ _ | .addImm _ _ _ _ | .ldrXImm _ _ _ => True | _ => False)) →
      CodeLoaded s0.mem cfg.imageBase (stub ++ codeBytes) →
      s0.pc = cfg.imageBase + UInt64.ofNat (off * 4) →
      ∀ k, k ≤ n → ∀ s, runStepsUnified k s0 = .ok s →
        s.pc = cfg.imageBase + UInt64.ofNat ((off + k) * 4) ∧ s.mem = s0.mem := by
    intro off n; induction n generalizing off with
    | zero =>
        intro s0 _ _ hp k hk s hr
        have hk0 : k = 0 := by omega
        subst hk0; simp [runStepsUnified] at hr; subst hr; exact ⟨by simpa using hp, rfl⟩
    | succ m ih =>
        intro s0 hkind hc hp k hk s hr
        cases k with
        | zero => simp [runStepsUnified] at hr; subst hr; exact ⟨by simpa using hp, rfl⟩
        | succ k' =>
            simp only [runStepsUnified] at hr
            cases hs : stepUnified s0 with
            | trap _ => simp [hs] at hr
            | outOfFuel => simp [hs] at hr
            | ok s1 =>
                simp only [hs] at hr
                obtain ⟨ins, hins, hki⟩ := hkind 0 (by omega)
                obtain ⟨hp1, hm1'⟩ := hPcSeq ins s0 off (by simpa using hins) hki hc hp s1 hs
                have hkind' : ∀ j, j < m → ∃ i, instrs[(off + 1) + j]? = some i ∧
                    (match i with | .movz _ _ _ _ | .movk _ _ _ _ | .addImm _ _ _ _ | .ldrXImm _ _ _ => True | _ => False) := by
                  intro j hj
                  obtain ⟨i2, hi2, hk2⟩ := hkind (j + 1) (by omega)
                  refine ⟨i2, ?_, hk2⟩
                  rw [show (off + 1) + j = off + (j + 1) by omega]; exact hi2
                obtain ⟨hpF, hmF⟩ := ih (off + 1) s1 hkind' (by rwa [hm1']) hp1 k' (by omega) s hr
                exact ⟨by rwa [show off + 1 + k' = off + (k' + 1) by omega] at hpF, hmF.trans hm1'⟩
  have haddIns : instrs[4]? = some (.addImm true regSp regX9 0) := by
    unfold instrs emitAArch64BootStubInstrs
    simp [emitConst64FixedInstrs]
  have haddStep := codeLoaded_stub_step (stub := stub) (code := codeBytes) rfl hDec haddIns
    hImgAlign hBound' (by rwa [hm1]) hp1
  have hpc5 : st1.pc + 4 = cfg.imageBase + UInt64.ofNat (5 * 4) := by
    rw [hp1, show (4 : UInt64) = UInt64.ofNat 4 from rfl, u64_add_ofNat_add]
  let st2 : MachineState := { st1 with sp := cfg.stackTop, pc := cfg.imageBase + UInt64.ofNat (5 * 4), steps := st1.steps + 1 }
  have hsAdd : stepUnified st1 = .ok st2 := by
    rw [haddStep]; unfold stepInstr; dsimp only
    simp only [readRegSp, writeRegSp, regSp, regX9, show (9 == 31) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, maskSf,
      show UInt16.toUInt64 0 = (0 : UInt64) from rfl, UInt64.add_zero, hpc5, st2]
    exact congrArg (fun v => ExecOutcome.ok { st1 with sp := v, pc := cfg.imageBase + UInt64.ofNat (5 * 4), steps := st1.steps + 1 }) hx91
  -- Step 2: optional argument loads into `x0..` (or `x1..`).
  let startReg := if hasMem then regX1 else regX0
  let argOff := if args.length > 0 then 4 + args.length else 0
  have hArgsRun : ∃ st3,
      runStepsUnified argOff st2 = .ok st3 ∧
      st3.pc = cfg.imageBase + UInt64.ofNat ((5 + argOff) * 4) ∧
      st3.sp = cfg.stackTop ∧
      st3.mem = st0.mem ∧
      (∀ (k : Nat) (v : UInt64), args[k]? = some v → st3.regs (startReg + k) = v) := by
    by_cases ha : args.length > 0
    · simp only [argOff, ha, ↓reduceIte]
      obtain ⟨stA, hrA, hpA, hspA, hmA, hx9A, _⟩ :=
        exec_emitConst64FixedInstrs (instrs := instrs) (stub := stub) (code := codeBytes)
          (basePc := cfg.imageBase) (val := cfg.argsBase) (rd := regX9) (offset := 5) (st := st2)
          (by decide) rfl hDec
          (fun j hj => by
            unfold instrs emitAArch64BootStubInstrs
            simp only [ha, ↓reduceIte]
            rw [List.getElem?_append_left (by simp [emitConst64FixedInstrs, emitLoadArgsA64Instrs_length]; omega)]
            rw [List.getElem?_append_left (by simp [emitConst64FixedInstrs, emitLoadArgsA64Instrs_length]; omega)]
            rw [List.getElem?_append_right (by simp [emitConst64FixedInstrs])]
            simp [emitConst64FixedInstrs, show 5 + j - 5 = j by omega]
            cases j with
            | zero => rfl
            | succ j => cases j with
              | zero => rfl
              | succ j => cases j with
                | zero => rfl
                | succ j => cases j with
                  | zero => rfl
                  | succ _ => exact absurd hj (by omega))
          hImgAlign hBound' (by rwa [hm1]) rfl
      obtain ⟨stB, hrB, hpB, hspB, hmB, _, hvalsB, _⟩ :=
        exec_emitLoadArgsA64Instrs (instrs := instrs) (stub := stub) (code := codeBytes)
          (basePc := cfg.imageBase) (argsBase := cfg.argsBase) (startReg := startReg) (args := args)
          rfl hDec hImgAlign hBound' hArgs
          (k := 0) (n := args.length) (offset := 9) (st := stA)
          (by cases hasMem <;> simp only [startReg, regX0, regX1, ↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.add_zero] at hMax ⊢
              · exact hMax
              · rw [Nat.add_comm 1 args.length]; exact Nat.succ_le_succ hMax)
          (by omega) (by rw [Nat.zero_add]; exact Nat.lt_of_le_of_lt (by cases hasMem <;> simp at hMax <;> omega) (by decide))
          (hmA.trans hm1) hx9A
          (fun j hj => by
            unfold instrs emitAArch64BootStubInstrs
            simp only [ha, ↓reduceIte]
            have hGetArg : ∀ (sr : Reg) (k n j : Nat), j < n →
                (emitLoadArgsA64Instrs sr k n)[j]? = some (.ldrXImm (sr + k + j) regX9 (UInt16.ofNat (k + j))) := by
              intro sr k n; induction n generalizing k with
              | zero => intro _ hj; omega
              | succ m ih =>
                  intro j hj; cases j with
                  | zero => simp [emitLoadArgsA64Instrs]
                  | succ j' =>
                      simp only [emitLoadArgsA64Instrs, List.getElem?_cons_succ]
                      have h := ih (k + 1) j' (by omega)
                      have h1 : sr + (k + 1) + j' = sr + k + (j' + 1) := by
                        rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 j', ← Nat.add_assoc]
                      have h2 : k + 1 + j' = k + (j' + 1) := by omega
                      rw [h1, h2] at h; exact h
            rw [List.getElem?_append_left (by simp [emitConst64FixedInstrs, emitLoadArgsA64Instrs_length]; omega)]
            rw [List.getElem?_append_left (by simp [emitConst64FixedInstrs, emitLoadArgsA64Instrs_length]; omega)]
            rw [List.getElem?_append_right (by simp [emitConst64FixedInstrs]; omega)]
            rw [List.getElem?_append_right (by simp [emitConst64FixedInstrs]; omega)]
            have hG := hGetArg startReg 0 args.length j hj
            simp only [emitConst64FixedInstrs, List.length_append, List.length_cons, List.length_nil,
              Nat.zero_add] at hG ⊢
            rw [show 9 + j - (4 + 1) - 4 = j by omega]
            exact by simpa [startReg, Nat.add_zero] using hG)
          (by rwa [hmA, hm1]) hpA
      refine ⟨stB, ?_, by rwa [show 9 + args.length = 5 + (4 + args.length) by omega] at hpB,
        hspB.trans hspA, hmB, fun k v hv => ?_⟩
      · have htot := runStepsUnified_add 4 args.length st2 stA hrA
        rwa [hrB] at htot
      · have hk : k < args.length := (List.getElem?_eq_some_iff.mp hv).1
        have := hvalsB k hk
        rw [List.getElem?_eq_getElem hk] at hv
        cases Option.some.inj hv
        simpa using this
    · have hlen0 : args.length = 0 := by omega
      simp only [argOff, ha, ↓reduceIte]
      exact ⟨st2, rfl, rfl, rfl, hm1, fun k v hv => by
        have := (List.getElem?_eq_some_iff.mp hv).1; omega⟩
  obtain ⟨st3, hr3, hp3, hsp3, hm3, hvals3⟩ := hArgsRun
  -- Step 3: optional `memBase` load into `x0`.
  let memOff := if hasMem then 4 else 0
  have hMemRun : ∃ st4,
      runStepsUnified memOff st3 = .ok st4 ∧
      st4.pc = cfg.imageBase + UInt64.ofNat ((5 + argOff + memOff) * 4) ∧
      st4.sp = cfg.stackTop ∧
      st4.mem = st0.mem ∧
      (hasMem = true → st4.regs regX0 = cfg.memBase) ∧
      (∀ (k : Nat) (v : UInt64), args[k]? = some v → st4.regs (startReg + k) = v) := by
    cases hasMem with
    | false =>
        exact ⟨st3, rfl, by simpa [memOff] using hp3, hsp3, hm3, (fun h => by cases h), hvals3⟩
    | true =>
        simp only [memOff, ↓reduceIte]
        obtain ⟨st4, hr4, hp4, hsp4, hm4, hx04, hoth4⟩ :=
          exec_emitConst64FixedInstrs (instrs := instrs) (stub := stub) (code := codeBytes)
            (basePc := cfg.imageBase) (val := cfg.memBase) (rd := regX0) (offset := 5 + argOff) (st := st3)
            (by decide) rfl hDec
            (fun j hj => by
              unfold instrs emitAArch64BootStubInstrs
              simp only [↓reduceIte]
              rw [List.getElem?_append_left (by
                by_cases ha : args.length > 0 <;>
                  simp [emitConst64FixedInstrs, emitLoadArgsA64Instrs_length, argOff, ha] <;> omega)]
              rw [List.getElem?_append_right (by
                by_cases ha : args.length > 0 <;>
                  simp [emitConst64FixedInstrs, emitLoadArgsA64Instrs_length, argOff, ha] <;> omega)]
              have hoffEq : 5 + argOff + j - ((emitConst64FixedInstrs regX9 cfg.stackTop ++ [A64Instr.addImm true regSp regX9 0]) ++
                  (if args.length > 0 then emitConst64FixedInstrs regX9 cfg.argsBase ++ emitLoadArgsA64Instrs regX1 0 args.length else [])).length = j := by
                by_cases ha : args.length > 0 <;>
                  simp [emitConst64FixedInstrs, emitLoadArgsA64Instrs_length, argOff, ha] <;> omega
              rw [hoffEq])
            hImgAlign hBound' (by rwa [hm3]) hp3
        refine ⟨st4, hr4, hp4, hsp4.trans hsp3, hm4.trans hm3, fun _ => hx04, fun k v hv => ?_⟩
        rw [hoth4 (startReg + k) (by simp [startReg, regX0, regX1])]
        exact hvals3 k v hv
  obtain ⟨st4, hr4, hp4, hsp4, hm4, hx04, hvals4⟩ := hMemRun
  -- Step 4: `bl +(2 + entryIdx)` setting `lr = haltPc` and jumping to `basePc + entryIdx * 4`.
  have hsetupEq : 5 + argOff + memOff = setup := by
    unfold setup bootSetupInstrCountA64; simp [argOff, memOff]
  have hpreLen : ((emitConst64FixedInstrs regX9 cfg.stackTop ++ [A64Instr.addImm true regSp regX9 0]) ++
      (if args.length > 0 then emitConst64FixedInstrs regX9 cfg.argsBase ++ emitLoadArgsA64Instrs (if hasMem then regX1 else regX0) 0 args.length else []) ++
      (if hasMem then emitConst64FixedInstrs regX0 cfg.memBase else [])).length = setup := by
    cases hasMem <;> by_cases ha : args.length > 0 <;>
      simp [setup, bootSetupInstrCountA64, emitConst64FixedInstrs, emitLoadArgsA64Instrs_length, ha] <;> omega
  have hblIns : instrs[setup]? = some (.bl (UInt32.ofNat (2 + entryIdx))) := by
    unfold instrs emitAArch64BootStubInstrs
    rw [List.getElem?_append_right (by rw [hpreLen]; exact Nat.le_refl setup)]
    rw [show setup - ((emitConst64FixedInstrs regX9 cfg.stackTop ++ [A64Instr.addImm true regSp regX9 0]) ++
      (if args.length > 0 then emitConst64FixedInstrs regX9 cfg.argsBase ++ emitLoadArgsA64Instrs (if hasMem then regX1 else regX0) 0 args.length else []) ++
      (if hasMem then emitConst64FixedInstrs regX0 cfg.memBase else [])).length = 0 by rw [hpreLen]; exact Nat.sub_self setup]
    rfl
  rw [hsetupEq] at hp4
  have hblStep := codeLoaded_stub_step (stub := stub) (code := codeBytes) rfl hDec hblIns
    hImgAlign hBound' (by rwa [hm4]) hp4
  have hsextBl : sext26 (UInt32.ofNat (2 + entryIdx)) = UInt64.ofNat (2 + entryIdx) := by
    unfold sext26
    have hlt26 : 2 + entryIdx < 0x02000000 := by omega
    have hm : (UInt32.ofNat (2 + entryIdx) &&& 67108863).toUInt64 = UInt64.ofNat (2 + entryIdx) := by
      apply UInt64.toNat_inj.mp
      simp only [UInt32.toNat_toUInt64, UInt32.toNat_and]
      rw [show (UInt32.ofNat (2 + entryIdx)).toNat = (2 + entryIdx) % 2 ^ 32 from rfl,
          show (67108863 : UInt32).toNat = 2 ^ 26 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, u64_ofNat_toNat_lt (by omega)]
      omega
    have hsign : (UInt64.ofNat (2 + entryIdx) &&& 33554432) = 0 := by
      apply UInt64.toNat_inj.mp
      have : (UInt64.ofNat (2 + entryIdx)).toNat = 2 + entryIdx := u64_ofNat_toNat_lt (by omega)
      change (UInt64.ofNat (2 + entryIdx)).toNat &&& 2 ^ 25 = 0
      rw [this]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases he : 25 = i
      · subst he; rw [Nat.testBit_lt_two_pow (by omega)]; rfl
      · simp [he]
    dsimp only
    rw [hm, hsign]; simp
  have hblTgt : st4.pc + (sext26 (UInt32.ofNat (2 + entryIdx)) <<< 2) =
      basePc + UInt64.ofNat (entryIdx * 4) := by
    rw [hp4, hsextBl]
    apply UInt64.toNat_inj.mp
    have h4mod : ((4 : Nat) + 0) = 4 := rfl
    simp only [basePc, stubLen, UInt64.toNat_add, UInt64.toNat_shiftLeft,
      show (2 : UInt64).toNat % 64 = 2 from rfl]
    rw [u64_ofNat_toNat_lt (by omega), u64_ofNat_toNat_lt (by omega),
        u64_ofNat_toNat_lt (by omega), u64_ofNat_toNat_lt (by omega),
        Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.add_assoc]; exact by omega
  have hblAl : (basePc + UInt64.ofNat (entryIdx * 4)).toNat % 4 = 0 := by
    have hsum : (basePc + UInt64.ofNat (entryIdx * 4)).toNat =
        cfg.imageBase.toNat + stubLen + entryIdx * 4 := by
      simp only [basePc, stubLen]
      rw [u64_add_ofNat_add, u64_add_ofNat_toNat (by omega), Nat.add_assoc]
    rw [hsum]
    have h4 : (stubLen + entryIdx * 4) % 4 = 0 := by simp only [stubLen]; omega
    omega
  have hpcHalt : st4.pc + 4 = haltPc := by
    rw [hp4, show (4 : UInt64) = UInt64.ofNat 4 from rfl, u64_add_ofNat_add, show setup * 4 + 4 = (setup + 1) * 4 by omega]
  let stE : MachineState := { st4 with regs := writeRegZr st4 regLr haltPc, pc := basePc + UInt64.ofNat (entryIdx * 4), steps := st4.steps + 1 }
  have hsBl : stepUnified st4 = .ok stE := by
    rw [hblStep]; unfold stepInstr; dsimp only
    rw [hblTgt, hpcHalt]
    simp only [hblAl, beq_self_eq_true, ↓reduceIte, stE]
  have htot := runStepsUnified_add 4 1 st0 st1 hr1
  have htot : runStepsUnified 5 st0 = .ok st2 := by rw [htot]; simp [runStepsUnified, hsAdd]
  have htot := runStepsUnified_add 5 argOff st0 st2 htot
  have htot : runStepsUnified (5 + argOff) st0 = .ok st3 := by rw [htot]; exact hr3
  have htot := runStepsUnified_add (5 + argOff) memOff st0 st3 htot
  have htot : runStepsUnified (5 + argOff + memOff) st0 = .ok st4 := by rw [htot]; exact hr4
  have htot := runStepsUnified_add (5 + argOff + memOff) 1 st0 st4 htot
  have htot : runStepsUnified (setup + 1) st0 = .ok stE := by
    rw [← hsetupEq, htot]; simp [runStepsUnified, hsBl]
  refine ⟨setup + 1, stE, htot, ?_,
    hm4, hsp4, rfl,
    by dsimp only [stE]; rw [readRegZr, writeRegZr]; simp [regLr],
    fun hm => by
      dsimp only [stE]; rw [readRegZr, writeRegZr]
      simp only [regX0, regLr, show (0 == 30) = false from rfl, show (0 == 31) = false from rfl,
        show (30 == 31) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact hx04 hm,
    fun k v hv => by
      have hkLt : k < args.length := (List.getElem?_eq_some_iff.mp hv).1
      have hsrLt9 : startReg + k < 9 := by
        cases hasMem <;> simp only [startReg, regX0, regX1, ↓reduceIte, Bool.false_eq_true] at hMax ⊢
        · rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hkLt hMax) (by decide)
        · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hkLt hMax) 1) (by decide)
      have hneLr : startReg + k ≠ regLr := Nat.ne_of_lt (Nat.lt_trans hsrLt9 (by decide : 9 < regLr))
      have hne31 : startReg + k ≠ 31 := Nat.ne_of_lt (Nat.lt_trans hsrLt9 (by decide : 9 < 31))
      dsimp only [stE]; rw [readRegZr, writeRegZr]
      simp only [show (if hasMem then regX1 else regX0) + k = startReg + k from rfl,
        beq_false_of_ne hneLr, beq_false_of_ne hne31, show (regLr == 31) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      exact hvals4 k v hv⟩
  -- Stub PCs are strictly below `haltPc = imageBase + (setup + 1) * 4`.
  intro k hk s hs
  have hKinds : ∀ j, j < setup → ∃ i, instrs[0 + j]? = some i ∧
      (match i with | .movz _ _ _ _ | .movk _ _ _ _ | .addImm _ _ _ _ | .ldrXImm _ _ _ => True | _ => False) := by
    intro j hj
    let pre := (emitConst64FixedInstrs regX9 cfg.stackTop ++ [A64Instr.addImm true regSp regX9 0]) ++
      (if args.length > 0 then emitConst64FixedInstrs regX9 cfg.argsBase ++ emitLoadArgsA64Instrs (if hasMem then regX1 else regX0) 0 args.length else []) ++
      (if hasMem then emitConst64FixedInstrs regX0 cfg.memBase else [])
    have hpreLen : pre.length = setup := by
      cases hasMem <;> by_cases ha : args.length > 0 <;>
        simp [pre, setup, bootSetupInstrCountA64, emitConst64FixedInstrs, emitLoadArgsA64Instrs_length, ha] <;> omega
    have hj' : j < pre.length := by rw [hpreLen]; exact hj
    refine ⟨pre[j]'hj', ?_, ?_⟩
    · unfold instrs emitAArch64BootStubInstrs
      rw [Nat.zero_add, List.getElem?_append_left hj', List.getElem?_eq_getElem hj']
    · have hmem : pre[j]'hj' ∈ pre := List.getElem_mem hj'
      have hConstOk : ∀ rd v x, x ∈ emitConst64FixedInstrs rd v →
          (match x with | .movz _ _ _ _ | .movk _ _ _ _ | .addImm _ _ _ _ | .ldrXImm _ _ _ => True | _ => False) := by
        intro rd v x hx; simp only [emitConst64FixedInstrs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> trivial
      have hLoadOk : ∀ sr kk nn x, x ∈ emitLoadArgsA64Instrs sr kk nn →
          (match x with | .movz _ _ _ _ | .movk _ _ _ _ | .addImm _ _ _ _ | .ldrXImm _ _ _ => True | _ => False) := by
        intro sr kk nn; induction nn generalizing kk with
        | zero => intro _ hx; cases hx
        | succ m ih =>
            intro x hx; simp only [emitLoadArgsA64Instrs, List.mem_cons] at hx
            rcases hx with hx0 | ht
            · rw [hx0]; trivial
            · exact ih (kk + 1) x ht
      have hPreAll : ∀ x ∈ pre,
          (match x with | .movz _ _ _ _ | .movk _ _ _ _ | .addImm _ _ _ _ | .ldrXImm _ _ _ => True | _ => False) := by
        intro x hx
        dsimp only [pre] at hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with ((h1 | h1b) | h2) | h3
        · exact hConstOk _ _ x h1
        · rw [h1b]; trivial
        · by_cases ha : args.length > 0
          · simp only [ha, ↓reduceIte, List.mem_append] at h2
            rcases h2 with h2a | h2b
            · exact hConstOk _ _ x h2a
            · exact hLoadOk _ _ _ x h2b
          · simp [ha] at h2
        · cases hasMem with
          | false => simp at h3
          | true => simp only [↓reduceIte] at h3; exact hConstOk _ _ x h3
      exact hPreAll _ hmem
  have hPcEq := (hRangePc 0 setup st0 hKinds hCode hPc0' k (by omega) s hs).1
  rw [hPcEq, Nat.zero_add, u64_add_ofNat_toNat (by omega)]; omega

private theorem evalModuleV2_arg_len {m : ModuleV2} {fi : Nat} {f : FunctionV2} {b0 : BlockV2}
    {args : List UInt64} {initMem : List UInt8} {fuel : Nat}
    {res : Except EvalErrorV2 (UInt64 × List UInt8)}
    (hf : m.functions[fi]? = some f)
    (hb0 : f.blocks[0]? = some b0)
    (hEval : evalModuleV2 m fi args initMem fuel = res)
    (hOk : res ≠ .error .invalidModule ∧ res ≠ .error .invalidFuncIndex ∧
           res ≠ .error .arityMismatch ∧ res ≠ .error .memorySizeMismatch ∧
           res ≠ .error .outOfFuel ∧ res ≠ .error .internalInvariant) :
    args.length = b0.params.length := by
  unfold evalModuleV2 at hEval
  by_cases hv : (!validateModuleV2 m) = true
  · rw [ite_eq_left hv] at hEval; exact absurd hEval.symm hOk.1
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, hf] at hEval
    by_cases har : (args.length != f.paramCount) = true
    · rw [ite_eq_left har] at hEval; exact absurd hEval.symm hOk.2.2.1
    · simp only [har, Bool.false_eq_true, ↓reduceIte] at hEval
      by_cases hms : (initMem.length != m.memSize) = true
      · rw [ite_eq_left hms] at hEval; exact absurd hEval.symm hOk.2.2.2.1
      · simp only [hms, Bool.false_eq_true, ↓reduceIte] at hEval
        unfold evalFuncV2 at hEval
        cases fuel with
        | zero => simp at hEval; exact absurd hEval.symm hOk.2.2.2.2.1
        | succ fuel' =>
            simp only [hf, hb0] at hEval
            unfold bindParams at hEval
            by_cases hne : (b0.params.length != args.length) = true
            · rw [ite_eq_left hne] at hEval; dsimp only at hEval; exact absurd hEval.symm hOk.2.2.2.2.2
            · exact (beq_iff_eq.mp (by simpa [bne] using hne)).symm

private theorem runSteps_runUntilPc_compose {stopPc : UInt64} {cSteps : Nat}
    {stFinal : MachineState} :
    ∀ {sSteps : Nat} {st0 stE : MachineState},
      runStepsUnified sSteps st0 = .ok stE →
      (∀ k, k < sSteps → ∀ s, runStepsUnified k st0 = .ok s → s.pc ≠ stopPc) →
      (∀ f, cSteps ≤ f → runUntilPcUnified stopPc f stE = .ok stFinal) →
      ∀ stepFuel, sSteps + cSteps ≤ stepFuel →
        runUntilPcUnified stopPc stepFuel st0 = .ok stFinal
  | 0, st0, stE, hRun, _, hC, f, hf => by
      simp [runStepsUnified] at hRun; subst hRun; exact hC f (by omega)
  | k + 1, st0, stE, hRun, hNe, hC, f, hf => by
      have hne0 : st0.pc ≠ stopPc := hNe 0 (Nat.succ_pos k) st0 rfl
      cases f with
      | zero => omega
      | succ f' =>
          unfold runUntilPcUnified
          simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte]
          simp only [runStepsUnified] at hRun
          cases hs : stepUnified st0 with
          | ok s1 =>
              simp only [hs] at hRun
              exact runSteps_runUntilPc_compose hRun
                (fun j hj s hr => hNe (j + 1) (Nat.succ_lt_succ hj) s (by simp [runStepsUnified, hs, hr]))
                hC f' (by omega)
          | trap _ => simp [hs] at hRun
          | outOfFuel => simp [hs] at hRun

/-- Standalone reset-to-halt soundness theorem for `buildAArch64V2BootImage`. -/
theorem buildAArch64V2BootImage_sound
    {orig opt : ModuleV2} {cert : OptCert} {plan : AArch64Plan}
    {codeBytes : List UInt8} {cfg : AArch64BootImageConfig} {bootImg : AArch64BootImage}
    (hBuild : buildAArch64V2BootImage orig opt cert plan codeBytes cfg = some bootImg) :
    AArch64V2BootImageCorrect orig cfg bootImg.imageBytes bootImg.haltOffset := by
  unfold buildAArch64V2BootImage at hBuild
  cases hV : (validateIrOpt orig opt cert && validateAArch64V2 opt plan codeBytes) with
  | false => simp [hV] at hBuild
  | true =>
      simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBuild
      have ⟨hIr, hRv⟩ := Bool.and_eq_true_iff.mp hV
      cases hfOrig : orig.functions[orig.entryFunc]? with
      | none => simp [hfOrig] at hBuild
      | some fOrig =>
          cases hfp : plan.funcs[orig.entryFunc]? with
          | none => simp [hfOrig, hfp] at hBuild
          | some fplan =>
              simp only [hfOrig, hfp] at hBuild
              cases hb0Orig : fOrig.blocks[0]? with
              | none => simp [hb0Orig] at hBuild
              | some b0Orig =>
                  simp only [hb0Orig] at hBuild
                  by_cases hEntBad : (decide (fplan.entryIdx * 4 ≥ codeBytes.length) || decide (fplan.entryIdx ≥ 0x01FFFFFE)) = true
                  · simp [hEntBad] at hBuild
                  simp only [hEntBad, Bool.false_eq_true, ↓reduceIte] at hBuild
                  by_cases hArgBad : b0Orig.params.length > (if orig.memSize > 0 then 7 else 8)
                  · simp [hArgBad] at hBuild
                  simp only [hArgBad, ↓reduceIte] at hBuild
                  cases hSt : aarch64StaticPeakStackV2 orig plan orig.entryFunc with
                  | none => simp [hSt] at hBuild
                  | some staticPeak =>
                      simp only [hSt] at hBuild
                      split at hBuild; · cases hBuild
                      split at hBuild; · cases hBuild
                      split at hBuild; · cases hBuild
                      split at hBuild; · cases hBuild
                      split at hBuild; · cases hBuild
                      simp only [Option.some.injEq] at hBuild
                      subst hBuild
                      rename_i hPkBad hAlignBad hStkBad hOver hDisj
                      simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne,
                        decide_eq_true_eq, not_or] at hEntBad hPkBad hAlignBad hStkBad hOver hDisj
                      simp only [Bool.not_eq_false] at hDisj
                      unfold u64Max at hOver
                      rcases validateIrOpt_func_sig hIr hfOrig hb0Orig with
                        ⟨hMemEq, fOpt, b0Opt, hfOpt, hb0Opt, _, hPT⟩
                      have ⟨hPLenEq, hPTGet⟩ := paramTypesMatch_getElem? hPT
                      refine ⟨fOrig, b0Orig, hfOrig, hb0Orig, ?_, ?_⟩
                      · have hstubLen : (emitAArch64BootStubBytes cfg fplan.entryIdx (orig.memSize > 0) b0Orig.params.length).length =
                            (bootSetupInstrCountA64 (orig.memSize > 0) b0Orig.params.length + 2) * 4 := by
                          rw [emitAArch64BootStubBytes, encodeA64Bytes_length, emitAArch64BootStubInstrs_length]
                        dsimp only; rw [List.length_append, hstubLen]; omega
                      · intro args initMem finalMem retVal fuel st0 hArgsMask hEval hCode hArgs hLin hPc0
                        have hArgLenEq : args.length = b0Orig.params.length :=
                          evalModuleV2_arg_len hfOrig hb0Orig hEval
                            ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
                             (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
                        have hEvalOpt := validateIrOpt_sound orig opt cert hIr orig.entryFunc args initMem fuel hEval
                        have hPeakOpt : evalFuncV2Peak (planFrameWeightA64 plan) opt orig.entryFunc args initMem fuel ≤ cfg.stackBudget.toNat := by
                          rw [validateIrOpt_peak_eq orig opt cert (planFrameWeightA64 plan) hIr orig.entryFunc args initMem fuel hEval]
                          exact Nat.le_trans (evalFuncV2Peak_le_aarch64StaticPeakStack hSt args initMem fuel) (by omega)
                        have hArgsMaskOpt : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
                            b0Opt.params[j]? = some p → args[j]? = some v → fOpt.valueTypes[p]? = some ty → maskVal ty v = v := by
                          intro j p v ty hpOpt hv htyOpt
                          have hj : j < b0Orig.params.length := by
                            have := (List.getElem?_eq_some_iff.mp hpOpt).1; omega
                          have hpOrig : b0Orig.params[j]? = some b0Orig.params[j] := List.getElem?_eq_getElem hj
                          have htyOrig : fOrig.valueTypes[b0Orig.params[j]]? = some ty := by
                            rw [hPTGet j _ _ hpOrig hpOpt]; exact htyOpt
                          exact hArgsMask j _ v ty hpOrig hv htyOrig
                        let setup := bootSetupInstrCountA64 (orig.memSize > 0) b0Orig.params.length
                        let stubLen := (setup + 2) * 4
                        let haltPc := cfg.imageBase + UInt64.ofNat ((setup + 1) * 4)
                        let basePc := cfg.imageBase + UInt64.ofNat stubLen
                        have hStubLen : (emitAArch64BootStubBytes cfg fplan.entryIdx (orig.memSize > 0) b0Orig.params.length).length = stubLen := by
                          rw [emitAArch64BootStubBytes, encodeA64Bytes_length, emitAArch64BootStubInstrs_length]
                        obtain ⟨sSteps, stE, hStubRun, hStubPcLt, hStubMem, hStubSp, hStubPc, hStubLr, hStubX0, hStubArgs⟩ :=
                          exec_boot_stub_to_entry (cfg := cfg) (entryIdx := fplan.entryIdx)
                            (hasMem := orig.memSize > 0) (args := args) (codeBytes := codeBytes) (st0 := st0)
                            (by rw [hArgLenEq]; by_cases hm : orig.memSize > 0 <;> simp only [hm, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hArgBad ⊢ <;> omega)
                            (by omega) (by omega) (by omega)
                            (by rw [hArgLenEq]; exact Nat.le_trans (Nat.le_of_not_lt hOver.1.1) (by decide : u64Max ≤ 2 ^ 64))
                            (by rw [hArgLenEq]; exact hCode) hArgs hPc0
                        rw [hArgLenEq] at hStubPc hStubLr hStubPcLt
                        have hBaseAlign : basePc.toNat % 4 = 0 := by
                          rw [u64_add_ofNat_toNat (by omega)]; omega
                        have hBaseBound : basePc.toNat + codeBytes.length ≤ 2 ^ 64 := by
                          rw [u64_add_ofNat_toNat (by omega)]; omega
                        have hImgDisjStk := regionsDisjoint_to_memDisjoint64 hDisj.1.1.1.1.1
                        have hImgDisjMem := regionsDisjoint_to_memDisjoint64 hDisj.1.1.1.1.2
                        have hMemDisjStk := regionsDisjoint_to_memDisjoint64 hDisj.1.1.1.2
                        have hCodeE : CodeLoaded stE.mem basePc codeBytes := by
                          rw [hStubMem]
                          have := codeLoaded_append_right (base := cfg.imageBase) (a := emitAArch64BootStubBytes cfg fplan.entryIdx (orig.memSize > 0) b0Orig.params.length) (b := codeBytes)
                            (by rw [hStubLen]; omega) hCode
                          rwa [hStubLen] at this
                        have hLinE : LinearMemLoaded stE.mem cfg.memBase initMem := by
                          rwa [hStubMem]
                        have hLrOut : haltPc.toNat < basePc.toNat ∨ basePc.toNat + codeBytes.length ≤ haltPc.toNat := by
                          left
                          rw [u64_add_ofNat_toNat (by omega), u64_add_ofNat_toNat (by omega)]
                          omega
                        have hBaseGe : cfg.imageBase.toNat ≤ basePc.toNat := by
                          rw [u64_add_ofNat_toNat (by omega)]; omega
                        have hBaseHi : basePc.toNat + codeBytes.length ≤ cfg.imageBase.toNat + stubLen + codeBytes.length := by
                          rw [u64_add_ofNat_toNat (by omega)]; omega
                        obtain ⟨cSteps, stFinal, hCRun, hCPc, hCSp, _, _, hCx0, hCCode, hCLin, hCEq⟩ :=
                          validateAArch64V2_sound hRv hfOpt hfp hb0Opt hArgsMaskOpt hEvalOpt
                            hBaseAlign hBaseBound (by omega) (by rw [← hMemEq]; omega)
                            (memDisjoint64_sub_left (by rw [← hMemEq]; exact hImgDisjMem) hBaseGe hBaseHi)
                            hCodeE hLinE hStubPc (by rw [hStubSp]; omega)
                            (by rw [hStubLr, u64_add_ofNat_toNat (by omega)]; omega)
                            (by rw [hStubLr]; exact hLrOut)
                            (by rw [hStubSp]; omega) hPeakOpt
                            (memDisjoint64_sub_left (by rw [hStubSp]; exact hImgDisjStk) hBaseGe hBaseHi)
                            (by rw [hStubSp, ← hMemEq]; exact hMemDisjStk)
                            (fun hm => hStubX0 (decide_eq_true (by rw [hMemEq]; exact hm)))
                            (fun k v hv => by simpa [hMemEq, decide_eq_true_eq] using hStubArgs k v hv)
                        -- Compose stub + callee via `runSteps_runUntilPc_compose`.
                        have hFullRun : ∀ stepFuel, sSteps + cSteps ≤ stepFuel →
                            runUntilPcUnified haltPc stepFuel st0 = .ok stFinal := by
                          intro stepFuel hf
                          have hStopNe : ∀ k, k < sSteps → ∀ s, runStepsUnified k st0 = .ok s → s.pc ≠ haltPc := by
                            intro k hk s hr e
                            have hlt := hStubPcLt k hk s hr
                            rw [e, u64_add_ofNat_toNat (by omega)] at hlt; omega
                          have hRunC : ∀ f, cSteps ≤ f → runUntilPcUnified haltPc f stE = .ok stFinal := by
                            intro f hf'; rw [show haltPc = readRegZr stE regLr from hStubLr.symm]; exact hCRun f hf'
                          exact runSteps_runUntilPc_compose hStubRun hStopNe hRunC stepFuel hf
                        -- Prove entire image `stub ++ codeBytes` is preserved in `stFinal.mem`.
                        have hCEq' : MemEqOutside2 stFinal.mem st0.mem
                            (cfg.stackTop.toNat - cfg.stackBudget.toNat) cfg.stackTop.toNat
                            cfg.memBase.toNat (cfg.memBase.toNat + orig.memSize) := by
                          rw [hStubSp, ← hMemEq, hStubMem] at hCEq; exact hCEq
                        have hImgFinal : CodeLoaded stFinal.mem cfg.imageBase
                            (emitAArch64BootStubBytes cfg fplan.entryIdx (orig.memSize > 0) b0Orig.params.length ++ codeBytes) :=
                          codeLoaded_of_memEqOutside2 (by rw [List.length_append, hStubLen]; omega)
                            (by rw [List.length_append, hStubLen, ← Nat.add_assoc]; exact hImgDisjStk)
                            (by rw [List.length_append, hStubLen, ← Nat.add_assoc]; exact hImgDisjMem)
                            hCEq' hCode
                        -- Prove `stFinal` parks cleanly forever at `haltPc` (`b 0`).
                        have hHaltStep : stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 } := by
                          have hh : (emitAArch64BootStubInstrs cfg fplan.entryIdx (orig.memSize > 0) b0Orig.params.length)[setup + 1]? = some (.b 0) := by
                            unfold emitAArch64BootStubInstrs
                            let pre := (emitConst64FixedInstrs regX9 cfg.stackTop ++ [A64Instr.addImm true regSp regX9 0]) ++
                              (if b0Orig.params.length > 0 then emitConst64FixedInstrs regX9 cfg.argsBase ++ emitLoadArgsA64Instrs (if decide (orig.memSize > 0) = true then regX1 else regX0) 0 b0Orig.params.length else []) ++
                              (if decide (orig.memSize > 0) = true then emitConst64FixedInstrs regX0 cfg.memBase else [])
                            have hpreLen : pre.length = setup := by
                              cases hm : decide (orig.memSize > 0) <;> by_cases ha : b0Orig.params.length > 0 <;>
                                simp [pre, setup, bootSetupInstrCountA64, emitConst64FixedInstrs, emitLoadArgsA64Instrs_length, ha, hm] <;> omega
                            rw [List.getElem?_append_right (by change pre.length ≤ setup + 1; rw [hpreLen]; omega)]
                            rw [show setup + 1 - pre.length = 1 by rw [hpreLen]; omega]; rfl
                          have hs := codeLoaded_stub_step (stub := emitAArch64BootStubBytes cfg fplan.entryIdx (orig.memSize > 0) b0Orig.params.length)
                            (code := codeBytes) rfl
                            (emitAArch64BootStubInstrs_wf cfg fplan.entryIdx (orig.memSize > 0) b0Orig.params.length
                              (by by_cases hm : orig.memSize > 0 <;> simp only [hm, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hArgBad ⊢ <;> omega)
                              (by omega))
                            hh (by have := hAlignBad.1.1.1; omega) (by rw [hStubLen]; omega) hImgFinal (by rw [hCPc, hStubLr])
                          rw [hs]; unfold stepInstr; dsimp only
                          have hbase4 : cfg.imageBase.toNat % 4 = 0 := by have := hAlignBad.1.1.1; omega
                          simp [sext26, hCPc, hStubLr, hbase4]
                        exact ⟨sSteps + cSteps, stFinal, hFullRun,
                          hCPc.trans hStubLr, hCSp.trans hStubSp, hCx0, hImgFinal, hCLin, hCEq', hHaltStep⟩

/-- Standalone reset-to-trap soundness theorem for `buildAArch64V2BootImage`. -/
theorem buildAArch64V2BootImage_sound_trapped
    {orig opt : ModuleV2} {cert : OptCert} {plan : AArch64Plan}
    {codeBytes : List UInt8} {cfg : AArch64BootImageConfig} {bootImg : AArch64BootImage}
    (hBuild : buildAArch64V2BootImage orig opt cert plan codeBytes cfg = some bootImg) :
    AArch64V2BootImageTrapped orig cfg bootImg.imageBytes bootImg.stubBytesLen bootImg.haltOffset := by
  unfold buildAArch64V2BootImage at hBuild
  cases hV : (validateIrOpt orig opt cert && validateAArch64V2 opt plan codeBytes) with
  | false => simp [hV] at hBuild
  | true =>
      simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBuild
      have ⟨hIr, hRv⟩ := Bool.and_eq_true_iff.mp hV
      cases hfOrig : orig.functions[orig.entryFunc]? with
      | none => simp [hfOrig] at hBuild
      | some fOrig =>
          cases hfp : plan.funcs[orig.entryFunc]? with
          | none => simp [hfOrig, hfp] at hBuild
          | some fplan =>
              simp only [hfOrig, hfp] at hBuild
              cases hb0Orig : fOrig.blocks[0]? with
              | none => simp [hb0Orig] at hBuild
              | some b0Orig =>
                  simp only [hb0Orig] at hBuild
                  by_cases hEntBad : (decide (fplan.entryIdx * 4 ≥ codeBytes.length) || decide (fplan.entryIdx ≥ 0x01FFFFFE)) = true
                  · simp [hEntBad] at hBuild
                  simp only [hEntBad, Bool.false_eq_true, ↓reduceIte] at hBuild
                  by_cases hArgBad : b0Orig.params.length > (if orig.memSize > 0 then 7 else 8)
                  · simp [hArgBad] at hBuild
                  simp only [hArgBad, ↓reduceIte] at hBuild
                  cases hSt : aarch64StaticPeakStackV2 orig plan orig.entryFunc with
                  | none => simp [hSt] at hBuild
                  | some staticPeak =>
                      simp only [hSt] at hBuild
                      split at hBuild; · cases hBuild
                      split at hBuild; · cases hBuild
                      split at hBuild; · cases hBuild
                      split at hBuild; · cases hBuild
                      split at hBuild; · cases hBuild
                      simp only [Option.some.injEq] at hBuild
                      subst hBuild
                      rename_i hPkBad hAlignBad hStkBad hOver hDisj
                      simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne,
                        decide_eq_true_eq, not_or] at hEntBad hPkBad hAlignBad hStkBad hOver hDisj
                      simp only [Bool.not_eq_false] at hDisj
                      unfold u64Max at hOver
                      rcases validateIrOpt_func_sig hIr hfOrig hb0Orig with
                        ⟨hMemEq, fOpt, b0Opt, hfOpt, hb0Opt, _, hPT⟩
                      have ⟨hPLenEq, hPTGet⟩ := paramTypesMatch_getElem? hPT
                      let setup := bootSetupInstrCountA64 (orig.memSize > 0) b0Orig.params.length
                      let stubLen := (setup + 2) * 4
                      have hStubLen : (emitAArch64BootStubBytes cfg fplan.entryIdx (orig.memSize > 0) b0Orig.params.length).length = stubLen := by
                        rw [emitAArch64BootStubBytes, encodeA64Bytes_length, emitAArch64BootStubInstrs_length]
                      refine ⟨fOrig, b0Orig, hfOrig, hb0Orig,
                        by dsimp only; omega,
                        by dsimp only; rw [List.length_append, hStubLen]; exact Nat.le_add_right stubLen codeBytes.length, ?_⟩
                      intro args initMem fuel st0 hArgsMask hEval hCode hArgs hLin hPc0
                      have hArgLenEq : args.length = b0Orig.params.length :=
                        evalModuleV2_arg_len hfOrig hb0Orig hEval
                          ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h),
                           (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
                      have hEvalOpt := validateIrOpt_sound_trapped orig opt cert hIr orig.entryFunc args initMem fuel hEval
                      have hPeakOpt : evalFuncV2Peak (planFrameWeightA64 plan) opt orig.entryFunc args initMem fuel ≤ cfg.stackBudget.toNat := by
                        rw [validateIrOpt_peak_eq_trapped orig opt cert (planFrameWeightA64 plan) hIr orig.entryFunc args initMem fuel hEval]
                        exact Nat.le_trans (evalFuncV2Peak_le_aarch64StaticPeakStack hSt args initMem fuel) (by omega)
                      have hArgsMaskOpt : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
                          b0Opt.params[j]? = some p → args[j]? = some v → fOpt.valueTypes[p]? = some ty → maskVal ty v = v := by
                        intro j p v ty hpOpt hv htyOpt
                        have hj : j < b0Orig.params.length := by
                          have := (List.getElem?_eq_some_iff.mp hpOpt).1; omega
                        have hpOrig : b0Orig.params[j]? = some b0Orig.params[j] := List.getElem?_eq_getElem hj
                        have htyOrig : fOrig.valueTypes[b0Orig.params[j]]? = some ty := by
                          rw [hPTGet j _ _ hpOrig hpOpt]; exact htyOpt
                        exact hArgsMask j _ v ty hpOrig hv htyOrig
                      let haltPc := cfg.imageBase + UInt64.ofNat ((setup + 1) * 4)
                      let basePc := cfg.imageBase + UInt64.ofNat stubLen
                      obtain ⟨sSteps, stE, hStubRun, hStubPcLt, hStubMem, hStubSp, hStubPc, hStubLr, hStubX0, hStubArgs⟩ :=
                        exec_boot_stub_to_entry (cfg := cfg) (entryIdx := fplan.entryIdx)
                          (hasMem := orig.memSize > 0) (args := args) (codeBytes := codeBytes) (st0 := st0)
                          (by rw [hArgLenEq]; by_cases hm : orig.memSize > 0 <;> simp only [hm, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hArgBad ⊢ <;> omega)
                          (by omega) (by omega) (by omega)
                          (by rw [hArgLenEq]; exact Nat.le_trans (Nat.le_of_not_lt hOver.1.1) (by decide : u64Max ≤ 2 ^ 64))
                          (by rw [hArgLenEq]; exact hCode) hArgs hPc0
                      rw [hArgLenEq] at hStubPc hStubLr hStubPcLt
                      have hBaseAlign : basePc.toNat % 4 = 0 := by
                        rw [u64_add_ofNat_toNat (by omega)]; omega
                      have hBaseBound : basePc.toNat + codeBytes.length ≤ 2 ^ 64 := by
                        rw [u64_add_ofNat_toNat (by omega)]; omega
                      have hImgDisjStk := regionsDisjoint_to_memDisjoint64 hDisj.1.1.1.1.1
                      have hImgDisjMem := regionsDisjoint_to_memDisjoint64 hDisj.1.1.1.1.2
                      have hMemDisjStk := regionsDisjoint_to_memDisjoint64 hDisj.1.1.1.2
                      have hCodeE : CodeLoaded stE.mem basePc codeBytes := by
                        rw [hStubMem]
                        have := codeLoaded_append_right (base := cfg.imageBase)
                          (a := emitAArch64BootStubBytes cfg fplan.entryIdx (orig.memSize > 0) b0Orig.params.length)
                          (b := codeBytes) (by rw [hStubLen]; omega) hCode
                        rwa [hStubLen] at this
                      have hLinE : LinearMemLoaded stE.mem cfg.memBase initMem := by rwa [hStubMem]
                      have hBaseGe : cfg.imageBase.toNat ≤ basePc.toNat := by
                        rw [u64_add_ofNat_toNat (by omega)]; omega
                      have hBaseHi : basePc.toNat + codeBytes.length ≤ cfg.imageBase.toNat + stubLen + codeBytes.length := by
                        rw [u64_add_ofNat_toNat (by omega)]; omega
                      obtain ⟨cSteps, trapPc, stFinal, hTAl, hTLo, hTHi, hCRun, hTPc, _, hCEq, hTW, hTDec, hTStep⟩ :=
                        validateAArch64V2_sound_trapped hRv hfOpt hfp hb0Opt hArgsMaskOpt hEvalOpt
                          hBaseAlign hBaseBound (by omega) (by rw [← hMemEq]; omega)
                          (memDisjoint64_sub_left (by rw [← hMemEq]; exact hImgDisjMem) hBaseGe hBaseHi)
                          hCodeE hLinE hStubPc (by rw [hStubSp]; omega)
                          (by rw [hStubLr, u64_add_ofNat_toNat (by omega)]; omega)
                          (by rw [hStubSp]; omega) hPeakOpt
                          (memDisjoint64_sub_left (by rw [hStubSp]; exact hImgDisjStk) hBaseGe hBaseHi)
                          (by rw [hStubSp, ← hMemEq]; exact hMemDisjStk)
                          (fun hm => hStubX0 (decide_eq_true (by rw [hMemEq]; exact hm)))
                          (fun k v hv => by simpa [hMemEq, decide_eq_true_eq] using hStubArgs k v hv)
                      have hBaseNat : basePc.toNat = cfg.imageBase.toNat + stubLen := u64_add_ofNat_toNat (by omega)
                      have hHaltNat : haltPc.toNat = cfg.imageBase.toNat + (setup + 1) * 4 := u64_add_ofNat_toNat (by omega)
                      have hTrapNeHalt : trapPc ≠ haltPc := fun e => by
                        have := congrArg UInt64.toNat e; omega
                      have hFullRun : ∀ stepFuel, sSteps + cSteps ≤ stepFuel →
                          runUntilPcUnified trapPc stepFuel st0 = .ok stFinal := by
                        intro stepFuel hf
                        have hStopNe : ∀ k, k < sSteps → ∀ s, runStepsUnified k st0 = .ok s → s.pc ≠ trapPc := by
                          intro k hk s hr e
                          have hlt := hStubPcLt k hk s hr
                          rw [e] at hlt; omega
                        exact runSteps_runUntilPc_compose hStubRun hStopNe hCRun stepFuel hf
                      have hCEq' : MemEqOutside2 stFinal.mem st0.mem
                          (cfg.stackTop.toNat - cfg.stackBudget.toNat) cfg.stackTop.toNat
                          cfg.memBase.toNat (cfg.memBase.toNat + orig.memSize) := by
                        rw [hStubSp, ← hMemEq, hStubMem] at hCEq; exact hCEq
                      have hImgFinal : CodeLoaded stFinal.mem cfg.imageBase
                          (emitAArch64BootStubBytes cfg fplan.entryIdx (orig.memSize > 0) b0Orig.params.length ++ codeBytes) :=
                        codeLoaded_of_memEqOutside2 (by rw [List.length_append, hStubLen]; omega)
                          (by rw [List.length_append, hStubLen, ← Nat.add_assoc]; exact hImgDisjStk)
                          (by rw [List.length_append, hStubLen, ← Nat.add_assoc]; exact hImgDisjMem)
                          hCEq' hCode
                      exact ⟨sSteps + cSteps, trapPc, stFinal, hTAl,
                        by dsimp only; rw [← hBaseNat]; exact hTLo,
                        by rw [List.length_append, hStubLen, ← Nat.add_assoc, ← hBaseNat]; exact hTHi,
                        hTrapNeHalt, hFullRun, hTPc, hImgFinal, hCEq', hTW, hTDec, hTStep⟩

end Magnetite.Proofs.AArch64V2BootImage
