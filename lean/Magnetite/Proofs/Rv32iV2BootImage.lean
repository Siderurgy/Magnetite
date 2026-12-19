import Magnetite.Rv32i.V2BootImageSpec
import Magnetite.Proofs.Rv32iEncodeRoundTrip
import Magnetite.Proofs.Rv32iV2EndToEnd

/-!
# Soundness Proof for Standalone Bootable RV32I Flat Images (`Rv32iV2BootImage`)

Proves that whenever `buildRv32iV2BootImage orig opt plan codeBytes cfg = some bootImg`,
loading the flat image `bootImg.imageBytes = startup_stub ++ codeBytes` verbatim at
`cfg.imageBase` and starting execution directly at reset (`st0.pc = cfg.imageBase`, with
completely arbitrary reset registers `st0.regs`), with flattened entry argument words loaded at
`cfg.argsBase` and initial linear memory loaded at `cfg.memBase`, composes the startup stub
execution with `v2_concrete_artifact_correct` to reach `haltPc = cfg.imageBase + haltOffset`
cleanly with:
* `a0 = lo32 retVal` (and `a1 = hi32 retVal` for 64-bit return types);
* `sp = cfg.stackTop`;
* `LinearMemLoaded stFinal.mem cfg.memBase finalMem`;
* `CodeLoaded stFinal.mem cfg.imageBase bootImg.imageBytes` (entire flat image unchanged);
* `MemEqOutside2` preserving all memory outside the configured stack budget and linear memory;
* clean forever-parking at `haltPc` (`stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 }`).

Composes the existing v2 theorem `v2_concrete_artifact_correct` directly without reproving
Gate 1 or Gate 2. Standard Lean axioms only (no `sorry`, no `admit`, no `bv_decide`).
-/

namespace Magnetite.Proofs.Rv32iV2BootImage

open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.Rv32i (Instr Reg sext12 sext21)
open Magnetite.Rv32i.Encode
open Magnetite.Rv32i.Semantics
open Magnetite.Rv32i.V2ValidatorSpec
open Magnetite.Rv32i.V2BootImageSpec
open Magnetite.Proofs.Rv32iEncodeRoundTrip
open Magnetite.Proofs.Rv32iV2SymAlg
open Magnetite.Proofs.Rv32iV2Lowering
open Magnetite.Proofs.Rv32iV2Validator
open Magnetite.Proofs.Rv32iV2EndToEnd

/-! ## 1. Entry Arguments Predicate & Boot-Image Correctness Specification -/

/-- Flattened 32-bit ILP32 entry argument words are loaded little-endian starting at `argsBase`. -/
def ArgsLoaded (mem : Memory) (argsBase : UInt32) (flatArgs : List UInt32) : Prop :=
  ∀ k (hk : k < flatArgs.length),
    readWordLE mem (argsBase + UInt32.ofNat (4 * k)) = some flatArgs[k]

/--
Standalone reset-to-halt correctness predicate for a concrete bootable RV32I flat image
`imageBytes` loaded at `cfg.imageBase` with halt instruction at `cfg.imageBase + haltOffset`.

Starts directly at `st0.pc = cfg.imageBase` with arbitrary reset registers `st0.regs` —
no unverified caller, no `opt`, no `plan`, no `.text` slice, and no semantic stack hypothesis
appear in this statement.
-/
def Rv32iV2BootImageCorrect (orig : ModuleV2) (cfg : BootImageConfig)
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
      ArgsLoaded st0.mem cfg.argsBase (flattenU64Args fOrig b0Orig.params args) →
      LinearMemLoaded st0.mem cfg.memBase initMem →
      st0.pc = cfg.imageBase →
      let haltPc := cfg.imageBase + UInt32.ofNat haltOffset
      ∃ (steps : Nat) (stFinal : MachineState),
        (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified haltPc stepFuel st0 = .ok stFinal) ∧
        stFinal.pc = haltPc ∧
        readReg stFinal regSp = cfg.stackTop ∧
        readReg stFinal regA0 = lo32 retVal ∧
        (fOrig.retTy.is64 = true → readReg stFinal regA1 = hi32 retVal) ∧
        CodeLoaded stFinal.mem cfg.imageBase imageBytes ∧
        LinearMemLoaded stFinal.mem cfg.memBase finalMem ∧
        MemEqOutside2 stFinal.mem st0.mem
          (cfg.stackTop.toNat - cfg.stackBudget.toNat) cfg.stackTop.toNat
          cfg.memBase.toNat (cfg.memBase.toNat + orig.memSize) ∧
        stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 })

/--
Standalone reset-to-trap correctness predicate for a concrete bootable RV32I flat image
`imageBytes` loaded at `cfg.imageBase` with halt instruction at `cfg.imageBase + haltOffset`.

Whenever `evalModuleV2 orig orig.entryFunc args initMem fuel = .error .trapped`, starting directly
at `st0.pc = cfg.imageBase` with arbitrary reset registers `st0.regs`, execution reaches a
4-byte-aligned `trapPc` inside `[cfg.imageBase + stubBytesLen, cfg.imageBase + imageBytes.length)`
(strictly distinct from `haltPc = cfg.imageBase + haltOffset`), holding `0x0000006F` (`jal x0, 0`),
preserving the entire flat image byte-for-byte, preserving memory outside stack and linear memory,
and spinning cleanly forever at `trapPc`.
-/
def Rv32iV2BootImageTrapped (orig : ModuleV2) (cfg : BootImageConfig)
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
      ArgsLoaded st0.mem cfg.argsBase (flattenU64Args fOrig b0Orig.params args) →
      LinearMemLoaded st0.mem cfg.memBase initMem →
      st0.pc = cfg.imageBase →
      let haltPc := cfg.imageBase + UInt32.ofNat haltOffset
      ∃ (steps : Nat) (trapPc : UInt32) (stFinal : MachineState),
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
        readWordLE stFinal.mem trapPc = some 0x0000006F ∧
        decodeInstr 0x0000006F = some (.jal Magnetite.Rv32i.regZero 0) ∧
        stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 })

/-! ## 2. Arithmetic, Memory Region, and `CodeLoaded` Helpers -/

private theorem u32_add_ofNat_toNat {base : UInt32} {k : Nat}
    (hNoWrap : base.toNat + k < 4294967296) :
    (base + UInt32.ofNat k).toNat = base.toNat + k := by
  rw [UInt32.toNat_add]
  have hk : (UInt32.ofNat k).toNat = k := by
    change k % 4294967296 = k; exact Nat.mod_eq_of_lt (by omega)
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  rw [hk, h232]; exact Nat.mod_eq_of_lt hNoWrap

private theorem u32_ofNat_toNat_lt {n : Nat} (hn : n < 4294967296) :
    (UInt32.ofNat n).toNat = n := by
  change n % 4294967296 = n
  exact Nat.mod_eq_of_lt hn

private theorem u32_ofNat_mul4 (idx : Nat) :
    UInt32.ofNat idx * 4 = UInt32.ofNat (4 * idx) := by
  apply u32_eq_of_toNat_eq
  rw [UInt32.toNat_mul]
  change ((idx % 4294967296) * 4) % 4294967296 = (4 * idx) % 4294967296
  rw [Nat.mul_comm, Nat.mul_mod_mod]

private theorem u32_add_ofNat_add (base : UInt32) (a b : Nat) :
    (base + UInt32.ofNat a) + UInt32.ofNat b = base + UInt32.ofNat (a + b) := by
  apply u32_eq_of_toNat_eq
  simp only [UInt32.toNat_add]
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  change ((base.toNat + a % 4294967296) % 2 ^ 32 + b % 4294967296) % 2 ^ 32 =
    (base.toNat + (a + b) % 4294967296) % 2 ^ 32
  rw [h232]; omega

private theorem regionsDisjoint_implies_memDisjoint {lo1 hi1 lo2 hi2 : Nat}
    (h : regionsDisjoint lo1 hi1 lo2 hi2 = true) :
    MemDisjoint lo1 hi1 lo2 hi2 := by
  unfold regionsDisjoint at h
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  intro a ha
  omega

private theorem memDisjoint_sub_left {lo1 hi1 lo1' hi1' lo2 hi2 : Nat}
    (h : MemDisjoint lo1 hi1 lo2 hi2) (hlo : lo1 ≤ lo1') (hhi : hi1' ≤ hi1) :
    MemDisjoint lo1' hi1' lo2 hi2 :=
  fun a ha => h a ⟨by omega, by omega, ha.2.2.1, ha.2.2.2⟩

private theorem codeLoaded_split {mem : Memory} {base : UInt32} {a b : List UInt8}
    (h : CodeLoaded mem base (a ++ b)) :
    CodeLoaded mem base a ∧ CodeLoaded mem (base + UInt32.ofNat a.length) b := by
  constructor
  · intro i hi
    have h1 := h i (by simp; omega)
    rw [List.getElem_append_left hi] at h1
    exact h1
  · intro i hi
    have h1 := h (a.length + i) (by simp; omega)
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at h1
    simp only [Nat.add_sub_cancel_left] at h1
    rw [u32_add_ofNat_add]
    exact h1

private theorem codeLoaded_append {mem : Memory} {base : UInt32} {a b : List UInt8}
    (ha : CodeLoaded mem base a) (hb : CodeLoaded mem (base + UInt32.ofNat a.length) b) :
    CodeLoaded mem base (a ++ b) := by
  intro i hi
  by_cases hlt : i < a.length
  · rw [List.getElem_append_left hlt]
    exact ha i hlt
  · have hge : a.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge]
    have hsub : i - a.length < b.length := by simp at hi; omega
    have h2 := hb (i - a.length) hsub
    rw [u32_add_ofNat_add, show a.length + (i - a.length) = i by omega] at h2
    exact h2

private theorem codeLoaded_of_memEqOutside2 {m1 m2 : Memory} {base : UInt32} {bytes : List UInt8}
    {lo1 hi1 lo2 hi2 : Nat}
    (hCode : CodeLoaded m1 base bytes)
    (hBound : base.toNat + bytes.length ≤ 4294967296)
    (hDisj1 : MemDisjoint base.toNat (base.toNat + bytes.length) lo1 hi1)
    (hDisj2 : MemDisjoint base.toNat (base.toNat + bytes.length) lo2 hi2)
    (hEq : MemEqOutside2 m2 m1 lo1 hi1 lo2 hi2) :
    CodeLoaded m2 base bytes := by
  intro i hi
  have hNat := u32_add_ofNat_toNat (base := base) (k := i) (by omega)
  have hOut1 : (base + UInt32.ofNat i).toNat < lo1 ∨ hi1 ≤ (base + UInt32.ofNat i).toNat := by
    have := hDisj1 (base.toNat + i); omega
  have hOut2 : (base + UInt32.ofNat i).toNat < lo2 ∨ hi2 ≤ (base + UInt32.ofNat i).toNat := by
    have := hDisj2 (base.toNat + i); omega
  rw [hEq _ hOut1 hOut2, hCode i hi]

private theorem countArgWords_len_flatten (f : FunctionV2) :
    ∀ (params : List Nat) (args : List UInt64) (n : Nat),
      countArgWords f.valueTypes params = some n →
      args.length = params.length →
      (flattenU64Args f params args).length = n
  | [], [], n, h, _ => by
      simp only [countArgWords, Option.some.injEq] at h
      subst h; rfl
  | [], _ :: _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, hlen => by simp at hlen
  | p :: ps, v :: vs, n, h, hlen => by
      simp only [countArgWords] at h
      cases hty : f.valueTypes[p]? with
      | none => rw [hty] at h; cases h
      | some ty =>
          cases hrest : countArgWords f.valueTypes ps with
          | none => rw [hty, hrest] at h; cases h
          | some rest =>
              rw [hty, hrest] at h
              by_cases hgt : rest > 8
              · simp [hgt] at h
              · simp only [hgt, ↓reduceIte, Option.some.injEq] at h
                subst h
                have ih := countArgWords_len_flatten f ps vs rest hrest (by simp at hlen; omega)
                simp only [flattenU64Args, hty]
                cases ty.is64 <;> simp [ih] <;> omega

private theorem evalModuleV2_arity_mem {m : ModuleV2} {fi : Nat} {f : FunctionV2} {b0 : BlockV2}
    {args : List UInt64} {initMem finalMem : List UInt8} {retVal : UInt64} {fuel : Nat}
    (hEval : evalModuleV2 m fi args initMem fuel = .ok (retVal, finalMem))
    (hf : m.functions[fi]? = some f)
    (hb0 : f.blocks[0]? = some b0) :
    args.length = b0.params.length ∧ initMem.length = m.memSize := by
  unfold evalModuleV2 at hEval
  cases hval : validateModuleV2 m with
  | false => simp [hval] at hEval
  | true =>
      simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hf] at hEval
      by_cases har : (args.length != f.paramCount) = true
      · simp [har] at hEval
      · simp only [har, Bool.false_eq_true, ↓reduceIte] at hEval
        by_cases hm : (initMem.length != m.memSize) = true
        · simp [hm] at hEval
        · have hArgsP : args.length = f.paramCount := by
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at har; exact har
          have hMemEq : initMem.length = m.memSize := by
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hm; exact hm
          unfold validateModuleV2 at hval
          simp only [Bool.and_eq_true, List.all_eq_true] at hval
          have hfLt : fi < m.functions.length := (List.getElem?_eq_some_iff.mp hf).1
          have hfMem : f ∈ m.functions := by
            have := List.getElem?_eq_getElem hfLt; rw [this] at hf; cases hf
            exact List.getElem_mem hfLt
          have hfv := hval.2 f hfMem
          unfold validateFunctionV2 at hfv
          by_cases hbad : (!isValidAsciiName f.name || f.blocks.isEmpty) = true
          · simp [hbad] at hfv
          · simp only [hbad, Bool.false_eq_true, ↓reduceIte, hb0] at hfv
            by_cases hplen : (b0.params.length != f.paramCount) = true
            · simp [hplen] at hfv
            · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hplen
              exact ⟨by omega, hMemEq⟩

/-! ## 3. Startup Stub Structural Properties & Well-Formedness -/

private theorem emitLoadArgsInstrs_length (startReg : Reg) :
    ∀ (k n : Nat), (emitLoadArgsInstrs startReg k n).length = n
  | _, 0 => rfl
  | k, n + 1 => by
      simp [emitLoadArgsInstrs, emitLoadArgsInstrs_length startReg (k + 1) n]

private theorem emitLoadArgsInstrs_getElem? (startReg : Reg) :
    ∀ (k n j : Nat), j < n →
      (emitLoadArgsInstrs startReg k n)[j]? =
        some (.lw (startReg + (k + j)) Magnetite.Rv32i.regT0 (UInt32.ofNat ((k + j) * 4)))
  | _, 0, _, hj => by omega
  | k, n + 1, 0, _ => by simp [emitLoadArgsInstrs]
  | k, n + 1, j + 1, hj => by
      simp only [emitLoadArgsInstrs, List.getElem?_cons_succ]
      rw [emitLoadArgsInstrs_getElem? startReg (k + 1) n j (by omega)]
      simp only [show k + 1 + j = k + (j + 1) by omega]

theorem emitBootStubInstrs_length (cfg : BootImageConfig) (entryIdx : Nat) (hasMem : Bool)
    (argWords : Nat) :
    (emitBootStubInstrs cfg entryIdx hasMem argWords).length =
      bootSetupInstrCount hasMem argWords + 2 := by
  unfold emitBootStubInstrs bootSetupInstrCount emitConst32Instrs
  by_cases ha : argWords > 0 <;> cases hasMem <;>
    simp [ha, emitLoadArgsInstrs_length] <;> omega

theorem emitBootStubBytes_length (cfg : BootImageConfig) (entryIdx : Nat) (hasMem : Bool)
    (argWords : Nat) :
    (emitBootStubBytes cfg entryIdx hasMem argWords).length =
      (bootSetupInstrCount hasMem argWords + 2) * 4 := by
  unfold emitBootStubBytes
  rw [encodeProgram_length, emitBootStubInstrs_length]

private theorem u32_and_0xFFF_toNat_lt (v : UInt32) : (v &&& 0xFFF).toNat < 4096 := by
  have h1 : (v &&& 0xFFF).toNat = v.toNat &&& 4095 := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod v.toNat 12]
  exact Nat.mod_lt _ (by decide)

private theorem u32_and_0xFFFFF000_mod4096 (v : UInt32) :
    (v &&& (0xFFFFF000 : UInt32)).toNat % 4096 = 0 := by
  have h : ∀ i < 12, (v &&& (0xFFFFF000 : UInt32)).toBitVec.getLsbD i = false := by
    intro i hi
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
    have hm : ∀ k < 12, (0xFFFFF000 : UInt32).toBitVec.getLsbD k = false := by decide
    rw [hm i hi, Bool.and_false]
  have hmod : (v &&& (0xFFFFF000 : UInt32)).toNat % 2 ^ 12 = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < 12
    · simp only [hi, decide_true, Bool.true_and]; exact h i hi
    · simp [hi]
  exact hmod

private theorem emitConst32Instrs_wf {rd : Reg} (hrd : rd < 32) (val : UInt32) :
    ∀ ins ∈ emitConst32Instrs rd val, ins.wf := by
  intro ins hins
  simp only [emitConst32Instrs, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl
  · exact ⟨hrd, u32_and_0xFFFFF000_mod4096 _⟩
  · exact ⟨hrd, hrd, u32_and_0xFFF_toNat_lt _⟩

private theorem emitLoadArgsInstrs_wf (startReg : Nat) :
    ∀ (k n : Nat), startReg + k + n ≤ 32 → (k + n) * 4 < 4096 →
      ∀ ins ∈ emitLoadArgsInstrs startReg k n, ins.wf
  | _, 0, _, _, _, hins => by simp [emitLoadArgsInstrs] at hins
  | k, n + 1, hr, him, ins, hins => by
      simp only [emitLoadArgsInstrs, List.mem_cons] at hins
      rcases hins with rfl | hrest
      · refine ⟨?_, by decide, ?_⟩
        · change startReg + k < 32; omega
        · rw [u32_ofNat_toNat_lt (by omega)]; omega
      · exact emitLoadArgsInstrs_wf startReg (k + 1) n (by omega) (by omega) ins hrest

theorem emitBootStubInstrs_wf (cfg : BootImageConfig) {entryIdx : Nat} {hasMem : Bool}
    {argWords : Nat}
    (hArg : argWords ≤ (if hasMem then 7 else 8))
    (hEnt : entryIdx < 16384) :
    ∀ ins ∈ emitBootStubInstrs cfg entryIdx hasMem argWords, ins.wf := by
  intro ins hins
  unfold emitBootStubInstrs at hins
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with (((hsp | hargs) | hmem) | (rfl | rfl))
  · exact emitConst32Instrs_wf (by decide) _ _ hsp
  · by_cases ha : argWords > 0
    · simp only [ha, ↓reduceIte, List.mem_append] at hargs
      rcases hargs with ht0 | hlw
      · exact emitConst32Instrs_wf (by decide) _ _ ht0
      · apply emitLoadArgsInstrs_wf _ 0 argWords _ _ _ hlw
        · cases hasMem <;> simp [Magnetite.Rv32i.regA0, Magnetite.Rv32i.regA1] at hArg ⊢ <;> omega
        · cases hasMem <;> simp at hArg <;> omega
    · simp [ha] at hargs
  · cases hasMem with
    | false => simp at hmem
    | true =>
        simp only [↓reduceIte] at hmem
        exact emitConst32Instrs_wf (by decide) _ _ hmem
  · refine ⟨by decide, ?_, ?_⟩
    · rw [u32_ofNat_toNat_lt (by omega)]; omega
    · rw [u32_ofNat_toNat_lt (by omega)]; omega
  · exact ⟨by decide, by decide, by decide⟩

/-! ## 4. Startup Stub Operational Semantics Composition -/

/-- Execute `n` consecutive `stepUnified` steps while avoiding `stopPc` at every pre-step PC. -/
private inductive RunAvoiding (stopPc : UInt32) : Nat → MachineState → MachineState → Prop where
  | zero (st : MachineState) : RunAvoiding stopPc 0 st st
  | step {n : Nat} {st st' stF : MachineState} :
      st.pc ≠ stopPc →
      stepUnified st = .ok st' →
      RunAvoiding stopPc n st' stF →
      RunAvoiding stopPc (n + 1) st stF

private theorem runAvoiding_trans {stopPc : UInt32} {n1 n2 : Nat} {st0 st1 st2 : MachineState}
    (h1 : RunAvoiding stopPc n1 st0 st1) (h2 : RunAvoiding stopPc n2 st1 st2) :
    RunAvoiding stopPc (n1 + n2) st0 st2 := by
  induction h1 with
  | zero _ => simpa using h2
  | step hne hst _ ih =>
      rw [Nat.add_assoc, Nat.add_comm 1 n2, ← Nat.add_assoc]
      exact .step hne hst (ih h2)

private theorem runAvoiding_compose_runUntil {stopPc : UInt32} {n1 n2 : Nat}
    {st0 st1 stF : MachineState}
    (h1 : RunAvoiding stopPc n1 st0 st1)
    (h2 : ∀ k, n2 ≤ k → runUntilPcUnified stopPc k st1 = .ok stF) :
    ∀ k, n1 + n2 ≤ k → runUntilPcUnified stopPc k st0 = .ok stF := by
  induction h1 with
  | zero _ => simpa using h2
  | @step n' st st' stF' hne hst _ ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k' =>
          unfold runUntilPcUnified
          have hbeq : (st.pc == stopPc) = false := beq_false_of_ne hne
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hst]
          exact ih h2 k' (by omega)

private theorem readReg_writeReg_self {st : MachineState} {rd : Nat} {v : UInt32}
    {pc' : UInt32} {mem' : Memory} {steps' : Nat} (hrd : rd ≠ 0) :
    readReg { regs := writeReg st rd v, pc := pc', mem := mem', steps := steps' } rd = v := by
  unfold readReg writeReg
  simp [hrd]

private theorem readReg_writeReg_other {st : MachineState} {rd r : Nat} {v : UInt32}
    {pc' : UInt32} {mem' : Memory} {steps' : Nat} (hne : r ≠ rd) :
    readReg { regs := writeReg st rd v, pc := pc', mem := mem', steps := steps' } r = readReg st r := by
  unfold readReg writeReg
  by_cases hr0 : r = 0
  · simp [hr0]
  · by_cases hrd0 : rd = 0
    · simp [hr0, hrd0]
    · simp [hr0, hrd0, hne]

private theorem pc_ne_of_idx_ne {base : UInt32} {idx1 idx2 n : Nat}
    (hBound : base.toNat + 4 * n ≤ 4294967296)
    (h1 : idx1 < n) (h2 : idx2 < n) (hne : idx1 ≠ idx2) :
    base + UInt32.ofNat idx1 * 4 ≠ base + UInt32.ofNat idx2 * 4 := by
  intro heq
  rw [u32_ofNat_mul4, u32_ofNat_mul4] at heq
  have ht := congrArg UInt32.toNat heq
  rw [u32_add_ofNat_toNat (by omega), u32_add_ofNat_toNat (by omega)] at ht
  omega

private inductive RunInStub (base : UInt32) (lim : Nat) : Nat → MachineState → MachineState → Prop where
  | zero (st : MachineState) : RunInStub base lim 0 st st
  | step {n : Nat} {st st' stF : MachineState}
      (hlt : ∃ i, i < lim ∧ st.pc = base + UInt32.ofNat i * 4)
      (hst : stepUnified st = .ok st')
      (hRest : RunInStub base lim n st' stF) :
      RunInStub base lim (n + 1) st stF

private theorem runInStub_trans {base : UInt32} {lim n1 n2 : Nat} {st0 st1 st2 : MachineState}
    (h1 : RunInStub base lim n1 st0 st1) (h2 : RunInStub base lim n2 st1 st2) :
    RunInStub base lim (n1 + n2) st0 st2 := by
  induction h1 with
  | zero _ => simpa using h2
  | step hlt hst _ ih =>
      rw [Nat.add_assoc, Nat.add_comm 1 n2, ← Nat.add_assoc]
      exact .step hlt hst (ih h2)

private theorem runInStub_to_runAvoiding {base stopPc : UInt32} {lim n : Nat}
    {st0 st1 : MachineState}
    (h1 : RunInStub base lim n st0 st1)
    (hAvoid : ∀ i, i < lim → base + UInt32.ofNat i * 4 ≠ stopPc) :
    RunAvoiding stopPc n st0 st1 := by
  induction h1 with
  | zero st => exact .zero st
  | step hlt hst _ ih =>
      rcases hlt with ⟨i, hi, hpc⟩
      exact .step (by rw [hpc]; exact hAvoid i hi) hst ih

private theorem exec_const32 {base : UInt32} {stubBytes : List UInt8} {prog : List Instr}
    {idx haltIdx : Nat} {rd : Reg} {val : UInt32} {st : MachineState}
    (hCode : CodeLoaded st.mem base stubBytes)
    (hDec : decodeProgram stubBytes = some prog)
    (hAlign : base.toNat % 4 = 0)
    (hBound : base.toNat + stubBytes.length ≤ 4294967296)
    (_hHaltLt : haltIdx < prog.length)
    (hIdxLt : idx + 2 ≤ haltIdx)
    (hI0 : prog[idx]? = some (.lui rd ((val + 0x800) &&& (0xFFFFF000 : UInt32))))
    (hI1 : prog[idx + 1]? = some (.addi rd rd (val &&& 0xFFF)))
    (hRdNz : rd ≠ 0)
    (hPc : st.pc = base + UInt32.ofNat idx * 4) :
    ∃ st',
      RunInStub base haltIdx 2 st st' ∧
      st'.pc = base + UInt32.ofNat (idx + 2) * 4 ∧
      st'.mem = st.mem ∧
      readReg st' rd = val ∧
      (∀ r, r ≠ rd → readReg st' r = readReg st r) := by
  have hLen := (decodeProgram_spec stubBytes prog hDec).1
  have hStep0 : stepUnified st =
      .ok { st with
        regs := writeReg st rd ((val + 0x800) &&& (0xFFFFF000 : UInt32)),
        pc := st.pc + 4,
        steps := st.steps + 1 } := by
    rw [stepUnified_of_decoded hCode hDec hAlign hBound hI0 hPc]; rfl
  let st1 : MachineState :=
    { st with
      regs := writeReg st rd ((val + 0x800) &&& (0xFFFFF000 : UInt32)),
      pc := st.pc + 4,
      steps := st.steps + 1 }
  have hPc1 : st1.pc = base + UInt32.ofNat (idx + 1) * 4 := by
    show st.pc + 4 = _
    rw [hPc, u32_ofNat_mul4, u32_ofNat_mul4]
    have h4 : (4 : UInt32) = UInt32.ofNat 4 := rfl
    rw [h4, u32_add_ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega]
  have hCode1 : CodeLoaded st1.mem base stubBytes := hCode
  have hStep1 : stepUnified st1 =
      .ok { st1 with
        regs := writeReg st1 rd (readReg st1 rd + sext12 (val &&& 0xFFF)),
        pc := st1.pc + 4,
        steps := st1.steps + 1 } := by
    rw [stepUnified_of_decoded hCode1 hDec hAlign hBound hI1 hPc1]; rfl
  let st2 : MachineState :=
    { st1 with
      regs := writeReg st1 rd (readReg st1 rd + sext12 (val &&& 0xFFF)),
      pc := st1.pc + 4,
      steps := st1.steps + 1 }
  have hPc2 : st2.pc = base + UInt32.ofNat (idx + 2) * 4 := by
    show st1.pc + 4 = _
    rw [hPc1, u32_ofNat_mul4, u32_ofNat_mul4]
    have h4 : (4 : UInt32) = UInt32.ofNat 4 := rfl
    rw [h4, u32_add_ofNat_add, show 4 * (idx + 1) + 4 = 4 * (idx + 2) by omega]
  have hRd1 : readReg st1 rd = ((val + 0x800) &&& (0xFFFFF000 : UInt32)) :=
    readReg_writeReg_self hRdNz
  have hRd2 : readReg st2 rd = val :=
    (readReg_writeReg_self hRdNz).trans (by rw [hRd1, lui_addi_materialize])
  refine ⟨st2, .step ⟨idx, by omega, hPc⟩ hStep0 (.step ⟨idx + 1, by omega, hPc1⟩ hStep1 (.zero st2)),
    hPc2, rfl, hRd2, ?_⟩
  intro r hne
  have h2r : readReg st2 r = readReg st1 r := readReg_writeReg_other hne
  have h1r : readReg st1 r = readReg st r := readReg_writeReg_other hne
  rw [h2r, h1r]

private theorem exec_load_args {base argsBase : UInt32} {stubBytes : List UInt8}
    {prog : List Instr} {haltIdx : Nat} {startReg : Nat} {flat : List UInt32}
    (hDec : decodeProgram stubBytes = some prog)
    (hAlign : base.toNat % 4 = 0)
    (hBound : base.toNat + stubBytes.length ≤ 4294967296)
    (_hHaltLt : haltIdx < prog.length)
    (hStartGe : 10 ≤ startReg) :
    ∀ (n k idx : Nat) (st : MachineState),
      CodeLoaded st.mem base stubBytes →
      ArgsLoaded st.mem argsBase flat →
      readReg st regT0 = argsBase →
      (hLenF : k + n = flat.length) →
      flat.length ≤ 8 →
      idx + n ≤ haltIdx →
      (∀ j, j < n →
        prog[idx + j]? =
          some (.lw (startReg + (k + j)) Magnetite.Rv32i.regT0 (UInt32.ofNat ((k + j) * 4)))) →
      st.pc = base + UInt32.ofNat idx * 4 →
      ∃ st',
        RunInStub base haltIdx n st st' ∧
        st'.pc = base + UInt32.ofNat (idx + n) * 4 ∧
        st'.mem = st.mem ∧
        (∀ r, r < startReg + k ∨ startReg + (k + n) ≤ r → readReg st' r = readReg st r) ∧
        (∀ j (_hj : j < n), readReg st' (startReg + (k + j)) = flat[k + j]'(by omega))
  | 0, k, idx, st, _, _, _, _, _, _, _, hPc =>
      ⟨st, .zero st, by simpa using hPc, rfl, fun _ _ => rfl, fun _ hj => by omega⟩
  | n + 1, k, idx, st, hCode, hArgs, hT0, hLenF, hFlatLe, hIdxLt, hProg, hPc => by
      have hI0 : prog[idx]? = some (.lw (startReg + k) Magnetite.Rv32i.regT0 (UInt32.ofNat (k * 4))) := by
        simpa using hProg 0 (by omega)
      have hSext : sext12 (UInt32.ofNat (k * 4)) = UInt32.ofNat (4 * k) := by
        have hlt : (UInt32.ofNat (k * 4)).toNat < 2048 := by
          rw [u32_ofNat_toNat_lt (by omega)]; omega
        rw [sext12_of_lt_2048_direct _ hlt, Nat.mul_comm]
      have hRdW : readWordLE st.mem (readReg st Magnetite.Rv32i.regT0 + sext12 (UInt32.ofNat (k * 4))) =
          some (flat[k]'(by omega)) := by
        have hT0' : readReg st Magnetite.Rv32i.regT0 = argsBase := hT0
        rw [hT0', hSext]
        exact hArgs k (by omega)
      have hStep0 : stepUnified st =
          .ok { st with
            regs := writeReg st (startReg + k) (flat[k]'(by omega)),
            pc := st.pc + 4,
            steps := st.steps + 1 } := by
        rw [stepUnified_of_decoded hCode hDec hAlign hBound hI0 hPc]
        simp only [stepInstr, hRdW]
      let st1 : MachineState :=
        { st with
          regs := writeReg st (startReg + k) (flat[k]'(by omega)),
          pc := st.pc + 4,
          steps := st.steps + 1 }
      have hPc1 : st1.pc = base + UInt32.ofNat (idx + 1) * 4 := by
        show st.pc + 4 = _
        rw [hPc, u32_ofNat_mul4, u32_ofNat_mul4]
        have h4 : (4 : UInt32) = UInt32.ofNat 4 := rfl
        rw [h4, u32_add_ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega]
      have hT0_1 : readReg st1 regT0 = argsBase := by
        have hne : regT0 ≠ startReg + k := by simp [regT0]; omega
        rw [readReg_writeReg_other hne, hT0]
      have hProg1 : ∀ j, j < n →
          prog[(idx + 1) + j]? =
            some (.lw (startReg + ((k + 1) + j)) Magnetite.Rv32i.regT0 (UInt32.ofNat (((k + 1) + j) * 4))) := by
        intro j hj
        have := hProg (j + 1) (by omega)
        simpa [show idx + (j + 1) = (idx + 1) + j by omega,
          show k + (j + 1) = (k + 1) + j by omega] using this
      rcases exec_load_args hDec hAlign hBound _hHaltLt hStartGe n (k + 1) (idx + 1) st1
          hCode hArgs hT0_1 (by omega) hFlatLe (by omega) hProg1 hPc1 with
        ⟨st', hRun', hPc', hMem', hPres', hLoaded'⟩
      refine ⟨st', .step ⟨idx, by omega, hPc⟩ hStep0 hRun', ?_, hMem', ?_, ?_⟩
      · rw [hPc', show idx + 1 + n = idx + (n + 1) by omega]
      · intro r hr
        have hr1 : readReg st' r = readReg st1 r := hPres' r (by omega)
        have hr0 : readReg st1 r = readReg st r := readReg_writeReg_other (by omega)
        rw [hr1, hr0]
      · intro j hj
        cases j with
        | zero =>
            have hp : readReg st' (startReg + (k + 0)) = readReg st1 (startReg + (k + 0)) :=
              hPres' (startReg + (k + 0)) (by omega)
            rw [hp]
            exact readReg_writeReg_self (by omega)
        | succ j' =>
            have hl := hLoaded' j' (by omega)
            simpa [show k + 1 + j' = k + (j' + 1) by omega] using hl

private theorem getElem?_append_at {α : Type} (l1 l2 : List α) (j : Nat) :
    (l1 ++ l2)[l1.length + j]? = l2[j]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem stub_exec_to_entry {cfg : BootImageConfig} {entryIdx : Nat} {hasMem : Bool}
    {argWords : Nat} {flat : List UInt32} {st0 : MachineState}
    (hArgLe : argWords ≤ (if hasMem then 7 else 8))
    (hFlatLen : flat.length = argWords)
    (hEntLt : entryIdx < 16384)
    (hBaseAlign : cfg.imageBase.toNat % 4 = 0)
    (hStubBound : cfg.imageBase.toNat + (bootSetupInstrCount hasMem argWords + 2) * 4 ≤ 4294967296)
    (hCode : CodeLoaded st0.mem cfg.imageBase (emitBootStubBytes cfg entryIdx hasMem argWords))
    (hArgs : ArgsLoaded st0.mem cfg.argsBase flat)
    (hPc0 : st0.pc = cfg.imageBase) :
    let setupInstrs := bootSetupInstrCount hasMem argWords
    let haltPc := cfg.imageBase + UInt32.ofNat ((setupInstrs + 1) * 4)
    let codeBase := cfg.imageBase + UInt32.ofNat ((setupInstrs + 2) * 4)
    let startReg := if hasMem then regA1 else regA0
    ∃ stEntry,
      RunInStub cfg.imageBase (setupInstrs + 1) (setupInstrs + 1) st0 stEntry ∧
      stEntry.pc = codeBase + UInt32.ofNat entryIdx * 4 ∧
      stEntry.mem = st0.mem ∧
      readReg stEntry regSp = cfg.stackTop ∧
      readReg stEntry regRa = haltPc ∧
      (hasMem = true → readReg stEntry regA0 = cfg.memBase) ∧
      (∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg stEntry (startReg + k) = w) := by
  dsimp only
  let prog := emitBootStubInstrs cfg entryIdx hasMem argWords
  let stubBytes := emitBootStubBytes cfg entryIdx hasMem argWords
  let setupInstrs := bootSetupInstrCount hasMem argWords
  let haltIdx := setupInstrs + 1
  have hProgLen : prog.length = setupInstrs + 2 := emitBootStubInstrs_length cfg entryIdx hasMem argWords
  have hBytesLen : stubBytes.length = (setupInstrs + 2) * 4 := emitBootStubBytes_length cfg entryIdx hasMem argWords
  have hDec : decodeProgram stubBytes = some prog :=
    decodeProgram_encodeProgram prog (emitBootStubInstrs_wf cfg hArgLe hEntLt)
  have hBoundS : cfg.imageBase.toNat + stubBytes.length ≤ 4294967296 := by rw [hBytesLen]; exact hStubBound
  have hHaltEq : cfg.imageBase + UInt32.ofNat ((setupInstrs + 1) * 4) =
      cfg.imageBase + UInt32.ofNat haltIdx * 4 := by
    rw [u32_ofNat_mul4, Nat.mul_comm]
  rw [hHaltEq]
  let spInstrs := emitConst32Instrs Magnetite.Rv32i.regSp cfg.stackTop
  let argInstrs :=
    if argWords > 0 then
      let startReg := if hasMem then Magnetite.Rv32i.regA1 else Magnetite.Rv32i.regA0
      emitConst32Instrs Magnetite.Rv32i.regT0 cfg.argsBase ++
        emitLoadArgsInstrs startReg 0 argWords
    else []
  let memInstrs := if hasMem then emitConst32Instrs Magnetite.Rv32i.regA0 cfg.memBase else []
  let callInstr := Instr.jal Magnetite.Rv32i.regRa (UInt32.ofNat ((2 + entryIdx) * 4))
  let haltInstr := Instr.jal Magnetite.Rv32i.regZero 0
  have hProgEq : prog = spInstrs ++ argInstrs ++ memInstrs ++ [callInstr, haltInstr] := rfl
  have hSpLen : spInstrs.length = 2 := rfl
  have hArgLen : argInstrs.length = if argWords > 0 then 2 + argWords else 0 := by
    dsimp only [argInstrs]
    by_cases ha : argWords > 0
    · simp only [ha, ↓reduceIte, List.length_append, emitConst32Instrs, emitLoadArgsInstrs_length,
        List.length_cons, List.length_nil]
    · simp [ha]
  have hMemLen : memInstrs.length = if hasMem then 2 else 0 := by
    dsimp only [memInstrs]; cases hasMem <;> simp [emitConst32Instrs]
  have hSetupSum : setupInstrs = spInstrs.length + argInstrs.length + memInstrs.length := by
    dsimp only [setupInstrs, bootSetupInstrCount]; rw [hSpLen, hArgLen, hMemLen]
  have hSetupLe : setupInstrs ≤ 16 := by
    dsimp only [setupInstrs, bootSetupInstrCount]
    by_cases ha : argWords > 0 <;> cases hasMem <;> simp [ha] at hArgLe ⊢ <;> omega
  -- Step 1: sp := cfg.stackTop (2 instructions at indices 0, 1)
  have hSp0 : prog[0]? = some (.lui regSp ((cfg.stackTop + 0x800) &&& (0xFFFFF000 : UInt32))) := by
    rw [hProgEq]; rfl
  have hSp1 : prog[1]? = some (.addi regSp regSp (cfg.stackTop &&& 0xFFF)) := by
    rw [hProgEq]; rfl
  have hPc0' : st0.pc = cfg.imageBase + UInt32.ofNat 0 * 4 := by
    rw [hPc0]; apply u32_eq_of_toNat_eq; simp
  rcases exec_const32 (idx := 0) (haltIdx := haltIdx) hCode hDec hBaseAlign hBoundS
      (by omega) (by omega) hSp0 hSp1 (by decide) hPc0' with
    ⟨st1, hRun1, hPc1, hMem1, hSp_1, _⟩
  -- Step 2: optional args loading (argInstrs.length instructions starting at index 2)
  have hStage2 : ∃ st2,
      RunInStub cfg.imageBase haltIdx argInstrs.length st1 st2 ∧
      st2.pc = cfg.imageBase + UInt32.ofNat (2 + argInstrs.length) * 4 ∧
      st2.mem = st0.mem ∧
      readReg st2 regSp = cfg.stackTop ∧
      (∀ (k : Nat) (w : UInt32), flat[k]? = some w →
        readReg st2 ((if hasMem then regA1 else regA0) + k) = w) := by
    by_cases ha : argWords > 0
    · have hArgL : argInstrs.length = 2 + argWords := by rw [hArgLen]; simp [ha]
      have hArgEq : argInstrs = emitConst32Instrs Magnetite.Rv32i.regT0 cfg.argsBase ++
          emitLoadArgsInstrs (if hasMem then Magnetite.Rv32i.regA1 else Magnetite.Rv32i.regA0) 0 argWords := by
        dsimp only [argInstrs]; simp [ha]
      have hT0Eq : Magnetite.Rv32i.regT0 = regT0 := rfl
      have hT0_i0 : prog[2]? = some (.lui regT0 ((cfg.argsBase + 0x800) &&& (0xFFFFF000 : UInt32))) := by
        rw [hProgEq, List.append_assoc, List.append_assoc]
        have h1 := getElem?_append_at spInstrs (argInstrs ++ (memInstrs ++ [callInstr, haltInstr])) 0
        rw [hSpLen] at h1
        rw [h1, hArgEq, emitConst32Instrs, hT0Eq]; rfl
      have hT0_i1 : prog[3]? = some (.addi regT0 regT0 (cfg.argsBase &&& 0xFFF)) := by
        rw [hProgEq, List.append_assoc, List.append_assoc]
        have h1 := getElem?_append_at spInstrs (argInstrs ++ (memInstrs ++ [callInstr, haltInstr])) 1
        rw [hSpLen] at h1
        rw [h1, hArgEq, emitConst32Instrs, hT0Eq]; rfl
      have hCode1 : CodeLoaded st1.mem cfg.imageBase stubBytes := by rw [hMem1]; exact hCode
      rcases exec_const32 (idx := 2) (haltIdx := haltIdx) hCode1 hDec hBaseAlign hBoundS
          (by omega) (by omega) hT0_i0 hT0_i1 (by decide) hPc1 with
        ⟨st1b, hRun1b, hPc1b, hMem1b, hT0_1b, hPres1b⟩
      have hCode1b : CodeLoaded st1b.mem cfg.imageBase stubBytes := by rw [hMem1b, hMem1]; exact hCode
      have hArgs1b : ArgsLoaded st1b.mem cfg.argsBase flat := by rw [hMem1b, hMem1]; exact hArgs
      have hStartEq : (if hasMem then regA1 else regA0) =
          (if hasMem then Magnetite.Rv32i.regA1 else Magnetite.Rv32i.regA0) := by cases hasMem <;> rfl
      have hStartGe : 10 ≤ (if hasMem then regA1 else regA0) := by
        cases hasMem <;> simp [regA0, regA1]
      have hLwProg : ∀ j, j < argWords →
          prog[4 + j]? =
            some (.lw ((if hasMem then regA1 else regA0) + (0 + j)) Magnetite.Rv32i.regT0
              (UInt32.ofNat ((0 + j) * 4))) := by
        intro j hj
        rw [hProgEq, List.append_assoc, List.append_assoc, hArgEq, List.append_assoc, ← List.append_assoc spInstrs]
        have hPrefLen : (spInstrs ++ emitConst32Instrs Magnetite.Rv32i.regT0 cfg.argsBase).length = 4 := rfl
        have h1 := getElem?_append_at
          (spInstrs ++ emitConst32Instrs Magnetite.Rv32i.regT0 cfg.argsBase)
          (emitLoadArgsInstrs (if hasMem then Magnetite.Rv32i.regA1 else Magnetite.Rv32i.regA0) 0 argWords ++
            (memInstrs ++ [callInstr, haltInstr])) j
        rw [hPrefLen] at h1
        rw [h1, List.getElem?_append_left (by rw [emitLoadArgsInstrs_length]; exact hj)]
        rw [emitLoadArgsInstrs_getElem? _ 0 argWords j hj, hStartEq]
      rcases exec_load_args (haltIdx := haltIdx) (startReg := if hasMem then regA1 else regA0)
          hDec hBaseAlign hBoundS (by omega) hStartGe
          argWords 0 4 st1b hCode1b hArgs1b hT0_1b (by omega) (by cases hasMem <;> simp at hArgLe <;> omega)
          (by omega) hLwProg hPc1b with
        ⟨st2, hRun2, hPc2, hMem2, hPres2, hLoaded2⟩
      refine ⟨st2, ?_, ?_, by rw [hMem2, hMem1b, hMem1], ?_, ?_⟩
      · rw [hArgL]; exact runInStub_trans hRun1b hRun2
      · rw [hArgL, hPc2, show 4 + argWords = 2 + (2 + argWords) by omega]
      · have hSp2 : readReg st2 regSp = readReg st1b regSp :=
          hPres2 regSp (by left; have : regSp = 2 := rfl; omega)
        have hSp1b : readReg st1b regSp = readReg st1 regSp :=
          hPres1b regSp (by decide)
        rw [hSp2, hSp1b, hSp_1]
      · intro k w hkw
        have hkLt : k < argWords := by
          have := (List.getElem?_eq_some_iff.mp hkw).1; omega
        have hEqW : flat[k]'(by omega) = w := by
          have := List.getElem?_eq_getElem (by omega : k < flat.length)
          rw [this] at hkw; exact Option.some.inj hkw
        have hL := hLoaded2 k hkLt
        simpa [hEqW] using hL
    · have hArg0 : argWords = 0 := by omega
      have hArgL0 : argInstrs.length = 0 := by rw [hArgLen]; simp [ha]
      refine ⟨st1, ?_, by rw [hArgL0]; simpa using hPc1, hMem1, hSp_1, ?_⟩
      · rw [hArgL0]; exact .zero st1
      · intro k w hkw
        have := (List.getElem?_eq_some_iff.mp hkw).1; omega
  rcases hStage2 with ⟨st2, hRun2, hPc2, hMem2, hSp_2, hFlat_2⟩
  -- Step 3: optional a0 := cfg.memBase (memInstrs.length instructions)
  have hStage3 : ∃ st3,
      RunInStub cfg.imageBase haltIdx memInstrs.length st2 st3 ∧
      st3.pc = cfg.imageBase + UInt32.ofNat setupInstrs * 4 ∧
      st3.mem = st0.mem ∧
      readReg st3 regSp = cfg.stackTop ∧
      (hasMem = true → readReg st3 regA0 = cfg.memBase) ∧
      (∀ (k : Nat) (w : UInt32), flat[k]? = some w →
        readReg st3 ((if hasMem then regA1 else regA0) + k) = w) := by
    cases hhm : hasMem with
    | false =>
        have hML0 : memInstrs.length = 0 := by rw [hMemLen, hhm]; rfl
        have hS : setupInstrs = 2 + argInstrs.length := by rw [hSetupSum, hSpLen, hML0]; omega
        refine ⟨st2, ?_, by rw [hS]; exact hPc2, hMem2, hSp_2, by simp, by simpa [hhm] using hFlat_2⟩
        rw [hML0]; exact .zero st2
    | true =>
        have hML2 : memInstrs.length = 2 := by rw [hMemLen, hhm]; rfl
        have hMEq : memInstrs = emitConst32Instrs Magnetite.Rv32i.regA0 cfg.memBase := by
          dsimp only [memInstrs]; simp [hhm]
        have hA0Eq : Magnetite.Rv32i.regA0 = regA0 := rfl
        have hS : setupInstrs = 2 + argInstrs.length + 2 := by rw [hSetupSum, hSpLen, hML2]
        have hIdxM : (spInstrs ++ argInstrs).length = 2 + argInstrs.length := by simp [hSpLen]
        have hM0 : prog[2 + argInstrs.length]? =
            some (.lui regA0 ((cfg.memBase + 0x800) &&& (0xFFFFF000 : UInt32))) := by
          rw [hProgEq, List.append_assoc (spInstrs ++ argInstrs)]
          have h1 := getElem?_append_at (spInstrs ++ argInstrs) (memInstrs ++ [callInstr, haltInstr]) 0
          rw [hIdxM, Nat.add_zero] at h1; rw [h1, hMEq, emitConst32Instrs, hA0Eq]; rfl
        have hM1 : prog[(2 + argInstrs.length) + 1]? =
            some (.addi regA0 regA0 (cfg.memBase &&& 0xFFF)) := by
          rw [hProgEq, List.append_assoc (spInstrs ++ argInstrs)]
          have h1 := getElem?_append_at (spInstrs ++ argInstrs) (memInstrs ++ [callInstr, haltInstr]) 1
          rw [hIdxM] at h1; rw [h1, hMEq, emitConst32Instrs, hA0Eq]; rfl
        have hCode2 : CodeLoaded st2.mem cfg.imageBase stubBytes := by rw [hMem2]; exact hCode
        rcases exec_const32 (idx := 2 + argInstrs.length) (haltIdx := haltIdx) hCode2 hDec hBaseAlign hBoundS
            (by omega) (by omega) hM0 hM1 (by decide) hPc2 with
          ⟨st3, hRun3, hPc3, hMem3, hA0_3, hPres3⟩
        refine ⟨st3, ?_, by rw [hS]; exact hPc3, by rw [hMem3, hMem2], ?_, fun _ => hA0_3, ?_⟩
        · rw [hML2]; exact hRun3
        · rw [hPres3 regSp (by decide), hSp_2]
        · intro k w hkw
          have hneA0 : (if true = true then regA1 else regA0) + k ≠ regA0 := by
            simp [regA0, regA1]; omega
          rw [hPres3 _ hneA0]
          simpa [hhm] using hFlat_2 k w hkw
  rcases hStage3 with ⟨st3, hRun3, hPc3, hMem3, hSp_3, hA0_3, hFlat_3⟩
  -- Step 4: jal ra, 4 * (2 + entryIdx) at index setupInstrs
  have hCallIdx : (spInstrs ++ argInstrs ++ memInstrs).length = setupInstrs := by
    simp [hSetupSum, Nat.add_assoc]
  have hCallI : prog[setupInstrs]? = some callInstr := by
    rw [hProgEq]
    have h1 := getElem?_append_at (spInstrs ++ argInstrs ++ memInstrs) [callInstr, haltInstr] 0
    rw [hCallIdx] at h1; simpa using h1
  have hCode3 : CodeLoaded st3.mem cfg.imageBase stubBytes := by rw [hMem3]; exact hCode
  have hRelLt : (UInt32.ofNat ((2 + entryIdx) * 4)).toNat < 1048576 := by
    rw [u32_ofNat_toNat_lt (by omega)]; omega
  have hSextJ : sext21 (UInt32.ofNat ((2 + entryIdx) * 4)) = UInt32.ofNat ((2 + entryIdx) * 4) :=
    sext21_of_lt_1048576 _ hRelLt
  have hTgtEq : st3.pc + sext21 (UInt32.ofNat ((2 + entryIdx) * 4)) =
      (cfg.imageBase + UInt32.ofNat ((setupInstrs + 2) * 4)) + UInt32.ofNat entryIdx * 4 := by
    rw [hPc3, hSextJ, u32_ofNat_mul4, u32_ofNat_mul4, u32_add_ofNat_add, u32_add_ofNat_add,
      show 4 * setupInstrs + (2 + entryIdx) * 4 = (setupInstrs + 2) * 4 + 4 * entryIdx by omega]
  have hTgtMod : (st3.pc + sext21 (UInt32.ofNat ((2 + entryIdx) * 4))).toNat % 4 = 0 := by
    rw [hPc3, hSextJ, u32_ofNat_mul4, u32_add_ofNat_add]
    rw [UInt32.toNat_add]
    have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
    have hm4 : (UInt32.ofNat (4 * setupInstrs + (2 + entryIdx) * 4)).toNat % 4 = 0 := by
      rw [u32_ofNat_toNat_lt (by omega)]; omega
    rw [h232]; omega
  have hStep4 : stepUnified st3 =
      .ok { st3 with
        regs := writeReg st3 regRa (st3.pc + 4),
        pc := st3.pc + sext21 (UInt32.ofNat ((2 + entryIdx) * 4)),
        steps := st3.steps + 1 } := by
    rw [stepUnified_of_decoded hCode3 hDec hBaseAlign hBoundS hCallI hPc3]
    simp only [stepInstr, callInstr, hTgtMod, beq_self_eq_true, ↓reduceIte]; rfl
  let stEntry : MachineState :=
    { st3 with
      regs := writeReg st3 regRa (st3.pc + 4),
      pc := st3.pc + sext21 (UInt32.ofNat ((2 + entryIdx) * 4)),
      steps := st3.steps + 1 }
  have hNe3 : st3.pc ≠ cfg.imageBase + UInt32.ofNat haltIdx * 4 := by
    rw [hPc3]
    exact pc_ne_of_idx_ne (n := setupInstrs + 2) (by omega) (by omega) (by omega) (by omega)
  have hNext3 : st3.pc + 4 = cfg.imageBase + UInt32.ofNat haltIdx * 4 := by
    rw [hPc3, u32_ofNat_mul4, u32_ofNat_mul4]
    have h4 : (4 : UInt32) = UInt32.ofNat 4 := rfl
    rw [h4, u32_add_ofNat_add, show 4 * setupInstrs + 4 = 4 * haltIdx by omega]
  have hRaE : readReg stEntry regRa = cfg.imageBase + UInt32.ofNat haltIdx * 4 :=
    (readReg_writeReg_self (by decide)).trans hNext3
  have hPresE : ∀ r, r ≠ regRa → readReg stEntry r = readReg st3 r :=
    fun _ hne => readReg_writeReg_other hne
  have hRunAll : RunInStub cfg.imageBase (setupInstrs + 1) (setupInstrs + 1) st0 stEntry := by
    have h12 := runInStub_trans hRun1 hRun2
    have h123 := runInStub_trans h12 hRun3
    have h1234 := runInStub_trans h123 (.step ⟨setupInstrs, by omega, hPc3⟩ hStep4 (.zero stEntry))
    have hTot : 2 + argInstrs.length + memInstrs.length + 1 = setupInstrs + 1 := by
      rw [hSetupSum, hSpLen]
    rwa [hTot] at h1234
  refine ⟨stEntry, hRunAll, hTgtEq, hMem3, ?_, hRaE, ?_, ?_⟩
  · rw [hPresE regSp (by decide), hSp_3]
  · intro hm; rw [hPresE regA0 (by decide)]; exact hA0_3 hm
  · intro k w hkw
    have hneRa : (if hasMem then regA1 else regA0) + k ≠ regRa := by
      cases hasMem <;> simp [regA0, regA1, regRa] <;> omega
    rw [hPresE _ hneRa]
    exact hFlat_3 k w hkw

/-! ## 5. Top-Level Soundness Theorem for `buildRv32iV2BootImage` -/

/--
**Soundness of `buildRv32iV2BootImage`.**

Composes `stub_exec_to_entry` directly with `v2_concrete_artifact_correct` (without reproving
Gate 1 or Gate 2). Whenever `buildRv32iV2BootImage orig opt plan codeBytes cfg = some bootImg`,
the emitted flat image `bootImg.imageBytes` satisfies `Rv32iV2BootImageCorrect orig cfg
bootImg.imageBytes bootImg.haltOffset`.
-/
theorem buildRv32iV2BootImage_sound
    (orig opt : ModuleV2) (cert : OptCert) (plan : Rv32iPlan) (codeBytes : List UInt8)
    (cfg : BootImageConfig) (bootImg : BootImage)
    (hBuild : buildRv32iV2BootImage orig opt cert plan codeBytes cfg = some bootImg) :
    Rv32iV2BootImageCorrect orig cfg bootImg.imageBytes bootImg.haltOffset := by
  unfold buildRv32iV2BootImage at hBuild
  by_cases hVal : (validateIrOpt orig opt cert && validateRv32iV2 opt plan codeBytes) = true
  · simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBuild
    simp only [Bool.and_eq_true] at hVal
    rcases hVal with ⟨hIr, hRv⟩
    cases hf : orig.functions[orig.entryFunc]? with
    | none => simp [hf] at hBuild
    | some fOrig =>
        cases hfp : plan.funcs[orig.entryFunc]? with
        | none => simp [hf, hfp] at hBuild
        | some fplan =>
            simp only [hf, hfp] at hBuild
            by_cases hEntOob : fplan.entryIdx * 4 ≥ codeBytes.length
            · simp [hEntOob] at hBuild
            · simp only [hEntOob, ↓reduceIte] at hBuild
              cases hArgW : funcEntryArgWords orig orig.entryFunc with
              | none => simp [hArgW] at hBuild
              | some argWords =>
                  simp only [hArgW] at hBuild
                  by_cases hArgGt : argWords > (if orig.memSize > 0 then 7 else 8)
                  · simp [hArgGt] at hBuild
                  · simp only [hArgGt, ↓reduceIte] at hBuild
                    cases hPeak : staticPeakStack (bootPlanFrameWeight plan) orig orig.entryFunc with
                    | none => simp [hPeak] at hBuild
                    | some staticPeak =>
                        simp only [hPeak] at hBuild
                        by_cases hPkGt : staticPeak > cfg.stackBudget.toNat
                        · simp [hPkGt] at hBuild
                        · simp only [hPkGt, ↓reduceIte] at hBuild
                          by_cases hAl : (cfg.imageBase.toNat % 4 != 0
                              || cfg.stackTop.toNat % 16 != 0
                              || cfg.memBase.toNat % 4 != 0
                              || cfg.argsBase.toNat % 4 != 0) = true
                          · simp [hAl] at hBuild
                          · simp only [hAl, Bool.false_eq_true, ↓reduceIte] at hBuild
                            by_cases hStkGt : cfg.stackBudget.toNat > cfg.stackTop.toNat
                            · simp [hStkGt] at hBuild
                            · simp only [hStkGt, ↓reduceIte] at hBuild
                              set hasMem : Bool := decide (orig.memSize > 0)
                              set setupInstrs := bootSetupInstrCount hasMem argWords
                              set haltOffset := (setupInstrs + 1) * 4
                              set stubBytesLen := (setupInstrs + 2) * 4
                              set imgLo := cfg.imageBase.toNat
                              set imgHi := imgLo + stubBytesLen + codeBytes.length
                              set stkHi := cfg.stackTop.toNat
                              set stkLo := stkHi - cfg.stackBudget.toNat
                              set memLo := cfg.memBase.toNat
                              set memHi := memLo + orig.memSize
                              set argLo := cfg.argsBase.toNat
                              set argHi := argLo + argWords * 4
                              by_cases hBnd : (imgHi > 4294967296 || memHi > 4294967296 || argHi > 4294967296) = true
                              · simp [hBnd] at hBuild
                              · simp only [hBnd, Bool.false_eq_true, ↓reduceIte] at hBuild
                                by_cases hDisj : (!regionsDisjoint imgLo imgHi stkLo stkHi
                                    || !regionsDisjoint imgLo imgHi memLo memHi
                                    || !regionsDisjoint memLo memHi stkLo stkHi
                                    || !regionsDisjoint argLo argHi imgLo imgHi
                                    || !regionsDisjoint argLo argHi stkLo stkHi
                                    || !regionsDisjoint argLo argHi memLo memHi) = true
                                · simp [hDisj] at hBuild
                                · simp only [hDisj, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hBuild
                                  subst hBuild
                                  -- Extract arithmetic & disjointness facts
                                  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or,
                                    Decidable.not_not] at hAl
                                  have hImgAlign : cfg.imageBase.toNat % 4 = 0 := hAl.1.1.1
                                  have hSpAlign  : cfg.stackTop.toNat % 16 = 0 := hAl.1.1.2
                                  have hMemAlign : cfg.memBase.toNat % 4 = 0 := hAl.1.2
                                  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBnd
                                  have hImgHiLe : imgHi ≤ 4294967296 := by omega
                                  have hMemHiLe : memHi ≤ 4294967296 := by omega
                                  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or,
                                    Bool.not_eq_false] at hDisj
                                  have hDisjImgStk : MemDisjoint imgLo imgHi stkLo stkHi :=
                                    regionsDisjoint_implies_memDisjoint hDisj.1.1.1.1.1
                                  have hDisjImgMem : MemDisjoint imgLo imgHi memLo memHi :=
                                    regionsDisjoint_implies_memDisjoint hDisj.1.1.1.1.2
                                  have hDisjMemStk : MemDisjoint memLo memHi stkLo stkHi :=
                                    regionsDisjoint_implies_memDisjoint hDisj.1.1.1.2
                                  -- Extract codeBytes.length ≤ 65536 from validateRv32iV2
                                  have hCodeLenLe : codeBytes.length ≤ 65536 := by
                                    unfold validateRv32iV2 at hRv
                                    cases hvm : validateModuleV2 opt with
                                    | false => simp [hvm] at hRv
                                    | true =>
                                        simp only [hvm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRv
                                        by_cases hfl : (plan.funcs.length != opt.functions.length) = true
                                        · simp [hfl] at hRv
                                        · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hRv
                                          by_cases hcl : codeBytes.length > 65536
                                          · simp [hcl] at hRv
                                          · omega
                                  have hEntLt : fplan.entryIdx < 16384 := by omega
                                  -- Compose existing v2_concrete_artifact_correct
                                  have hV2 := v2_concrete_artifact_correct orig opt cert plan codeBytes
                                    orig.entryFunc fplan.entryIdx staticPeak hIr hRv
                                    (by simp [hfp]) hPeak
                                  rcases hV2 with ⟨fOrig', b0Orig, hfOrig', hb0Orig, hV2Exec⟩
                                  rw [hf] at hfOrig'; cases hfOrig'
                                  have hArgLe : argWords ≤ (if hasMem then 7 else 8) := by
                                    dsimp only [hasMem]
                                    by_cases hm : orig.memSize > 0
                                    · simp only [hm, decide_true, ↓reduceIte] at hArgGt ⊢; omega
                                    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte] at hArgGt ⊢; omega
                                  have hStubLen : (emitBootStubBytes cfg fplan.entryIdx hasMem argWords).length = stubBytesLen :=
                                    emitBootStubBytes_length cfg fplan.entryIdx hasMem argWords
                                  have hCountArgs : countArgWords fOrig.valueTypes b0Orig.params = some argWords := by
                                    simp only [funcEntryArgWords, hf, hb0Orig] at hArgW
                                    exact hArgW
                                  refine ⟨fOrig, b0Orig, hf, hb0Orig, ?_, ?_⟩
                                  · simp only [List.length_append, hStubLen]; omega
                                  · intro args initMem finalMem retVal fuel st0
                                      hArgsMask hEval hCodeImg hArgsLd hLinLd hPc0
                                    dsimp only
                                    have ⟨hArity, _⟩ := evalModuleV2_arity_mem hEval hf hb0Orig
                                    have hFlatLen : (flattenU64Args fOrig b0Orig.params args).length = argWords :=
                                      countArgWords_len_flatten fOrig b0Orig.params args argWords hCountArgs hArity
                                    have ⟨hCodeStub, hCodeText⟩ := codeLoaded_split hCodeImg
                                    rw [hStubLen] at hCodeText
                                    -- Step A: Execute the startup stub from reset PC to entry function
                                    rcases stub_exec_to_entry hArgLe hFlatLen hEntLt hImgAlign
                                        (by omega) hCodeStub hArgsLd hPc0 with
                                      ⟨stEntry, hRunStub, hPcEntry, hMemEntry, hSpEntry, hRaEntry, hA0Entry, hFlatEntry⟩
                                    -- Step B: Invoke existing v2_concrete_artifact_correct on stEntry
                                    let codeBase := cfg.imageBase + UInt32.ofNat stubBytesLen
                                    have hCodeBaseNat : codeBase.toNat = imgLo + stubBytesLen :=
                                      u32_add_ofNat_toNat (by omega)
                                    have hCodeBaseAlign : codeBase.toNat % 4 = 0 := by
                                      rw [hCodeBaseNat]; omega
                                    have hCodeBaseBound : codeBase.toNat + codeBytes.length ≤ 4294967296 := by
                                      rw [hCodeBaseNat]; omega
                                    have hCodeMemDisj : MemDisjoint codeBase.toNat (codeBase.toNat + codeBytes.length)
                                        memLo memHi := by
                                      rw [hCodeBaseNat]
                                      exact memDisjoint_sub_left hDisjImgMem (by omega) (by omega)
                                    have hCodeStkDisj : MemDisjoint codeBase.toNat (codeBase.toNat + codeBytes.length)
                                        ((readReg stEntry regSp).toNat - cfg.stackBudget.toNat) (readReg stEntry regSp).toNat := by
                                      rw [hCodeBaseNat, hSpEntry]
                                      exact memDisjoint_sub_left hDisjImgStk (by omega) (by omega)
                                    have hMemStkDisj : MemDisjoint memLo memHi
                                        ((readReg stEntry regSp).toNat - cfg.stackBudget.toNat) (readReg stEntry regSp).toNat := by
                                      rw [hSpEntry]; exact hDisjMemStk
                                    have hHaltNat : (cfg.imageBase + UInt32.ofNat haltOffset).toNat = imgLo + haltOffset :=
                                      u32_add_ofNat_toNat (by omega)
                                    have hRaAlign : (readReg stEntry regRa).toNat % 4 = 0 := by
                                      rw [hRaEntry, hHaltNat]; omega
                                    have hRaOut : (readReg stEntry regRa).toNat < codeBase.toNat ∨
                                        codeBase.toNat + codeBytes.length ≤ (readReg stEntry regRa).toNat := by
                                      left; rw [hRaEntry, hHaltNat, hCodeBaseNat]; omega
                                    have hA0Pre : orig.memSize > 0 → readReg stEntry regA0 = cfg.memBase := by
                                      intro hm; exact hA0Entry (by dsimp only [hasMem]; exact decide_eq_true hm)
                                    have hFlatPre :
                                        let flat := flattenU64Args fOrig b0Orig.params args
                                        let startReg := if orig.memSize > 0 then regA1 else regA0
                                        ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg stEntry (startReg + k) = w := by
                                      dsimp only
                                      intro k w hkw
                                      have hStEq : (if orig.memSize > 0 then regA1 else regA0) =
                                          (if hasMem = true then regA1 else regA0) := by
                                        dsimp only [hasMem]
                                        by_cases hm : orig.memSize > 0 <;> simp [hm]
                                      rw [hStEq]
                                      exact hFlatEntry k w hkw
                                    have hCodeTextE : CodeLoaded stEntry.mem codeBase codeBytes := by
                                      rw [hMemEntry]; exact hCodeText
                                    have hLinE : LinearMemLoaded stEntry.mem cfg.memBase initMem := by
                                      rw [hMemEntry]; exact hLinLd
                                    rcases hV2Exec args initMem finalMem retVal fuel codeBase cfg.memBase
                                        stEntry cfg.stackBudget.toNat
                                        hArgsMask hEval hCodeBaseAlign hCodeBaseBound hMemAlign hMemHiLe
                                        hCodeMemDisj hCodeTextE hLinE hPcEntry
                                        (by rw [hSpEntry]; exact hSpAlign) hRaAlign hRaOut
                                        (by rw [hSpEntry]; omega) (by omega)
                                        hCodeStkDisj hMemStkDisj hA0Pre hFlatPre with
                                      ⟨stepsBody, stFinal, hRunBody, hPcFinal, hSpFinal, _, hA0F, hA1F,
                                        hCodeTextF, hLinF, hOutF⟩
                                    -- Step C: Compose stub + body execution and reassemble full image preservation
                                    rw [hRaEntry] at hRunBody hPcFinal
                                    rw [hSpEntry] at hSpFinal hOutF
                                    rw [hMemEntry] at hOutF
                                    have hRunStubA : RunAvoiding (cfg.imageBase + UInt32.ofNat haltOffset) (setupInstrs + 1) st0 stEntry :=
                                      runInStub_to_runAvoiding hRunStub fun i hi => by
                                        rw [show cfg.imageBase + UInt32.ofNat haltOffset = cfg.imageBase + UInt32.ofNat (setupInstrs + 1) * 4 by
                                          dsimp only [haltOffset]; rw [u32_ofNat_mul4, Nat.mul_comm]]
                                        exact pc_ne_of_idx_ne (n := setupInstrs + 2) (by omega) (by omega) (by omega) (by omega)
                                    have hRunTotal := runAvoiding_compose_runUntil hRunStubA hRunBody
                                    have hStubStkDisj : MemDisjoint imgLo (imgLo + stubBytesLen) stkLo stkHi :=
                                      memDisjoint_sub_left hDisjImgStk (Nat.le_refl _) (by omega)
                                    have hStubMemDisj : MemDisjoint imgLo (imgLo + stubBytesLen) memLo memHi :=
                                      memDisjoint_sub_left hDisjImgMem (Nat.le_refl _) (by omega)
                                    have hCodeStubF : CodeLoaded stFinal.mem cfg.imageBase
                                        (emitBootStubBytes cfg fplan.entryIdx hasMem argWords) :=
                                      codeLoaded_of_memEqOutside2 hCodeStub (by rw [hStubLen]; omega)
                                        (by rw [hStubLen]; exact hStubStkDisj)
                                        (by rw [hStubLen]; exact hStubMemDisj) hOutF
                                    have hCodeImgF : CodeLoaded stFinal.mem cfg.imageBase
                                        (emitBootStubBytes cfg fplan.entryIdx hasMem argWords ++ codeBytes) :=
                                      codeLoaded_append hCodeStubF (by rw [hStubLen]; exact hCodeTextF)
                                    -- Step D: Prove halt instruction `jal x0, 0` parks cleanly at haltPc
                                    have hStubDec : decodeProgram (emitBootStubBytes cfg fplan.entryIdx hasMem argWords) =
                                        some (emitBootStubInstrs cfg fplan.entryIdx hasMem argWords) :=
                                      decodeProgram_encodeProgram _ (emitBootStubInstrs_wf cfg hArgLe hEntLt)
                                    have hHaltI : (emitBootStubInstrs cfg fplan.entryIdx hasMem argWords)[setupInstrs + 1]? =
                                        some (.jal Magnetite.Rv32i.regZero 0) := by
                                      unfold emitBootStubInstrs
                                      have hPrefLen :
                                          (emitConst32Instrs Magnetite.Rv32i.regSp cfg.stackTop ++
                                            (if argWords > 0 then
                                              emitConst32Instrs Magnetite.Rv32i.regT0 cfg.argsBase ++
                                                emitLoadArgsInstrs (if hasMem then Magnetite.Rv32i.regA1 else Magnetite.Rv32i.regA0) 0 argWords
                                             else []) ++
                                            (if hasMem then emitConst32Instrs Magnetite.Rv32i.regA0 cfg.memBase else [])).length =
                                            setupInstrs := by
                                        dsimp only [setupInstrs, bootSetupInstrCount]
                                        by_cases ha : argWords > 0 <;> cases hasMem <;>
                                          simp [ha, emitConst32Instrs, emitLoadArgsInstrs_length] <;> omega
                                      have h1 := getElem?_append_at
                                        (emitConst32Instrs Magnetite.Rv32i.regSp cfg.stackTop ++
                                          (if argWords > 0 then
                                            emitConst32Instrs Magnetite.Rv32i.regT0 cfg.argsBase ++
                                              emitLoadArgsInstrs (if hasMem then Magnetite.Rv32i.regA1 else Magnetite.Rv32i.regA0) 0 argWords
                                           else []) ++
                                          (if hasMem then emitConst32Instrs Magnetite.Rv32i.regA0 cfg.memBase else []))
                                        [Instr.jal Magnetite.Rv32i.regRa (UInt32.ofNat ((2 + fplan.entryIdx) * 4)),
                                         Instr.jal Magnetite.Rv32i.regZero 0] 1
                                      rw [hPrefLen] at h1; simpa using h1
                                    have hPcFinalIdx : stFinal.pc = cfg.imageBase + UInt32.ofNat (setupInstrs + 1) * 4 := by
                                      rw [hPcFinal, u32_ofNat_mul4, Nat.mul_comm]
                                    have hPark : stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 } := by
                                      rw [stepUnified_of_decoded hCodeStubF hStubDec hImgAlign
                                        (by rw [hStubLen]; omega) hHaltI hPcFinalIdx]
                                      have hSext0 : sext21 0 = 0 := rfl
                                      have hModH : stFinal.pc.toNat % 4 = 0 := by rw [hPcFinal, hHaltNat]; omega
                                      simp only [stepInstr, hSext0, UInt32.add_zero, hModH,
                                        beq_self_eq_true, ↓reduceIte, writeReg, Magnetite.Rv32i.regZero]
                                    exact ⟨(setupInstrs + 1) + stepsBody, stFinal, hRunTotal,
                                      hPcFinal, hSpFinal, hA0F, hA1F, hCodeImgF, hLinF, hOutF, hPark⟩
  · simp [hVal] at hBuild

/--
**Trapped Soundness of `buildRv32iV2BootImage`.**

Whenever `buildRv32iV2BootImage orig opt cert plan codeBytes cfg = some bootImg` and
`evalModuleV2 orig orig.entryFunc args initMem fuel = .error .trapped` on canonically masked
arguments `args`, booting `bootImg.imageBytes` from `st0.pc = cfg.imageBase` (with arbitrary
reset registers `st0.regs`) reaches a 4-byte-aligned `trapPc` strictly inside the verified
`.text` section (`cfg.imageBase + stubBytesLen ≤ trapPc`, `trapPc + 4 ≤ cfg.imageBase + imageBytes.length`,
hence distinct from `haltPc = cfg.imageBase + haltOffset`), preserves the entire flat image and
all memory outside stack and linear memory, holds `0x0000006F` (`jal x0, 0`), and spins cleanly
forever without returning to `haltPc`.
-/
theorem buildRv32iV2BootImage_sound_trapped
    (orig opt : ModuleV2) (cert : OptCert) (plan : Rv32iPlan) (codeBytes : List UInt8)
    (cfg : BootImageConfig) (bootImg : BootImage)
    (hBuild : buildRv32iV2BootImage orig opt cert plan codeBytes cfg = some bootImg) :
    Rv32iV2BootImageTrapped orig cfg bootImg.imageBytes bootImg.stubBytesLen bootImg.haltOffset := by
  unfold buildRv32iV2BootImage at hBuild
  by_cases hVal : (validateIrOpt orig opt cert && validateRv32iV2 opt plan codeBytes) = true
  · simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBuild
    simp only [Bool.and_eq_true] at hVal
    rcases hVal with ⟨hIr, hRv⟩
    cases hf : orig.functions[orig.entryFunc]? with
    | none => simp [hf] at hBuild
    | some fOrig =>
        cases hfp : plan.funcs[orig.entryFunc]? with
        | none => simp [hf, hfp] at hBuild
        | some fplan =>
            simp only [hf, hfp] at hBuild
            by_cases hEntOob : fplan.entryIdx * 4 ≥ codeBytes.length
            · simp [hEntOob] at hBuild
            · simp only [hEntOob, ↓reduceIte] at hBuild
              cases hArgW : funcEntryArgWords orig orig.entryFunc with
              | none => simp [hArgW] at hBuild
              | some argWords =>
                  simp only [hArgW] at hBuild
                  by_cases hArgGt : argWords > (if orig.memSize > 0 then 7 else 8)
                  · simp [hArgGt] at hBuild
                  · simp only [hArgGt, ↓reduceIte] at hBuild
                    cases hPeak : staticPeakStack (bootPlanFrameWeight plan) orig orig.entryFunc with
                    | none => simp [hPeak] at hBuild
                    | some staticPeak =>
                        simp only [hPeak] at hBuild
                        by_cases hPkGt : staticPeak > cfg.stackBudget.toNat
                        · simp [hPkGt] at hBuild
                        · simp only [hPkGt, ↓reduceIte] at hBuild
                          by_cases hAl : (cfg.imageBase.toNat % 4 != 0
                              || cfg.stackTop.toNat % 16 != 0
                              || cfg.memBase.toNat % 4 != 0
                              || cfg.argsBase.toNat % 4 != 0) = true
                          · simp [hAl] at hBuild
                          · simp only [hAl, Bool.false_eq_true, ↓reduceIte] at hBuild
                            by_cases hStkGt : cfg.stackBudget.toNat > cfg.stackTop.toNat
                            · simp [hStkGt] at hBuild
                            · simp only [hStkGt, ↓reduceIte] at hBuild
                              set hasMem : Bool := decide (orig.memSize > 0)
                              set setupInstrs := bootSetupInstrCount hasMem argWords
                              set haltOffset := (setupInstrs + 1) * 4
                              set stubBytesLen := (setupInstrs + 2) * 4
                              set imgLo := cfg.imageBase.toNat
                              set imgHi := imgLo + stubBytesLen + codeBytes.length
                              set stkHi := cfg.stackTop.toNat
                              set stkLo := stkHi - cfg.stackBudget.toNat
                              set memLo := cfg.memBase.toNat
                              set memHi := memLo + orig.memSize
                              set argLo := cfg.argsBase.toNat
                              set argHi := argLo + argWords * 4
                              by_cases hBnd : (imgHi > 4294967296 || memHi > 4294967296 || argHi > 4294967296) = true
                              · simp [hBnd] at hBuild
                              · simp only [hBnd, Bool.false_eq_true, ↓reduceIte] at hBuild
                                by_cases hDisj : (!regionsDisjoint imgLo imgHi stkLo stkHi
                                    || !regionsDisjoint imgLo imgHi memLo memHi
                                    || !regionsDisjoint memLo memHi stkLo stkHi
                                    || !regionsDisjoint argLo argHi imgLo imgHi
                                    || !regionsDisjoint argLo argHi stkLo stkHi
                                    || !regionsDisjoint argLo argHi memLo memHi) = true
                                · simp [hDisj] at hBuild
                                · simp only [hDisj, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hBuild
                                  subst hBuild
                                  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or,
                                    Decidable.not_not] at hAl
                                  have hImgAlign : cfg.imageBase.toNat % 4 = 0 := hAl.1.1.1
                                  have hSpAlign  : cfg.stackTop.toNat % 16 = 0 := hAl.1.1.2
                                  have hMemAlign : cfg.memBase.toNat % 4 = 0 := hAl.1.2
                                  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBnd
                                  have hImgHiLe : imgHi ≤ 4294967296 := by omega
                                  have hMemHiLe : memHi ≤ 4294967296 := by omega
                                  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or,
                                    Bool.not_eq_false] at hDisj
                                  have hDisjImgStk : MemDisjoint imgLo imgHi stkLo stkHi :=
                                    regionsDisjoint_implies_memDisjoint hDisj.1.1.1.1.1
                                  have hDisjImgMem : MemDisjoint imgLo imgHi memLo memHi :=
                                    regionsDisjoint_implies_memDisjoint hDisj.1.1.1.1.2
                                  have hDisjMemStk : MemDisjoint memLo memHi stkLo stkHi :=
                                    regionsDisjoint_implies_memDisjoint hDisj.1.1.1.2
                                  have hCodeLenLe : codeBytes.length ≤ 65536 := by
                                    unfold validateRv32iV2 at hRv
                                    cases hvm : validateModuleV2 opt with
                                    | false => simp [hvm] at hRv
                                    | true =>
                                        simp only [hvm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRv
                                        by_cases hfl : (plan.funcs.length != opt.functions.length) = true
                                        · simp [hfl] at hRv
                                        · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hRv
                                          by_cases hcl : codeBytes.length > 65536
                                          · simp [hcl] at hRv
                                          · omega
                                  have hEntLt : fplan.entryIdx < 16384 := by omega
                                  have hV2 := v2_concrete_artifact_trapped orig opt cert plan codeBytes
                                    orig.entryFunc fplan.entryIdx staticPeak hIr hRv
                                    (by simp [hfp]) hPeak
                                  rcases hV2 with ⟨fOrig', b0Orig, hfOrig', hb0Orig, hV2Exec⟩
                                  rw [hf] at hfOrig'; cases hfOrig'
                                  have hArgLe : argWords ≤ (if hasMem then 7 else 8) := by
                                    dsimp only [hasMem]
                                    by_cases hm : orig.memSize > 0
                                    · simp only [hm, decide_true, ↓reduceIte] at hArgGt ⊢; omega
                                    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte] at hArgGt ⊢; omega
                                  have hStubLen : (emitBootStubBytes cfg fplan.entryIdx hasMem argWords).length = stubBytesLen :=
                                    emitBootStubBytes_length cfg fplan.entryIdx hasMem argWords
                                  have hCountArgs : countArgWords fOrig.valueTypes b0Orig.params = some argWords := by
                                    simp only [funcEntryArgWords, hf, hb0Orig] at hArgW
                                    exact hArgW
                                  refine ⟨fOrig, b0Orig, hf, hb0Orig, by dsimp only [haltOffset, stubBytesLen]; omega, ?_, ?_⟩
                                  · simp only [List.length_append, hStubLen]; omega
                                  · intro args initMem fuel st0 hArgsMask hEval hCodeImg hArgsLd hLinLd hPc0
                                    dsimp only
                                    have hArity : args.length = b0Orig.params.length := by
                                      unfold evalModuleV2 at hEval
                                      cases hvm : validateModuleV2 orig with
                                      | false => simp [hvm] at hEval
                                      | true =>
                                          simp only [hvm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hf] at hEval
                                          cases hAr : (args.length != fOrig.paramCount) with
                                          | true => simp [hAr] at hEval
                                          | false =>
                                              have hB0Len : b0Orig.params.length = fOrig.paramCount := by
                                                unfold validateModuleV2 at hvm; simp only [Bool.and_eq_true] at hvm
                                                have hvf := List.all_eq_true.mp hvm.2 fOrig (List.mem_of_getElem? hf)
                                                unfold validateFunctionV2 at hvf
                                                cases h1 : (!isValidAsciiName fOrig.name || fOrig.blocks.isEmpty) with
                                                | true => simp [h1] at hvf
                                                | false =>
                                                    simp only [h1, Bool.false_eq_true, ↓reduceIte, hb0Orig] at hvf
                                                    cases hpc : (b0Orig.params.length != fOrig.paramCount) with
                                                    | true => simp [hpc] at hvf
                                                    | false => exact bne_eq_false_iff_eq.mp hpc
                                              exact (bne_eq_false_iff_eq.mp hAr).trans hB0Len.symm
                                    have hFlatLen : (flattenU64Args fOrig b0Orig.params args).length = argWords :=
                                      countArgWords_len_flatten fOrig b0Orig.params args argWords hCountArgs hArity
                                    have ⟨hCodeStub, hCodeText⟩ := codeLoaded_split hCodeImg
                                    rw [hStubLen] at hCodeText
                                    rcases stub_exec_to_entry hArgLe hFlatLen hEntLt hImgAlign
                                        (by omega) hCodeStub hArgsLd hPc0 with
                                      ⟨stEntry, hRunStub, hPcEntry, hMemEntry, hSpEntry, hRaEntry, hA0Entry, hFlatEntry⟩
                                    let codeBase := cfg.imageBase + UInt32.ofNat stubBytesLen
                                    have hCodeBaseNat : codeBase.toNat = imgLo + stubBytesLen :=
                                      u32_add_ofNat_toNat (by omega)
                                    have hCodeBaseAlign : codeBase.toNat % 4 = 0 := by
                                      rw [hCodeBaseNat]; omega
                                    have hCodeBaseBound : codeBase.toNat + codeBytes.length ≤ 4294967296 := by
                                      rw [hCodeBaseNat]; omega
                                    have hCodeMemDisj : MemDisjoint codeBase.toNat (codeBase.toNat + codeBytes.length)
                                        memLo memHi := by
                                      rw [hCodeBaseNat]
                                      exact memDisjoint_sub_left hDisjImgMem (by omega) (by omega)
                                    have hCodeStkDisj : MemDisjoint codeBase.toNat (codeBase.toNat + codeBytes.length)
                                        ((readReg stEntry regSp).toNat - cfg.stackBudget.toNat) (readReg stEntry regSp).toNat := by
                                      rw [hCodeBaseNat, hSpEntry]
                                      exact memDisjoint_sub_left hDisjImgStk (by omega) (by omega)
                                    have hMemStkDisj : MemDisjoint memLo memHi
                                        ((readReg stEntry regSp).toNat - cfg.stackBudget.toNat) (readReg stEntry regSp).toNat := by
                                      rw [hSpEntry]; exact hDisjMemStk
                                    have hHaltNat : (cfg.imageBase + UInt32.ofNat haltOffset).toNat = imgLo + haltOffset :=
                                      u32_add_ofNat_toNat (by omega)
                                    have hRaAlign : (readReg stEntry regRa).toNat % 4 = 0 := by
                                      rw [hRaEntry, hHaltNat]; omega
                                    have hA0Pre : orig.memSize > 0 → readReg stEntry regA0 = cfg.memBase := by
                                      intro hm; exact hA0Entry (by dsimp only [hasMem]; exact decide_eq_true hm)
                                    have hFlatPre :
                                        let flat := flattenU64Args fOrig b0Orig.params args
                                        let startReg := if orig.memSize > 0 then regA1 else regA0
                                        ∀ (k : Nat) (w : UInt32), flat[k]? = some w → readReg stEntry (startReg + k) = w := by
                                      dsimp only
                                      intro k w hkw
                                      have hStEq : (if orig.memSize > 0 then regA1 else regA0) =
                                          (if hasMem = true then regA1 else regA0) := by
                                        dsimp only [hasMem]
                                        by_cases hm : orig.memSize > 0 <;> simp [hm]
                                      rw [hStEq]
                                      exact hFlatEntry k w hkw
                                    have hCodeTextE : CodeLoaded stEntry.mem codeBase codeBytes := by
                                      rw [hMemEntry]; exact hCodeText
                                    have hLinE : LinearMemLoaded stEntry.mem cfg.memBase initMem := by
                                      rw [hMemEntry]; exact hLinLd
                                    rcases hV2Exec args initMem fuel codeBase cfg.memBase
                                        stEntry cfg.stackBudget.toNat
                                        hArgsMask hEval hCodeBaseAlign hCodeBaseBound hMemAlign hMemHiLe
                                        hCodeMemDisj hCodeTextE hLinE hPcEntry
                                        (by rw [hSpEntry]; exact hSpAlign) hRaAlign
                                        (by rw [hSpEntry]; omega) (by omega)
                                        hCodeStkDisj hMemStkDisj hA0Pre hFlatPre with
                                      ⟨stepsBody, trapPc, stFinal, hTAl, hTLo, hTHi, hRunBody, hTPc,
                                        hCodeTextF, hOutF, hTWord, hTDec, hTPark⟩
                                    rw [hSpEntry] at hOutF
                                    rw [hMemEntry] at hOutF
                                    have hRunStubA : RunAvoiding trapPc (setupInstrs + 1) st0 stEntry :=
                                      runInStub_to_runAvoiding hRunStub fun i hi heq => by
                                        have ht := congrArg UInt32.toNat heq
                                        rw [u32_ofNat_mul4, u32_add_ofNat_toNat (by omega)] at ht
                                        omega
                                    have hRunTotal := runAvoiding_compose_runUntil hRunStubA hRunBody
                                    have hStubStkDisj : MemDisjoint imgLo (imgLo + stubBytesLen) stkLo stkHi :=
                                      memDisjoint_sub_left hDisjImgStk (Nat.le_refl _) (by omega)
                                    have hStubMemDisj : MemDisjoint imgLo (imgLo + stubBytesLen) memLo memHi :=
                                      memDisjoint_sub_left hDisjImgMem (Nat.le_refl _) (by omega)
                                    have hCodeStubF : CodeLoaded stFinal.mem cfg.imageBase
                                        (emitBootStubBytes cfg fplan.entryIdx hasMem argWords) :=
                                      codeLoaded_of_memEqOutside2 hCodeStub (by rw [hStubLen]; omega)
                                        (by rw [hStubLen]; exact hStubStkDisj)
                                        (by rw [hStubLen]; exact hStubMemDisj) hOutF
                                    have hCodeImgF : CodeLoaded stFinal.mem cfg.imageBase
                                        (emitBootStubBytes cfg fplan.entryIdx hasMem argWords ++ codeBytes) :=
                                      codeLoaded_append hCodeStubF (by rw [hStubLen]; exact hCodeTextF)
                                    have hTrapNeHalt : trapPc ≠ cfg.imageBase + UInt32.ofNat haltOffset := by
                                      intro heq
                                      have ht := congrArg UInt32.toNat heq
                                      rw [hHaltNat] at ht
                                      omega
                                    exact ⟨(setupInstrs + 1) + stepsBody, trapPc, stFinal, hTAl,
                                      by rw [hCodeBaseNat] at hTLo; exact hTLo,
                                      by rw [List.length_append, hStubLen]; rw [hCodeBaseNat] at hTHi; omega,
                                      hTrapNeHalt, hRunTotal, hTPc, hCodeImgF, hOutF, hTWord, hTDec, hTPark⟩
  · simp [hVal] at hBuild

end Magnetite.Proofs.Rv32iV2BootImage
