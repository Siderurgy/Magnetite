import Magnetite.MiniIRv2.Spec
import Magnetite.MiniIRv2.OptValidatorSpec
import Magnetite.Rv32i.Syntax
import Magnetite.Rv32i.Encode
import Magnetite.Rv32i.V2ValidatorSpec
import Magnetite.Rv32i.V2BootImageSpec
import Magnetite.Rv32i.V2BranchTraceSpec
import Magnetite.Proofs.V2OptValidator
import Magnetite.Proofs.Rv32iV2Validator
import Magnetite.Proofs.Rv32iV2BootImage

/-!
# RV32I & Boot-Image Branch Traceability Soundness and Completeness

Proves soundness, completeness (totality over every `TermV2.brIf` in `orig`),
and strict `(funcIdx, origBlock)` ordering/uniqueness for:

- `extractRv32iV2BranchTrace` (standalone `.text` bytes), and
- `extractRv32iV2BootBranchTrace` (bootable flat image bytes loaded at `cfg.imageBase`).

For every `TermV2.brIf` in `orig`, either:
1. It survived Gate 1 and was emitted as a real RV32I conditional branch instruction
   (`beq rs1, x0, imm13` or `bne rs1, x0, imm13`), decoded directly from the raw `.text`
   or boot-image bytes at the exact reported PC offset / absolute PC, with proved
   taken/fallthrough edge PCs and `then`/`else` block-entry PCs; or
2. Gate 1 eliminated it via a proved semantic-preserving rule (`ConstantFolded`,
   `SameTargetFolded`, `JumpThreaded`, or `DeadBlock` unreachability).

Standard Lean axioms only (no `sorry`, no `admit`, no `bv_decide`, no `native_decide`).
-/

namespace Magnetite.Proofs.Rv32iV2BranchTrace

open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.Rv32i
open Magnetite.Rv32i.Encode
open Magnetite.Rv32i.V2ValidatorSpec
open Magnetite.Rv32i.V2BootImageSpec
open Magnetite.Rv32i.V2BranchTraceSpec
open Magnetite.Proofs.V2OptValidator
open Magnetite.Proofs.Rv32iV2Validator
open Magnetite.Proofs.Rv32iV2BootImage

/-! ## 1. Helper Lemmas from Gate 2 Validation -/

private theorem validateSingleRv32iBlock_of_validateRv32iV2
    {opt : ModuleV2} {plan : Rv32iPlan} {codeBytes : List UInt8} {prog : List Instr}
    {fi bi : Nat} {optF : FunctionV2} {fplan : Rv32iFuncPlan}
    (hVal : validateRv32iV2 opt plan codeBytes = true)
    (hDec : decodeProgram codeBytes = some prog)
    (hF : opt.functions[fi]? = some optF)
    (hFP : plan.funcs[fi]? = some fplan)
    (hBiLt : bi < optF.blocks.length) :
    validateSingleRv32iBlock opt plan optF fplan prog bi = true := by
  unfold validateRv32iV2 at hVal
  split at hVal
  · cases hVal
  · split at hVal
    · cases hVal
    · split at hVal
      · cases hVal
      · unfold decodeCodeBytes at hVal
        by_cases hEmpty : codeBytes.isEmpty = true
        · simp [hEmpty] at hVal
        · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte, hDec] at hVal
          unfold validatePlanFuncs at hVal
          have hFiLt : fi < opt.functions.length := (List.getElem?_eq_some_iff.mp hF).1
          have hMemFi : fi ∈ List.range opt.functions.length := List.mem_range.mpr hFiLt
          have hAllF := List.all_eq_true.mp hVal fi hMemFi
          rw [hF, hFP] at hAllF; dsimp only at hAllF
          have hBlocks := (Bool.and_eq_true_iff.mp hAllF).2
          unfold validateFuncBlocks at hBlocks
          exact List.all_eq_true.mp hBlocks bi (List.mem_range.mpr hBiLt)

theorem validateRv32iV2_block_bounds
    {opt : ModuleV2} {plan : Rv32iPlan} {codeBytes : List UInt8} {prog : List Instr}
    {fi bi : Nat} {optF : FunctionV2} {fplan : Rv32iFuncPlan} {bplan : Rv32iBlockPlan}
    (hVal : validateRv32iV2 opt plan codeBytes = true)
    (hDec : decodeProgram codeBytes = some prog)
    (hF : opt.functions[fi]? = some optF)
    (hFP : plan.funcs[fi]? = some fplan)
    (hBiLt : bi < optF.blocks.length)
    (hBP : fplan.blocks[bi]? = some bplan) :
    bplan.startIdx ≤ bplan.endIdx ∧ bplan.endIdx ≤ prog.length := by
  have hSB := validateSingleRv32iBlock_of_validateRv32iV2 hVal hDec hF hFP hBiLt
  unfold validateSingleRv32iBlock at hSB
  have hB : optF.blocks[bi]? = some optF.blocks[bi] := List.getElem?_eq_getElem hBiLt
  rw [hB, hBP] at hSB; dsimp only at hSB
  split at hSB
  · cases hSB
  · rename_i hNotBad
    have h1 : ¬(bplan.startIdx > bplan.endIdx) := fun hgt =>
      hNotBad (by simp [hgt])
    have h2 : ¬(bplan.endIdx > prog.length) := fun hgt =>
      hNotBad (by simp [hgt])
    omega

theorem validateModuleV2_brIf_targets_lt
    {m : ModuleV2} {fi bi cond tt et : Nat} {ta ea : List Nat} {f : FunctionV2} {b : BlockV2}
    (hVal : validateModuleV2 m = true)
    (hF : m.functions[fi]? = some f)
    (hB : f.blocks[bi]? = some b)
    (hTerm : b.term = .brIf cond tt ta et ea) :
    tt < f.blocks.length ∧ et < f.blocks.length := by
  have hFunc : validateFunctionV2 m f = true := by
    unfold validateModuleV2 at hVal
    simp only [Bool.and_eq_true] at hVal
    exact List.all_eq_true.mp hVal.2 f (List.mem_of_getElem? hF)
  unfold validateFunctionV2 at hFunc
  split at hFunc
  · cases hFunc
  · cases hb0 : f.blocks[0]? with
    | none => rw [hb0] at hFunc; cases hFunc
    | some b0 =>
        rw [hb0] at hFunc; dsimp only at hFunc
        split at hFunc
        · cases hFunc
        · have hGo : ∀ (bs : List BlockV2) (dg : List Bool),
              validateFunctionV2.go m f bs dg = true →
              ∀ blk ∈ bs, ∃ dg' dg'', validateSingleBlockV2 m f blk dg' = some dg'' := by
            intro bs; induction bs with
            | nil => intro _ _ blk hmem; cases hmem
            | cons x xs ih =>
                intro dg hg blk hmem
                simp only [validateFunctionV2.go] at hg
                cases hs : validateSingleBlockV2 m f x dg with
                | none => rw [hs] at hg; cases hg
                | some dg1 =>
                    rw [hs] at hg
                    rcases List.mem_cons.mp hmem with rfl | hrest
                    · exact ⟨dg, dg1, hs⟩
                    · exact ih dg1 hg blk hrest
          rcases hGo f.blocks _ hFunc b (List.mem_of_getElem? hB) with ⟨dg', dg'', hsb⟩
          unfold validateSingleBlockV2 at hsb; dsimp only at hsb
          cases hvp : validateBlockParams f.valueTypes.length b.params dg' (List.replicate f.valueTypes.length false) with
          | none => rw [hvp] at hsb; cases hsb
          | some p1 =>
              rw [hvp] at hsb; dsimp only at hsb
              cases hvi : validateBlockInstrs m f b.instrs p1.1 p1.2 with
              | none => rw [hvi] at hsb; cases hsb
              | some p2 =>
                  rw [hvi] at hsb; dsimp only at hsb
                  rw [hTerm] at hsb; dsimp only at hsb
                  split at hsb
                  · rename_i hct
                    simp only [Bool.and_eq_true] at hct
                    rcases hct with ⟨⟨_, hT⟩, hE⟩
                    unfold checkEdgeArgs at hT hE
                    have hTt : tt < f.blocks.length := by
                      cases hgt : f.blocks[tt]? with
                      | none => rw [hgt] at hT; cases hT
                      | some _ => exact (List.getElem?_eq_some_iff.mp hgt).1
                    have hEt : et < f.blocks.length := by
                      cases hge : f.blocks[et]? with
                      | none => rw [hge] at hE; cases hE
                      | some _ => exact (List.getElem?_eq_some_iff.mp hge).1
                    exact ⟨hTt, hEt⟩
                  · cases hsb

private theorem validateSingleRv32iBlock_brIf_details
    {opt : ModuleV2} {plan : Rv32iPlan} {codeBytes : List UInt8} {prog : List Instr}
    {fi bi cond tt et : Nat} {ta ea : List Nat}
    {optF : FunctionV2} {optB : BlockV2} {fplan : Rv32iFuncPlan} {bplan : Rv32iBlockPlan}
    (hVal : validateRv32iV2 opt plan codeBytes = true)
    (hDec : decodeProgram codeBytes = some prog)
    (hF : opt.functions[fi]? = some optF)
    (hFP : plan.funcs[fi]? = some fplan)
    (hB : optF.blocks[bi]? = some optB)
    (hBP : fplan.blocks[bi]? = some bplan)
    (hTerm : optB.term = .brIf cond tt ta et ea) :
    bplan.startIdx ≤ bplan.brIdx ∧
    bplan.brIdx + 1 ≤ bplan.elseStubIdx ∧
    bplan.elseStubIdx ≤ bplan.endIdx ∧
    bplan.endIdx ≤ prog.length ∧
    ∃ (brIns : Instr) (isBne : Bool) (condReg : Reg) (imm13 : UInt32),
      prog[bplan.brIdx]? = some brIns ∧
      asBranchZero brIns = some (isBne, condReg, imm13) ∧
      UInt32.ofNat bplan.brIdx * 4 + sext13 imm13 = UInt32.ofNat bplan.elseStubIdx * 4 := by
  have hBiLt : bi < optF.blocks.length := (List.getElem?_eq_some_iff.mp hB).1
  have hSB := validateSingleRv32iBlock_of_validateRv32iV2 hVal hDec hF hFP hBiLt
  unfold validateSingleRv32iBlock at hSB
  rw [hB, hBP] at hSB; dsimp only at hSB
  split at hSB
  · cases hSB
  · rename_i hNotBad1
    have hEndLe : bplan.endIdx ≤ prog.length := by
      have : ¬(bplan.endIdx > prog.length) := fun hgt => hNotBad1 (by simp [hgt])
      omega
    cases hlow : lowerIrBlockSym [] opt optF optB with
    | none => rw [hlow] at hSB; cases hSB
    | some p1 =>
        rw [hlow] at hSB; dsimp only at hSB
        cases hinit : initParamLocs optF fplan (decide (opt.memSize > 0))
            (arenaIntern32 p1.1 .memBase).1 optB.params bplan.paramLocs 0
            { regs := (List.replicate 32 none).set regS11 (if opt.memSize > 0 then some (arenaIntern32 p1.1 .memBase).2 else none),
              spills := List.replicate fplan.spillSlots none, effects := [] } with
        | none => rw [hinit] at hSB; cases hSB
        | some p3 =>
            rw [hinit] at hSB; dsimp only at hSB
            rw [hTerm] at hSB; dsimp only at hSB
            split at hSB
            · cases hSB
            · rename_i hNotBad2
              have hBr1 : bplan.startIdx ≤ bplan.brIdx := by
                have : ¬(bplan.brIdx < bplan.startIdx) := fun h => hNotBad2 (by simp [h])
                omega
              have hBr2 : bplan.brIdx + 1 ≤ bplan.elseStubIdx := by
                have : ¬(bplan.brIdx + 1 > bplan.elseStubIdx) := fun h => hNotBad2 (by simp [h])
                omega
              have hBr3 : bplan.elseStubIdx ≤ bplan.endIdx := by
                have : ¬(bplan.elseStubIdx > bplan.endIdx) := fun h => hNotBad2 (by simp [h])
                omega
              cases hsym : symExecRange p3.1 opt plan fplan prog bplan.startIdx bplan.brIdx true false p3.2 with
              | none => rw [hsym] at hSB; cases hSB
              | some p4 =>
                  rw [hsym] at hSB; dsimp only at hSB
                  split at hSB
                  · cases hSB
                  · cases hpi : prog[bplan.brIdx]? with
                    | none => rw [hpi] at hSB; cases hSB
                    | some brIns =>
                        rw [hpi] at hSB; dsimp only at hSB
                        cases hbz : asBranchZero brIns with
                        | none => rw [hbz] at hSB; cases hSB
                        | some info =>
                            rcases info with ⟨isBne, condReg, imm13⟩
                            rw [hbz] at hSB; dsimp only at hSB
                            cases hrc : readSymReg p4.1 p4.2 condReg with
                            | none => rw [hrc] at hSB; cases hSB
                            | some p5 =>
                                rw [hrc] at hSB; dsimp only at hSB
                                split at hSB
                                · cases hSB
                                · rename_i hCondPc
                                  have hPcEq : UInt32.ofNat bplan.brIdx * 4 + sext13 imm13 =
                                      UInt32.ofNat bplan.elseStubIdx * 4 := by
                                    have hF : (UInt32.ofNat bplan.brIdx * 4 + sext13 imm13 != UInt32.ofNat bplan.elseStubIdx * 4) = false := by
                                      cases h : (UInt32.ofNat bplan.brIdx * 4 + sext13 imm13 != UInt32.ofNat bplan.elseStubIdx * 4) with
                                      | false => rfl
                                      | true => exact absurd (by simp [h]) hCondPc
                                    simpa [bne] using hF
                                  exact ⟨hBr1, hBr2, hBr3, hEndLe, brIns, isBne, condReg, imm13, rfl, hbz, hPcEq⟩

private theorem asBranchZero_decodeBranchZeroInfo {ins : Instr}
    {isBne isBne' : Bool} {condReg condReg' : Reg} {imm13 : UInt32}
    (h : asBranchZero ins = some (isBne', condReg', imm13))
    (hd : decodeBranchZeroInfo ins = some (isBne, condReg)) :
    isBne' = isBne ∧ condReg' = condReg ∧
    ins = (if isBne then Instr.bne condReg Rv32i.regZero imm13 else Instr.beq condReg Rv32i.regZero imm13) := by
  cases ins with
  | beq rs1 rs2 imm =>
      simp only [decodeBranchZeroInfo] at hd
      split at hd
      · rename_i hrs2
        have hEq : rs2 = Rv32i.regZero := beq_iff_eq.mp hrs2
        subst hEq
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        rcases hd with ⟨rfl, rfl⟩
        simp only [asBranchZero] at h
        cases h
        exact ⟨rfl, rfl, rfl⟩
      · cases hd
  | bne rs1 rs2 imm =>
      simp only [decodeBranchZeroInfo] at hd
      split at hd
      · rename_i hrs2
        have hEq : rs2 = Rv32i.regZero := beq_iff_eq.mp hrs2
        subst hEq
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        rcases hd with ⟨rfl, rfl⟩
        simp only [asBranchZero] at h
        cases h
        exact ⟨rfl, rfl, rfl⟩
      · cases hd
  | _ => cases hd

private theorem u32_ofNat_mul4_eq (n : Nat) :
    UInt32.ofNat (n * 4) = UInt32.ofNat n * 4 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mul_mod]

/-! ## 2. Standalone `.text` Branch Trace Soundness & Completeness -/

/-- Direct-binary and semantic soundness of a single `.text` branch-trace entry. -/
def Rv32iBranchTraceEntrySound (orig opt : ModuleV2) (cert : OptCert) (plan : Rv32iPlan)
    (codeBytes : List UInt8) (entry : Rv32iBranchTraceEntry) : Prop :=
  match entry.kind with
  | .emitted optBlock branchPcOffset isBne condReg thenEdgePcOffset elseEdgePcOffset
      thenBlockPcOffset elseBlockPcOffset =>
      IrBranchOutcomeSound orig opt cert entry.funcIdx entry.origBlock (.surviving optBlock) ∧
      ∃ (optF : FunctionV2) (optB : BlockV2) (fplan : Rv32iFuncPlan)
        (bplan thenBp elseBp : Rv32iBlockPlan)
        (cond thenTarget elseTarget : Nat) (thenArgs elseArgs : List Nat) (imm13 : UInt32),
        opt.functions[entry.funcIdx]? = some optF ∧
        plan.funcs[entry.funcIdx]? = some fplan ∧
        optF.blocks[optBlock]? = some optB ∧
        fplan.blocks[optBlock]? = some bplan ∧
        optB.term = .brIf cond thenTarget thenArgs elseTarget elseArgs ∧
        fplan.blocks[thenTarget]? = some thenBp ∧
        fplan.blocks[elseTarget]? = some elseBp ∧
        branchPcOffset = bplan.brIdx * 4 ∧
        branchPcOffset % 4 = 0 ∧
        branchPcOffset + 3 < codeBytes.length ∧
        thenBlockPcOffset = thenBp.startIdx * 4 ∧
        elseBlockPcOffset = elseBp.startIdx * 4 ∧
        thenBlockPcOffset ≤ codeBytes.length ∧
        elseBlockPcOffset ≤ codeBytes.length ∧
        thenEdgePcOffset ≤ codeBytes.length ∧
        elseEdgePcOffset ≤ codeBytes.length ∧
        (if isBne then elseEdgePcOffset else thenEdgePcOffset) = branchPcOffset + 4 ∧
        (if isBne then thenEdgePcOffset else elseEdgePcOffset) = bplan.elseStubIdx * 4 ∧
        UInt32.ofNat branchPcOffset + sext13 imm13 =
          UInt32.ofNat (if isBne then thenEdgePcOffset else elseEdgePcOffset) ∧
        ∀ (h0 : branchPcOffset < codeBytes.length)
          (h1 : branchPcOffset + 1 < codeBytes.length)
          (h2 : branchPcOffset + 2 < codeBytes.length)
          (h3 : branchPcOffset + 3 < codeBytes.length),
          decodeInstr (bytes4ToWordLE codeBytes[branchPcOffset] codeBytes[branchPcOffset + 1]
            codeBytes[branchPcOffset + 2] codeBytes[branchPcOffset + 3]) =
            some (if isBne then Instr.bne condReg Rv32i.regZero imm13 else Instr.beq condReg Rv32i.regZero imm13)
  | .constantFolded taken =>
      IrBranchOutcomeSound orig opt cert entry.funcIdx entry.origBlock (.constantFolded taken)
  | .sameTargetFolded =>
      IrBranchOutcomeSound orig opt cert entry.funcIdx entry.origBlock .sameTargetFolded
  | .jumpThreaded =>
      IrBranchOutcomeSound orig opt cert entry.funcIdx entry.origBlock .jumpThreaded
  | .deadBlock =>
      IrBranchOutcomeSound orig opt cert entry.funcIdx entry.origBlock .deadBlock

private theorem buildRv32iTraceEntry_preserves_ids {opt : ModuleV2} {plan : Rv32iPlan}
    {prog : List Instr} {p : IrBranchProvenance} {e : Rv32iBranchTraceEntry}
    (h : buildRv32iTraceEntry opt plan prog p = some e) :
    e.funcIdx = p.funcIdx ∧ e.origBlock = p.origBlock := by
  unfold buildRv32iTraceEntry at h
  cases hOut : p.outcome with
  | constantFolded _ => rw [hOut] at h; cases h; exact ⟨rfl, rfl⟩
  | sameTargetFolded => rw [hOut] at h; cases h; exact ⟨rfl, rfl⟩
  | jumpThreaded => rw [hOut] at h; cases h; exact ⟨rfl, rfl⟩
  | deadBlock => rw [hOut] at h; cases h; exact ⟨rfl, rfl⟩
  | surviving ob =>
      rw [hOut] at h; dsimp only at h
      cases h1 : opt.functions[p.funcIdx]? with
      | none => rw [h1] at h; cases h
      | some optF =>
          rw [h1] at h
          cases h2 : plan.funcs[p.funcIdx]? with
          | none => rw [h2] at h; cases h
          | some fplan =>
              rw [h2] at h; dsimp only at h
              cases h3 : optF.blocks[ob]? with
              | none => rw [h3] at h; cases h
              | some optB =>
                  rw [h3] at h
                  cases h4 : fplan.blocks[ob]? with
                  | none => rw [h4] at h; cases h
                  | some bplan =>
                      rw [h4] at h; dsimp only at h
                      cases h5 : optB.term with
                      | trap => rw [h5] at h; cases h
                      | jump _ _ => rw [h5] at h; cases h
                      | ret _ => rw [h5] at h; cases h
                      | brIf _ tt _ et _ =>
                          rw [h5] at h; dsimp only at h
                          cases h6 : fplan.blocks[tt]? with
                          | none => rw [h6] at h; cases h
                          | some _ =>
                              rw [h6] at h
                              cases h7 : fplan.blocks[et]? with
                              | none => rw [h7] at h; cases h
                              | some _ =>
                                  rw [h7] at h; dsimp only at h
                                  split at h
                                  · cases h8 : prog[bplan.brIdx]? with
                                    | none => rw [h8] at h; cases h
                                    | some ins =>
                                        rw [h8] at h; dsimp only at h
                                        cases h9 : decodeBranchZeroInfo ins with
                                        | none => rw [h9] at h; cases h
                                        | some _ => rw [h9] at h; cases h; exact ⟨rfl, rfl⟩
                                  · cases h

private theorem buildRv32iTraceEntry_sound {orig opt : ModuleV2} {cert : OptCert}
    {plan : Rv32iPlan} {codeBytes : List UInt8} {prog : List Instr}
    {p : IrBranchProvenance} {e : Rv32iBranchTraceEntry}
    (hVal2 : validateRv32iV2 opt plan codeBytes = true)
    (hDec : decodeProgram codeBytes = some prog)
    (hIrSnd : IrBranchOutcomeSound orig opt cert p.funcIdx p.origBlock p.outcome)
    (hBuild : buildRv32iTraceEntry opt plan prog p = some e) :
    Rv32iBranchTraceEntrySound orig opt cert plan codeBytes e := by
  have hModOpt : validateModuleV2 opt = true := by
    unfold validateRv32iV2 at hVal2
    split at hVal2
    · cases hVal2
    · rename_i h; simpa using h
  rcases decodeProgram_spec codeBytes prog hDec with ⟨hCodeLen, hDecAt⟩
  unfold buildRv32iTraceEntry at hBuild
  cases hOut : p.outcome with
  | constantFolded taken =>
      rw [hOut] at hBuild hIrSnd; cases hBuild; exact hIrSnd
  | sameTargetFolded =>
      rw [hOut] at hBuild hIrSnd; cases hBuild; exact hIrSnd
  | jumpThreaded =>
      rw [hOut] at hBuild hIrSnd; cases hBuild; exact hIrSnd
  | deadBlock =>
      rw [hOut] at hBuild hIrSnd; cases hBuild; exact hIrSnd
  | surviving optBlock =>
      rw [hOut] at hBuild hIrSnd; dsimp only at hBuild
      cases hF : opt.functions[p.funcIdx]? with
      | none => rw [hF] at hBuild; cases hBuild
      | some optF =>
          rw [hF] at hBuild
          cases hFP : plan.funcs[p.funcIdx]? with
          | none => rw [hFP] at hBuild; cases hBuild
          | some fplan =>
              rw [hFP] at hBuild; dsimp only at hBuild
              cases hB : optF.blocks[optBlock]? with
              | none => rw [hB] at hBuild; cases hBuild
              | some optB =>
                  rw [hB] at hBuild
                  cases hBP : fplan.blocks[optBlock]? with
                  | none => rw [hBP] at hBuild; cases hBuild
                  | some bplan =>
                      rw [hBP] at hBuild; dsimp only at hBuild
                      cases hTm : optB.term with
                      | trap => rw [hTm] at hBuild; cases hBuild
                      | jump _ _ => rw [hTm] at hBuild; cases hBuild
                      | ret _ => rw [hTm] at hBuild; cases hBuild
                      | brIf cond thenTarget thenArgs elseTarget elseArgs =>
                          rw [hTm] at hBuild; dsimp only at hBuild
                          cases hTB : fplan.blocks[thenTarget]? with
                          | none => rw [hTB] at hBuild; cases hBuild
                          | some thenBp =>
                              rw [hTB] at hBuild
                              cases hEB : fplan.blocks[elseTarget]? with
                              | none => rw [hEB] at hBuild; cases hBuild
                              | some elseBp =>
                                  rw [hEB] at hBuild; dsimp only at hBuild
                                  split at hBuild
                                  · cases hpi : prog[bplan.brIdx]? with
                                    | none => rw [hpi] at hBuild; cases hBuild
                                    | some ins =>
                                        rw [hpi] at hBuild; dsimp only at hBuild
                                        cases hdb : decodeBranchZeroInfo ins with
                                        | none => rw [hdb] at hBuild; cases hBuild
                                        | some info =>
                                            rcases info with ⟨isBne, condReg⟩
                                            rw [hdb] at hBuild; dsimp only at hBuild
                                            cases hBuild
                                            rcases validateModuleV2_brIf_targets_lt hModOpt hF hB hTm with ⟨hTtLt, hEtLt⟩
                                            rcases validateRv32iV2_block_bounds hVal2 hDec hF hFP hTtLt hTB with ⟨hTsLe, hTeLe⟩
                                            rcases validateRv32iV2_block_bounds hVal2 hDec hF hFP hEtLt hEB with ⟨hEsLe, hEeLe⟩
                                            rcases validateSingleRv32iBlock_brIf_details hVal2 hDec hF hFP hB hBP hTm with
                                              ⟨_, hBrSuccLe, hStubLe, hEndLe, brIns, isBne', condReg', imm13, hpi', hbz, hPcEq⟩
                                            rw [hpi] at hpi'; cases hpi'
                                            rcases asBranchZero_decodeBranchZeroInfo hbz hdb with ⟨rfl, rfl, hInsEq⟩
                                            rcases hDecAt bplan.brIdx ins hpi with ⟨_, h4Lt, hDec4⟩
                                            have hMulComm : bplan.brIdx * 4 = 4 * bplan.brIdx := Nat.mul_comm _ _
                                            refine ⟨hIrSnd, optF, optB, fplan, bplan, thenBp, elseBp,
                                              cond, thenTarget, elseTarget, thenArgs, elseArgs, imm13,
                                              hF, hFP, hB, hBP, hTm, hTB, hEB,
                                              rfl, by omega, by omega, rfl, rfl,
                                              by omega, by omega,
                                              by cases isBne' with | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega | true => simp only [↓reduceIte]; omega,
                                              by cases isBne' with | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega | true => simp only [↓reduceIte]; omega,
                                              by cases isBne' with | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega | true => simp only [↓reduceIte]; omega,
                                              by cases isBne' <;> rfl,
                                              ?_, ?_⟩
                                            · cases isBne' with
                                              | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [u32_ofNat_mul4_eq, u32_ofNat_mul4_eq]; exact hPcEq
                                              | true => simp only [↓reduceIte]; rw [u32_ofNat_mul4_eq, u32_ofNat_mul4_eq]; exact hPcEq
                                            · intro h0 h1 h2 h3
                                              have hDec' := hDec4 (by omega) (by omega) (by omega) (by omega)
                                              rw [← hInsEq]
                                              simpa [hMulComm] using hDec'
                                  · cases hBuild

private theorem buildRv32iTraceList_spec {opt : ModuleV2} {plan : Rv32iPlan} {prog : List Instr} :
    ∀ (provs : List IrBranchProvenance) (entries : List Rv32iBranchTraceEntry),
      buildRv32iTraceList opt plan prog provs = some entries →
      entries.length = provs.length ∧
      ∀ (i : Nat) (p : IrBranchProvenance) (e : Rv32iBranchTraceEntry),
        provs[i]? = some p → entries[i]? = some e →
        buildRv32iTraceEntry opt plan prog p = some e
  | [], entries, h => by
      simp only [buildRv32iTraceList, Option.some.injEq] at h; subst h
      exact ⟨rfl, fun _ _ _ hp _ => by cases hp⟩
  | p :: rest, entries, h => by
      simp only [buildRv32iTraceList] at h
      cases he : buildRv32iTraceEntry opt plan prog p with
      | none => rw [he] at h; cases h
      | some e0 =>
          rw [he] at h
          cases hrest : buildRv32iTraceList opt plan prog rest with
          | none => rw [hrest] at h; cases h
          | some es =>
              rw [hrest, Option.some.injEq] at h; subst h
              rcases buildRv32iTraceList_spec rest es hrest with ⟨hLen, hAt⟩
              refine ⟨by simp [hLen], fun i p' e' hp' he' => ?_⟩
              cases i with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hp' he'
                  subst hp'; subst he'; exact he
              | succ i' =>
                  simp only [List.getElem?_cons_succ] at hp' he'
                  exact hAt i' p' e' hp' he'

/--
  **Standalone `.text` Branch Traceability Soundness & Completeness Theorem.**

  Whenever `extractRv32iV2BranchTrace orig opt cert plan codeBytes = some entries`:
  1. Both Gate 1 (`validateIrOpt`) and Gate 2 (`validateRv32iV2`) succeeded;
  2. Every entry in `entries` is sound: surviving branches decode directly from `codeBytes`
     at the exact reported PC offset with proved taken/fallthrough and target-block offsets,
     while eliminated branches carry proved Gate 1 elimination soundness;
  3. Every `TermV2.brIf` in `orig` has a corresponding entry in `entries` (totality);
  4. Entries are strictly ordered and unique by `(funcIdx, origBlock)`.
-/
theorem extractRv32iV2BranchTrace_sound_and_complete
    {orig opt : ModuleV2} {cert : OptCert} {plan : Rv32iPlan}
    {codeBytes : List UInt8} {entries : List Rv32iBranchTraceEntry}
    (hExt : extractRv32iV2BranchTrace orig opt cert plan codeBytes = some entries) :
    validateIrOpt orig opt cert = true ∧
    validateRv32iV2 opt plan codeBytes = true ∧
    (∀ e ∈ entries, Rv32iBranchTraceEntrySound orig opt cert plan codeBytes e) ∧
    (∀ fi bi origF origB c tt ta et ea,
      orig.functions[fi]? = some origF →
      origF.blocks[bi]? = some origB →
      origB.term = .brIf c tt ta et ea →
      ∃ e ∈ entries, e.funcIdx = fi ∧ e.origBlock = bi) ∧
    (∀ (i j : Nat) (e1 e2 : Rv32iBranchTraceEntry), i < j → entries[i]? = some e1 → entries[j]? = some e2 →
      e1.funcIdx < e2.funcIdx ∨ (e1.funcIdx = e2.funcIdx ∧ e1.origBlock < e2.origBlock)) := by
  unfold extractRv32iV2BranchTrace at hExt
  cases hV : (validateIrOpt orig opt cert && validateRv32iV2 opt plan codeBytes) with
  | false => rw [hV] at hExt; simp at hExt
  | true =>
      rw [hV] at hExt; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hExt
      rcases Bool.and_eq_true_iff.mp hV with ⟨hVal1, hVal2⟩
      cases hDec : decodeProgram codeBytes with
      | none => rw [hDec] at hExt; cases hExt
      | some prog =>
          rw [hDec] at hExt
          cases hProv : extractIrBranchProvenance orig opt cert with
          | none => rw [hProv] at hExt; cases hExt
          | some provs =>
              rw [hProv] at hExt; dsimp only at hExt
              rcases extractIrBranchProvenance_sound_and_complete orig opt cert hProv with
                ⟨_, hIrSndAll, hIrComp, hIrOrd⟩
              rcases buildRv32iTraceList_spec provs entries hExt with ⟨hLen, hAt⟩
              refine ⟨hVal1, hVal2, ?_, ?_, ?_⟩
              · intro e heMem
                rcases List.getElem_of_mem heMem with ⟨i, hiLt, rfl⟩
                have heAt : entries[i]? = some entries[i] := List.getElem?_eq_getElem hiLt
                have hiLtP : i < provs.length := by omega
                have hpAt : provs[i]? = some provs[i] := List.getElem?_eq_getElem hiLtP
                have hBuild := hAt i provs[i] entries[i] hpAt heAt
                have hIrSnd := hIrSndAll provs[i] (List.mem_of_getElem? hpAt)
                exact buildRv32iTraceEntry_sound hVal2 hDec hIrSnd hBuild
              · intro fi bi origF origB c tt ta et ea hF hB hTerm
                rcases hIrComp fi origF bi origB hF hB (by simp [hTerm, isBrIfTerm]) with ⟨outcome, hpMem⟩
                rcases List.getElem_of_mem hpMem with ⟨i, hiLtP, hiEq⟩
                have hiLtE : i < entries.length := by omega
                have hpAt : provs[i]? = some provs[i] := List.getElem?_eq_getElem hiLtP
                have heAt : entries[i]? = some entries[i] := List.getElem?_eq_getElem hiLtE
                have hBuild := hAt i provs[i] entries[i] hpAt heAt
                rcases buildRv32iTraceEntry_preserves_ids hBuild with ⟨heFi, heBi⟩
                have hpFi : provs[i].funcIdx = fi := by rw [hiEq]
                have hpBi : provs[i].origBlock = bi := by rw [hiEq]
                exact ⟨entries[i], List.mem_of_getElem? heAt, heFi.trans hpFi, heBi.trans hpBi⟩
              · intro i j e1 e2 hij he1 he2
                have hiLt : i < provs.length := by have := (List.getElem?_eq_some_iff.mp he1).1; omega
                have hjLt : j < provs.length := by have := (List.getElem?_eq_some_iff.mp he2).1; omega
                have hp1 : provs[i]? = some provs[i] := List.getElem?_eq_getElem hiLt
                have hp2 : provs[j]? = some provs[j] := List.getElem?_eq_getElem hjLt
                rcases buildRv32iTraceEntry_preserves_ids (hAt i provs[i] e1 hp1 he1) with ⟨h1f, h1b⟩
                rcases buildRv32iTraceEntry_preserves_ids (hAt j provs[j] e2 hp2 he2) with ⟨h2f, h2b⟩
                rw [h1f, h1b, h2f, h2b]
                exact hIrOrd i j provs[i] provs[j] hij hp1 hp2

/-! ## 3. Bootable Flat-Image Branch Trace Soundness & Completeness -/

/-- Direct-binary and semantic soundness of a single boot-image branch-trace entry. -/
def Rv32iBootBranchTraceEntrySound (orig opt : ModuleV2) (cert : OptCert) (plan : Rv32iPlan)
    (_codeBytes : List UInt8) (cfg : BootImageConfig) (bootImg : BootImage)
    (entry : Rv32iBootBranchTraceEntry) : Prop :=
  match entry.kind with
  | .emitted optBlock branchPcOffset branchPc isBne condReg
      thenEdgePc elseEdgePc thenBlockPc elseBlockPc =>
      IrBranchOutcomeSound orig opt cert entry.funcIdx entry.origBlock (.surviving optBlock) ∧
      ∃ (optF : FunctionV2) (optB : BlockV2) (fplan : Rv32iFuncPlan)
        (bplan thenBp elseBp : Rv32iBlockPlan)
        (cond thenTarget elseTarget : Nat) (thenArgs elseArgs : List Nat) (imm13 : UInt32),
        opt.functions[entry.funcIdx]? = some optF ∧
        plan.funcs[entry.funcIdx]? = some fplan ∧
        optF.blocks[optBlock]? = some optB ∧
        fplan.blocks[optBlock]? = some bplan ∧
        optB.term = .brIf cond thenTarget thenArgs elseTarget elseArgs ∧
        fplan.blocks[thenTarget]? = some thenBp ∧
        fplan.blocks[elseTarget]? = some elseBp ∧
        branchPcOffset = bplan.brIdx * 4 ∧
        branchPcOffset % 4 = 0 ∧
        cfg.imageBase.toNat + bootImg.stubBytesLen + branchPcOffset + 4 ≤ 4294967296 ∧
        bootImg.stubBytesLen + branchPcOffset + 3 < bootImg.imageBytes.length ∧
        branchPc = cfg.imageBase + UInt32.ofNat (bootImg.stubBytesLen + branchPcOffset) ∧
        branchPc.toNat = cfg.imageBase.toNat + bootImg.stubBytesLen + branchPcOffset ∧
        thenBlockPc = cfg.imageBase + UInt32.ofNat (bootImg.stubBytesLen + thenBp.startIdx * 4) ∧
        elseBlockPc = cfg.imageBase + UInt32.ofNat (bootImg.stubBytesLen + elseBp.startIdx * 4) ∧
        (if isBne then elseEdgePc else thenEdgePc) = branchPc + 4 ∧
        (if isBne then thenEdgePc else elseEdgePc) = branchPc + sext13 imm13 ∧
        ∀ (h0 : bootImg.stubBytesLen + branchPcOffset < bootImg.imageBytes.length)
          (h1 : bootImg.stubBytesLen + branchPcOffset + 1 < bootImg.imageBytes.length)
          (h2 : bootImg.stubBytesLen + branchPcOffset + 2 < bootImg.imageBytes.length)
          (h3 : bootImg.stubBytesLen + branchPcOffset + 3 < bootImg.imageBytes.length),
          decodeInstr (bytes4ToWordLE
            bootImg.imageBytes[bootImg.stubBytesLen + branchPcOffset]
            bootImg.imageBytes[bootImg.stubBytesLen + branchPcOffset + 1]
            bootImg.imageBytes[bootImg.stubBytesLen + branchPcOffset + 2]
            bootImg.imageBytes[bootImg.stubBytesLen + branchPcOffset + 3]) =
            some (if isBne then Instr.bne condReg Rv32i.regZero imm13 else Instr.beq condReg Rv32i.regZero imm13)
  | .constantFolded taken =>
      IrBranchOutcomeSound orig opt cert entry.funcIdx entry.origBlock (.constantFolded taken)
  | .sameTargetFolded =>
      IrBranchOutcomeSound orig opt cert entry.funcIdx entry.origBlock .sameTargetFolded
  | .jumpThreaded =>
      IrBranchOutcomeSound orig opt cert entry.funcIdx entry.origBlock .jumpThreaded
  | .deadBlock =>
      IrBranchOutcomeSound orig opt cert entry.funcIdx entry.origBlock .deadBlock

private theorem buildRv32iV2BootImage_layout_facts
    {orig opt : ModuleV2} {cert : OptCert} {plan : Rv32iPlan}
    {codeBytes : List UInt8} {cfg : BootImageConfig} {bootImg : BootImage}
    (hBoot : buildRv32iV2BootImage orig opt cert plan codeBytes cfg = some bootImg) :
    ∃ stubBytes,
      bootImg.imageBytes = stubBytes ++ codeBytes ∧
      stubBytes.length = bootImg.stubBytesLen ∧
      cfg.imageBase.toNat + bootImg.stubBytesLen + codeBytes.length ≤ 4294967296 := by
  unfold buildRv32iV2BootImage at hBoot
  by_cases hVal : (validateIrOpt orig opt cert && validateRv32iV2 opt plan codeBytes) = true
  · simp only [hVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBoot
    cases hF : orig.functions[orig.entryFunc]? with
    | none => simp [hF] at hBoot
    | some _ =>
        cases hFP : plan.funcs[orig.entryFunc]? with
        | none => simp [hF, hFP] at hBoot
        | some fplan =>
            simp only [hF, hFP] at hBoot
            by_cases hEntOob : fplan.entryIdx * 4 ≥ codeBytes.length
            · simp [hEntOob] at hBoot
            · simp only [hEntOob, ↓reduceIte] at hBoot
              cases hAW : funcEntryArgWords orig orig.entryFunc with
              | none => simp [hAW] at hBoot
              | some argWords =>
                  simp only [hAW] at hBoot
                  by_cases hArgGt : argWords > (if orig.memSize > 0 then 7 else 8)
                  · simp [hArgGt] at hBoot
                  · simp only [hArgGt, ↓reduceIte] at hBoot
                    cases hSP : staticPeakStack (bootPlanFrameWeight plan) orig orig.entryFunc with
                    | none => simp [hSP] at hBoot
                    | some staticPeak =>
                        simp only [hSP] at hBoot
                        by_cases hPkGt : staticPeak > cfg.stackBudget.toNat
                        · simp [hPkGt] at hBoot
                        · simp only [hPkGt, ↓reduceIte] at hBoot
                          by_cases hAl : (cfg.imageBase.toNat % 4 != 0
                              || cfg.stackTop.toNat % 16 != 0
                              || cfg.memBase.toNat % 4 != 0
                              || cfg.argsBase.toNat % 4 != 0) = true
                          · simp [hAl] at hBoot
                          · simp only [hAl, Bool.false_eq_true, ↓reduceIte] at hBoot
                            by_cases hStkGt : cfg.stackBudget.toNat > cfg.stackTop.toNat
                            · simp [hStkGt] at hBoot
                            · simp only [hStkGt, ↓reduceIte] at hBoot
                              set hasMem : Bool := decide (orig.memSize > 0)
                              set setupInstrs := bootSetupInstrCount hasMem argWords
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
                              · simp [hBnd] at hBoot
                              · simp only [hBnd, Bool.false_eq_true, ↓reduceIte] at hBoot
                                by_cases hDisj : (!regionsDisjoint imgLo imgHi stkLo stkHi
                                    || !regionsDisjoint imgLo imgHi memLo memHi
                                    || !regionsDisjoint memLo memHi stkLo stkHi
                                    || !regionsDisjoint argLo argHi imgLo imgHi
                                    || !regionsDisjoint argLo argHi stkLo stkHi
                                    || !regionsDisjoint argLo argHi memLo memHi) = true
                                · simp [hDisj] at hBoot
                                · simp only [hDisj, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hBoot
                                  subst hBoot
                                  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBnd
                                  have hImgLe : cfg.imageBase.toNat + stubBytesLen + codeBytes.length ≤ 4294967296 :=
                                    Nat.le_of_not_gt hBnd.1.1
                                  exact ⟨emitBootStubBytes cfg fplan.entryIdx hasMem argWords,
                                    rfl, emitBootStubBytes_length cfg fplan.entryIdx hasMem argWords,
                                    hImgLe⟩
  · simp [hVal] at hBoot

private theorem u32_add_ofNat_assoc (base : UInt32) (a b : Nat) :
    (base + UInt32.ofNat a) + UInt32.ofNat b = base + UInt32.ofNat (a + b) := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp
  omega

private theorem u32_ofNat_add (a b : Nat) :
    UInt32.ofNat (a + b) = UInt32.ofNat a + UInt32.ofNat b := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp

private theorem u32_add_assoc_3 (a b c : UInt32) : (a + b) + c = a + (b + c) := by
  apply UInt32.eq_of_toBitVec_eq
  exact BitVec.add_assoc a.toBitVec b.toBitVec c.toBitVec

private theorem u32_add_ofNat_toNat_exact (base : UInt32) (n : Nat)
    (h : base.toNat + n < 4294967296) :
    (base + UInt32.ofNat n).toNat = base.toNat + n := by
  have h1 : (UInt32.ofNat n).toNat = n := by
    change n % 4294967296 = n
    exact Nat.mod_eq_of_lt (by omega)
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  rw [UInt32.toNat_add, h1, h232]
  exact Nat.mod_eq_of_lt h

/--
  **Bootable Flat-Image Branch Traceability Soundness & Completeness Theorem.**

  Whenever `extractRv32iV2BootBranchTrace orig opt cert plan codeBytes cfg = some entries`:
  1. `buildRv32iV2BootImage orig opt cert plan codeBytes cfg = some bootImg`;
  2. Every entry in `entries` is sound: surviving branches decode directly from
     `bootImg.imageBytes` at `bootImg.stubBytesLen + branchPcOffset` with exact non-wrapping
     absolute boot PCs `branchPc`, `thenEdgePc`, `elseEdgePc`, `thenBlockPc`, and `elseBlockPc`,
     while eliminated branches carry proved Gate 1 elimination soundness;
  3. Every `TermV2.brIf` in `orig` has a corresponding entry in `entries` (totality);
  4. Entries are strictly ordered and unique by `(funcIdx, origBlock)`.
-/
theorem extractRv32iV2BootBranchTrace_sound_and_complete
    {orig opt : ModuleV2} {cert : OptCert} {plan : Rv32iPlan}
    {codeBytes : List UInt8} {cfg : BootImageConfig} {entries : List Rv32iBootBranchTraceEntry}
    (hExt : extractRv32iV2BootBranchTrace orig opt cert plan codeBytes cfg = some entries) :
    ∃ bootImg,
      buildRv32iV2BootImage orig opt cert plan codeBytes cfg = some bootImg ∧
      (∀ e ∈ entries, Rv32iBootBranchTraceEntrySound orig opt cert plan codeBytes cfg bootImg e) ∧
      (∀ fi bi origF origB c tt ta et ea,
        orig.functions[fi]? = some origF →
        origF.blocks[bi]? = some origB →
        origB.term = .brIf c tt ta et ea →
        ∃ e ∈ entries, e.funcIdx = fi ∧ e.origBlock = bi) ∧
      (∀ (i j : Nat) (e1 e2 : Rv32iBootBranchTraceEntry), i < j → entries[i]? = some e1 → entries[j]? = some e2 →
        e1.funcIdx < e2.funcIdx ∨ (e1.funcIdx = e2.funcIdx ∧ e1.origBlock < e2.origBlock)) := by
  unfold extractRv32iV2BootBranchTrace at hExt
  cases hBoot : buildRv32iV2BootImage orig opt cert plan codeBytes cfg with
  | none => rw [hBoot] at hExt; cases hExt
  | some bootImg =>
      rw [hBoot] at hExt
      cases hTr : extractRv32iV2BranchTrace orig opt cert plan codeBytes with
      | none => rw [hTr] at hExt; cases hExt
      | some baseEntries =>
          rw [hTr] at hExt; simp only [Option.some.injEq] at hExt; subst hExt
          rcases extractRv32iV2BranchTrace_sound_and_complete hTr with
            ⟨_, _, hBaseSnd, hBaseComp, hBaseOrd⟩
          rcases buildRv32iV2BootImage_layout_facts hBoot with ⟨stubBytes, hImgBytes, hStubLen, hNoWrap⟩
          refine ⟨bootImg, rfl, ?_, ?_, ?_⟩
          · intro e heMem
            rcases List.mem_map.mp heMem with ⟨be, hbeMem, rfl⟩
            have hSnd := hBaseSnd be hbeMem
            unfold Rv32iBranchTraceEntrySound at hSnd
            unfold liftBootTraceEntry Rv32iBootBranchTraceEntrySound
            cases hK : be.kind with
            | constantFolded taken => rw [hK] at hSnd; exact hSnd
            | sameTargetFolded => rw [hK] at hSnd; exact hSnd
            | jumpThreaded => rw [hK] at hSnd; exact hSnd
            | deadBlock => rw [hK] at hSnd; exact hSnd
            | emitted optBlock branchPcOffset isBne condReg thenEdgePcOffset elseEdgePcOffset
                thenBlockPcOffset elseBlockPcOffset =>
                rw [hK] at hSnd; dsimp only at hSnd ⊢
                rcases hSnd with ⟨hIrSnd, optF, optB, fplan, bplan, thenBp, elseBp,
                  cond, thenTarget, elseTarget, thenArgs, elseArgs, imm13,
                  hF, hFP, hB, hBP, hTm, hTB, hEB,
                  hBrOff, hMod4, hOff3Lt, hTbOff, hEbOff, hTbLe, hEbLe, hTeLe, hEeLe,
                  hFallEq, hTakenEq, hPcRel, hDec4⟩
                refine ⟨hIrSnd, optF, optB, fplan, bplan, thenBp, elseBp,
                  cond, thenTarget, elseTarget, thenArgs, elseArgs, imm13,
                  hF, hFP, hB, hBP, hTm, hTB, hEB, hBrOff, hMod4,
                  by omega, by rw [hImgBytes, List.length_append, hStubLen]; omega,
                  u32_add_ofNat_assoc cfg.imageBase bootImg.stubBytesLen branchPcOffset,
                  ?_,
                  by rw [hTbOff, u32_add_ofNat_assoc],
                  by rw [hEbOff, u32_add_ofNat_assoc],
                  ?_, ?_, ?_⟩
                · rw [u32_add_ofNat_assoc, u32_add_ofNat_toNat_exact cfg.imageBase (bootImg.stubBytesLen + branchPcOffset) (by omega)]
                  omega
                · cases isBne
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hFallEq ⊢
                    rw [hFallEq, show (4 : UInt32) = UInt32.ofNat 4 from rfl, u32_ofNat_add, ← u32_add_assoc_3]
                  · simp only [↓reduceIte] at hFallEq ⊢
                    rw [hFallEq, show (4 : UInt32) = UInt32.ofNat 4 from rfl, u32_ofNat_add, ← u32_add_assoc_3]
                · cases isBne
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hPcRel ⊢
                    rw [← hPcRel, ← u32_add_assoc_3]
                  · simp only [↓reduceIte] at hPcRel ⊢
                    rw [← hPcRel, ← u32_add_assoc_3]
                · intro h0 h1 h2 h3
                  have hb0 : bootImg.imageBytes[bootImg.stubBytesLen + branchPcOffset] = codeBytes[branchPcOffset]'(by omega) := by
                    simp [hImgBytes, ← hStubLen]
                  have hb1 : bootImg.imageBytes[bootImg.stubBytesLen + branchPcOffset + 1] = codeBytes[branchPcOffset + 1]'(by omega) := by
                    have hIdx : bootImg.stubBytesLen + branchPcOffset + 1 = stubBytes.length + (branchPcOffset + 1) := by omega
                    simp [hImgBytes, hIdx]
                  have hb2 : bootImg.imageBytes[bootImg.stubBytesLen + branchPcOffset + 2] = codeBytes[branchPcOffset + 2]'(by omega) := by
                    have hIdx : bootImg.stubBytesLen + branchPcOffset + 2 = stubBytes.length + (branchPcOffset + 2) := by omega
                    simp [hImgBytes, hIdx]
                  have hb3 : bootImg.imageBytes[bootImg.stubBytesLen + branchPcOffset + 3] = codeBytes[branchPcOffset + 3]'(by omega) := by
                    have hIdx : bootImg.stubBytesLen + branchPcOffset + 3 = stubBytes.length + (branchPcOffset + 3) := by omega
                    simp [hImgBytes, hIdx]
                  rw [hb0, hb1, hb2, hb3]
                  exact hDec4 (by omega) (by omega) (by omega) (by omega)
          · intro fi bi origF origB c tt ta et ea hF hB hTerm
            rcases hBaseComp fi bi origF origB c tt ta et ea hF hB hTerm with ⟨be, hbeMem, hbeFi, hbeBi⟩
            exact ⟨liftBootTraceEntry (cfg.imageBase + UInt32.ofNat bootImg.stubBytesLen) be,
              List.mem_map.mpr ⟨be, hbeMem, rfl⟩, hbeFi, hbeBi⟩
          · intro i j e1 e2 hij he1 he2
            rw [List.getElem?_map] at he1 he2
            cases hb1 : baseEntries[i]? with
            | none => rw [hb1] at he1; cases he1
            | some b1 =>
                rw [hb1] at he1; cases he1
                cases hb2 : baseEntries[j]? with
                | none => rw [hb2] at he2; cases he2
                | some b2 =>
                    rw [hb2] at he2; cases he2
                    exact hBaseOrd i j b1 b2 hij hb1 hb2

/--
  **Per-Output Concrete Branch-Trace Certificate Theorem (`v2_concrete_branch_trace_verified`).**

  Instantiated by generated Lean certificates (`magnetite-cli compile-rv32i-v2 ... --emit-cert`)
  purely via Lean kernel reduction (`rfl`) on `extractRv32iV2BranchTrace`.
-/
theorem v2_concrete_branch_trace_verified
    (orig opt : ModuleV2) (cert : OptCert) (plan : Rv32iPlan)
    (codeBytes : List UInt8) (entries : List Rv32iBranchTraceEntry)
    (hExt : extractRv32iV2BranchTrace orig opt cert plan codeBytes = some entries) :
    (∀ e ∈ entries, Rv32iBranchTraceEntrySound orig opt cert plan codeBytes e) ∧
    (∀ fi bi origF origB c tt ta et ea,
      orig.functions[fi]? = some origF →
      origF.blocks[bi]? = some origB →
      origB.term = .brIf c tt ta et ea →
      ∃ e ∈ entries, e.funcIdx = fi ∧ e.origBlock = bi) ∧
    (∀ (i j : Nat) (e1 e2 : Rv32iBranchTraceEntry), i < j → entries[i]? = some e1 → entries[j]? = some e2 →
      e1.funcIdx < e2.funcIdx ∨ (e1.funcIdx = e2.funcIdx ∧ e1.origBlock < e2.origBlock)) :=
  let ⟨_, _, hSnd, hComp, hOrd⟩ := extractRv32iV2BranchTrace_sound_and_complete hExt
  ⟨hSnd, hComp, hOrd⟩

/--
  **Per-Output Concrete Boot-Image Branch-Trace Certificate Theorem
    (`v2_concrete_boot_branch_trace_verified`).**

  Instantiated by generated boot-image Lean certificates (`magnetite-cli compile-rv32i-v2 ...
  --emit-boot-cert`) purely via Lean kernel reduction (`rfl`) on `extractRv32iV2BootBranchTrace`.
-/
theorem v2_concrete_boot_branch_trace_verified
    (orig opt : ModuleV2) (cert : OptCert) (plan : Rv32iPlan)
    (codeBytes : List UInt8) (cfg : BootImageConfig)
    (bootImg : BootImage) (entries : List Rv32iBootBranchTraceEntry)
    (hBoot : buildRv32iV2BootImage orig opt cert plan codeBytes cfg = some bootImg)
    (hExt : extractRv32iV2BootBranchTrace orig opt cert plan codeBytes cfg = some entries) :
    (∀ e ∈ entries, Rv32iBootBranchTraceEntrySound orig opt cert plan codeBytes cfg bootImg e) ∧
    (∀ fi bi origF origB c tt ta et ea,
      orig.functions[fi]? = some origF →
      origF.blocks[bi]? = some origB →
      origB.term = .brIf c tt ta et ea →
      ∃ e ∈ entries, e.funcIdx = fi ∧ e.origBlock = bi) ∧
    (∀ (i j : Nat) (e1 e2 : Rv32iBootBranchTraceEntry), i < j → entries[i]? = some e1 → entries[j]? = some e2 →
      e1.funcIdx < e2.funcIdx ∨ (e1.funcIdx = e2.funcIdx ∧ e1.origBlock < e2.origBlock)) := by
  rcases extractRv32iV2BootBranchTrace_sound_and_complete hExt with ⟨bootImg', hBoot', hSnd, hComp, hOrd⟩
  rw [hBoot] at hBoot'; cases hBoot'
  exact ⟨hSnd, hComp, hOrd⟩

end Magnetite.Proofs.Rv32iV2BranchTrace
