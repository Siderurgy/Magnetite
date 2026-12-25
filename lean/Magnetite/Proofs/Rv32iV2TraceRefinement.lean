import Aeneas
import Magnetite.Extracted.MagnetiteV2Core
import Magnetite.Rv32i.V2BranchTraceSpec
import Magnetite.Proofs.V2IrOptRefinement
import Magnetite.Proofs.Rv32iV2ValRefinement
import Magnetite.Proofs.Rv32iV2BootRefinement
import Magnetite.Proofs.Rv32iV2BranchTrace

/-!
# Aeneas Implementation Refinement for RV32I & Boot-Image Branch Traceability

Connects the Charon+Aeneas-extracted Rust branch-traceability extractors
`magnetite_v2_validator::rv32i_trace::extract_rv32i_v2_branch_trace` and
`magnetite_v2_validator::rv32i_trace::extract_rv32i_v2_boot_branch_trace` in
`Magnetite.Extracted.MagnetiteV2Core` directly to the pure Lean 4 specifications
in `Magnetite.Rv32i.V2BranchTraceSpec`, and composes them with
`Magnetite.Proofs.Rv32iV2BranchTrace` to obtain end-to-end soundness,
completeness (totality over every `TermV2.brIf` in `orig`), and strict ordering
theorems directly on the extracted Rust functions.

Standard Lean axioms only (no `sorry`, no `admit`, no `bv_decide`, no `native_decide`).
-/

namespace Magnetite.Proofs.Rv32iV2TraceRefinement

open Aeneas Aeneas.Std Result
open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.Rv32i
open Magnetite.Rv32i.Encode
open Magnetite.Rv32i.V2ValidatorSpec
open Magnetite.Rv32i.V2BootImageSpec
open Magnetite.Rv32i.V2BranchTraceSpec
open Magnetite.Proofs.V2EvalRefinement
open Magnetite.Proofs.V2IrOptRefinement
open Magnetite.Proofs.Rv32iV2IsaSymRefinement
open Magnetite.Proofs.Rv32iV2ValRefinement
open Magnetite.Proofs.Rv32iV2BootRefinement
open Magnetite.Proofs.Rv32iV2BranchTrace

/-! ## 1. Type Aliases & Lifting Functions -/

abbrev RTraceKind     := magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.Rv32iBranchTraceKind
abbrev RTraceEntry    := magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.Rv32iBranchTraceEntry
abbrev RBootTraceKind := magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.Rv32iBootBranchTraceKind
abbrev RBootTraceEntry := magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.Rv32iBootBranchTraceEntry

def liftRv32iBranchTraceKind : RTraceKind → Rv32iBranchTraceKind
  | .Emitted ob brOff isBne cr te ee tb eb =>
      .emitted ob.val brOff.val isBne cr.val te.val ee.val tb.val eb.val
  | .ConstantFolded taken => .constantFolded taken
  | .SameTargetFolded => .sameTargetFolded
  | .JumpThreaded => .jumpThreaded
  | .DeadBlock => .deadBlock

def liftRv32iBranchTraceEntry (e : RTraceEntry) : Rv32iBranchTraceEntry :=
  { funcIdx := e.func_idx.val
    origBlock := e.orig_block.val
    kind := liftRv32iBranchTraceKind e.kind }

def liftRv32iBootBranchTraceKind : RBootTraceKind → Rv32iBootBranchTraceKind
  | .Emitted ob brOff brPc isBne cr te ee tb eb =>
      .emitted ob.val brOff.val (u32ToUInt32 brPc) isBne cr.val
        (u32ToUInt32 te) (u32ToUInt32 ee) (u32ToUInt32 tb) (u32ToUInt32 eb)
  | .ConstantFolded taken => .constantFolded taken
  | .SameTargetFolded => .sameTargetFolded
  | .JumpThreaded => .jumpThreaded
  | .DeadBlock => .deadBlock

def liftRv32iBootBranchTraceEntry (e : RBootTraceEntry) : Rv32iBootBranchTraceEntry :=
  { funcIdx := e.func_idx.val
    origBlock := e.orig_block.val
    kind := liftRv32iBootBranchTraceKind e.kind }

/-! ## 2. Scalar, Vector, and Bounds Helpers -/

private theorem u32_ofNat_eq_u32ToUInt32 (x : Std.U32) :
    UInt32.ofNat x.val = u32ToUInt32 x := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hx : x.val < 2 ^ 32 := x.hBounds
  change (UInt32.ofNat x.val).toNat = (u32ToUInt32 x).toNat
  have h1 : (UInt32.ofNat x.val).toNat = x.val := by
    change x.val % 4294967296 = x.val
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1, u32ToUInt32_toNat]

private theorem u32_wrapping_mul_4_val (x : Std.U32) (hx : x.val * 4 < 2 ^ 32) :
    (core.num.U32.wrapping_mul x 4#u32).val = x.val * 4 := by
  have h := u32ToUInt32_wrapping_mul x 4#u32
  have h1 : (core.num.U32.wrapping_mul x 4#u32).val =
      (u32ToUInt32 (core.num.U32.wrapping_mul x 4#u32)).toNat := (u32ToUInt32_toNat _).symm
  rw [h1, h, UInt32.toNat_mul, u32ToUInt32_toNat, u32ToUInt32_toNat]
  have h4 : (4#u32).val = 4 := rfl
  rw [h4]
  exact Nat.mod_eq_of_lt hx

private theorem u32_wrapping_add_1_val (x : Std.U32) (hx : x.val + 1 < 2 ^ 32) :
    (core.num.U32.wrapping_add x 1#u32).val = x.val + 1 := by
  have h := u32ToUInt32_wrapping_add x 1#u32
  have h1 : (core.num.U32.wrapping_add x 1#u32).val =
      (u32ToUInt32 (core.num.U32.wrapping_add x 1#u32)).toNat := (u32ToUInt32_toNat _).symm
  rw [h1, h, UInt32.toNat_add, u32ToUInt32_toNat, u32ToUInt32_toNat]
  have h1v : (1#u32).val = 1 := rfl
  rw [h1v]
  exact Nat.mod_eq_of_lt hx

private theorem u32_wrapping_add_ofNat (a b : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_add a b) = u32ToUInt32 a + UInt32.ofNat b.val := by
  rw [u32ToUInt32_wrapping_add, u32_ofNat_eq_u32ToUInt32]

private theorem u32_cast_usize_val' (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  have hx : x.val < 2 ^ 32 := x.hBounds
  have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h32 | h64
    · rw [h32]
    · rw [h64]; omega
  have h1 : (UScalar.cast .Usize x).val = x.val % 2 ^ System.Platform.numBits := by
    change (UScalar.cast .Usize x).bv.toNat = _
    rw [UScalar.cast_bv_eq .Usize x, BitVec.toNat_setWidth]; rfl
  rw [h1]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx hpow)

private theorem decodeProgram_length' (bs : List UInt8) (prog : List Instr)
    (h : decodeProgram bs = some prog) : prog.length * 4 = bs.length := by
  have hlen := (Magnetite.Proofs.Rv32iV2Validator.decodeProgram_spec bs prog h).1
  omega

private theorem validateRv32iV2_facts
    {opt : ModuleV2} {plan : Rv32iPlan} {codeBytes : List UInt8} {prog : List Instr}
    (hVal : validateRv32iV2 opt plan codeBytes = true)
    (hDec : decodeProgram codeBytes = some prog) :
    validateModuleV2 opt = true ∧ prog.length ≤ 16384 := by
  unfold validateRv32iV2 at hVal
  cases hvm : validateModuleV2 opt with
  | false => simp [hvm] at hVal
  | true =>
      simp only [hvm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVal
      split at hVal
      · cases hVal
      · split at hVal
        · cases hVal
        · rename_i hLenLe
          have hLen := decodeProgram_length' codeBytes prog hDec
          exact ⟨rfl, by omega⟩

private theorem decodeCodeBytes_implies_decodeProgram {bs : List UInt8} {prog : List Instr}
    (h : decodeCodeBytes bs = some prog) :
    decodeProgram bs = some prog := by
  unfold decodeCodeBytes at h
  split at h
  · cases h
  · exact h

/-! ## 3. Helper Function Refinements -/

private theorem choose_u32_spec (cond : Bool) (a b res : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.choose_u32 cond a b = ok res) :
    res = if cond then a else b := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.choose_u32 at h
  cases cond <;> simp only [↓reduceIte, Bool.false_eq_true, ok.injEq] at h ⊢ <;> exact h.symm

private theorem decode_branch_zero_info_spec (ins : RInstr) (res : Option (Bool × Std.U8))
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.decode_branch_zero_info ins = ok res) :
    res.map (fun p => (p.1, p.2.val)) = decodeBranchZeroInfo (liftRv32iInstr ins) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.decode_branch_zero_info at h
  cases ins with
  | Beq rs1 rs2 imm =>
      have hZero : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO.val = Rv32i.regZero := by
        unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO Rv32i.regZero; rfl
      by_cases h0 : rs2 = magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO
      · subst h0
        simp only [↓reduceIte, ok.injEq] at h; subst h
        simp [liftRv32iInstr, decodeBranchZeroInfo, hZero]
      · have h0' : (rs2.val == Rv32i.regZero) = false :=
          beq_false_of_ne (fun e => h0 (UScalar.eq_of_val_eq (by rw [e, hZero])))
        simp only [h0, ↓reduceIte, ok.injEq] at h; subst h
        simp [liftRv32iInstr, decodeBranchZeroInfo, h0']
  | Bne rs1 rs2 imm =>
      have hZero : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO.val = Rv32i.regZero := by
        unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO Rv32i.regZero; rfl
      by_cases h0 : rs2 = magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO
      · subst h0
        simp only [↓reduceIte, ok.injEq] at h; subst h
        simp [liftRv32iInstr, decodeBranchZeroInfo, hZero]
      · have h0' : (rs2.val == Rv32i.regZero) = false :=
          beq_false_of_ne (fun e => h0 (UScalar.eq_of_val_eq (by rw [e, hZero])))
        simp only [h0, ↓reduceIte, ok.injEq] at h; subst h
        simp [liftRv32iInstr, decodeBranchZeroInfo, h0']
  | _ =>
      simp only [ok.injEq] at h; subst h
      rfl

/-! ## 4. Per-Entry & List Trace Construction Refinement -/

private theorem build_rv32i_trace_entry_spec
    (opt : magnetite_ir_v2.ModuleV2) (plan : RPlan) (prog : Slice RInstr)
    (prov : magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrBranchProvenance)
    (codeBytes : List UInt8) (entry : RTraceEntry)
    (hVal : validateRv32iV2 (liftModuleV2 opt) (liftRv32iPlan plan) codeBytes = true)
    (hDec : decodeProgram codeBytes = some (prog.val.map liftRv32iInstr))
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.build_rv32i_trace_entry opt plan prog prov = ok (some entry)) :
    buildRv32iTraceEntry (liftModuleV2 opt) (liftRv32iPlan plan) (prog.val.map liftRv32iInstr)
      (liftIrBranchProvenance prov) = some (liftRv32iBranchTraceEntry entry) := by
  have ⟨hOptVal, hProgLenLe⟩ := validateRv32iV2_facts hVal hDec
  have hProgLen : prog.val.length ≤ 16384 := by simpa using hProgLenLe
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.build_rv32i_trace_entry at h
  unfold buildRv32iTraceEntry
  cases hOut : prov.outcome with
  | ConstantFolded taken =>
      rw [hOut] at h; simp only [ok.injEq, Option.some.injEq] at h; subst h
      simp [liftIrBranchProvenance, hOut, liftIrBranchOutcome, liftRv32iBranchTraceEntry, liftRv32iBranchTraceKind]
  | SameTargetFolded =>
      rw [hOut] at h; simp only [ok.injEq, Option.some.injEq] at h; subst h
      simp [liftIrBranchProvenance, hOut, liftIrBranchOutcome, liftRv32iBranchTraceEntry, liftRv32iBranchTraceKind]
  | JumpThreaded =>
      rw [hOut] at h; simp only [ok.injEq, Option.some.injEq] at h; subst h
      simp [liftIrBranchProvenance, hOut, liftIrBranchOutcome, liftRv32iBranchTraceEntry, liftRv32iBranchTraceKind]
  | DeadBlock =>
      rw [hOut] at h; simp only [ok.injEq, Option.some.injEq] at h; subst h
      simp [liftIrBranchProvenance, hOut, liftIrBranchOutcome, liftRv32iBranchTraceEntry, liftRv32iBranchTraceKind]
  | Surviving opt_block =>
      rw [hOut] at h
      simp only [lift, bind_ok] at h
      split at h
      · simp only [ok.injEq] at h; cases h
      · rename_i hFiOpt
        split at h
        · simp only [ok.injEq] at h; cases h
        · rename_i hFiPlan
          rcases ok_bind_elim h with ⟨opt_f, hOptF, h1⟩
          rcases ok_bind_elim h1 with ⟨fplan, hFPlan, h2⟩
          split at h2
          · simp only [ok.injEq] at h2; cases h2
          · rename_i hObOpt
            split at h2
            · simp only [ok.injEq] at h2; cases h2
            · rename_i hObPlan
              rcases ok_bind_elim h2 with ⟨bv, hBv, h3⟩
              have hFiV := u32_cast_usize_val' prov.func_idx
              have hObV := u32_cast_usize_val' opt_block
              have ⟨_, hgOptF⟩ := vec_index_ok hOptF; rw [hFiV] at hgOptF
              have ⟨_, hgFPlan⟩ := vec_index_ok hFPlan; rw [hFiV] at hgFPlan
              have ⟨_, hgBv⟩ := vec_index_ok hBv; rw [hObV] at hgBv
              have hOptFLift : (liftModuleV2 opt).functions[prov.func_idx.val]? = some (liftFunctionV2 opt_f) := by
                simp [liftModuleV2, List.getElem?_map, hgOptF]
              have hFPlanLift : (liftRv32iPlan plan).funcs[prov.func_idx.val]? = some (liftRv32iFuncPlan fplan) := by
                simp [liftRv32iPlan, List.getElem?_map, hgFPlan]
              have hBvLift : (liftFunctionV2 opt_f).blocks[opt_block.val]? = some (liftBlockV2 bv) := by
                simp [liftFunctionV2, List.getElem?_map, hgBv]
              cases hTm : bv.term with
              | Trap => rw [hTm] at h3; simp only [ok.injEq] at h3; cases h3
              | Jump _ _ => rw [hTm] at h3; simp only [ok.injEq] at h3; cases h3
              | Return _ => rw [hTm] at h3; simp only [ok.injEq] at h3; cases h3
              | BrIf cond then_target then_args else_target else_args =>
                  rw [hTm] at h3
                  dsimp only at h3
                  split at h3
                  · simp only [ok.injEq] at h3; cases h3
                  · rename_i hTtLt
                    split at h3
                    · simp only [ok.injEq] at h3; cases h3
                    · rename_i hEtLt
                      rcases ok_bind_elim h3 with ⟨bplan, hBPlan, h4⟩
                      have ⟨_, hgBPlan⟩ := vec_index_ok hBPlan; rw [hObV] at hgBPlan
                      have hBPlanLift : (liftRv32iFuncPlan fplan).blocks[opt_block.val]? = some (liftRv32iBlockPlan bplan) := by
                        simp [liftRv32iFuncPlan, List.getElem?_map, hgBPlan]
                      split at h4
                      · simp only [ok.injEq] at h4; cases h4
                      · rename_i hBrLt
                        rcases ok_bind_elim h4 with ⟨i7, hi7, h5⟩
                        have hi7v := uscalar_add_ok hi7
                        have hBrV := u32_cast_usize_val' bplan.br_idx
                        have hStub2V := u32_cast_usize_val' bplan.else_stub_idx
                        split at h5
                        · simp only [ok.injEq] at h5; cases h5
                        · rename_i hBr1Le
                          split at h5
                          · simp only [ok.injEq] at h5; cases h5
                          · rename_i hStub2Le
                            rcases ok_bind_elim h5 with ⟨rii, hRii, h6⟩
                            rcases ok_bind_elim h6 with ⟨o, ho, h7⟩
                            cases o with
                            | none => simp only [ok.injEq] at h7; cases h7
                            | some info =>
                                rcases info with ⟨is_bne, cond_reg⟩
                                dsimp only at h7
                                rcases ok_bind_elim h7 with ⟨then_edge_pc_offset, hTe, h8⟩
                                rcases ok_bind_elim h8 with ⟨else_edge_pc_offset, hEe, h9⟩
                                rcases ok_bind_elim h9 with ⟨ribp, hRibp, h10⟩
                                rcases ok_bind_elim h10 with ⟨ribp1, hRibp1, h11⟩
                                simp only [ok.injEq, Option.some.injEq] at h11
                                subst h11
                                have hTtV := u32_cast_usize_val' then_target
                                have hEtV := u32_cast_usize_val' else_target
                                have ⟨_, hgRibp⟩ := vec_index_ok hRibp; rw [hTtV] at hgRibp
                                have ⟨_, hgRibp1⟩ := vec_index_ok hRibp1; rw [hEtV] at hgRibp1
                                have hThenBpLift : (liftRv32iFuncPlan fplan).blocks[then_target.val]? = some (liftRv32iBlockPlan ribp) := by
                                  simp [liftRv32iFuncPlan, List.getElem?_map, hgRibp]
                                have hElseBpLift : (liftRv32iFuncPlan fplan).blocks[else_target.val]? = some (liftRv32iBlockPlan ribp1) := by
                                  simp [liftRv32iFuncPlan, List.getElem?_map, hgRibp1]
                                have hBrLtNat : bplan.br_idx.val < prog.val.length := by
                                  have : ¬((Slice.len prog).val ≤ (UScalar.cast .Usize bplan.br_idx).val) := hBrLt
                                  rw [slice_len_val, hBrV] at this; omega
                                have hStub2LeNat : bplan.else_stub_idx.val ≤ prog.val.length := by
                                  have : ¬((Slice.len prog).val < (UScalar.cast .Usize bplan.else_stub_idx).val) := hStub2Le
                                  rw [slice_len_val, hStub2V] at this; omega
                                have hBvTermLift : (liftBlockV2 bv).term =
                                    .brIf cond.val then_target.val (u32sToNatList then_args.val)
                                      else_target.val (u32sToNatList else_args.val) := by
                                  simp [liftBlockV2, liftTermV2, hTm]
                                have ⟨hTtOptLt, hEtOptLt⟩ := validateModuleV2_brIf_targets_lt hOptVal hOptFLift hBvLift hBvTermLift
                                have ⟨hThenStLe, hThenEndLe⟩ := validateRv32iV2_block_bounds hVal hDec hOptFLift hFPlanLift hTtOptLt hThenBpLift
                                have ⟨hElseStLe, hElseEndLe⟩ := validateRv32iV2_block_bounds hVal hDec hOptFLift hFPlanLift hEtOptLt hElseBpLift
                                have hThenStBound : ribp.start_idx.val ≤ 16384 := by
                                  simp only [liftRv32iBlockPlan, List.length_map] at hThenStLe hThenEndLe; omega
                                have hElseStBound : ribp1.start_idx.val ≤ 16384 := by
                                  simp only [liftRv32iBlockPlan, List.length_map] at hElseStLe hElseEndLe; omega
                                have hBrMul := u32_wrapping_mul_4_val bplan.br_idx (by omega)
                                have hBrAdd := u32_wrapping_add_1_val bplan.br_idx (by omega)
                                have hFallMul : (core.num.U32.wrapping_mul (core.num.U32.wrapping_add bplan.br_idx 1#u32) 4#u32).val =
                                    (bplan.br_idx.val + 1) * 4 := by
                                  rw [u32_wrapping_mul_4_val _ (by rw [hBrAdd]; omega), hBrAdd]
                                have hTakenMul := u32_wrapping_mul_4_val bplan.else_stub_idx (by omega)
                                have hThenMul := u32_wrapping_mul_4_val ribp.start_idx (by omega)
                                have hElseMul := u32_wrapping_mul_4_val ribp1.start_idx (by omega)
                                have hTeEq := choose_u32_spec is_bne _ _ _ hTe
                                have hEeEq := choose_u32_spec is_bne _ _ _ hEe
                                have ⟨_, hgRii⟩ := slice_index_ok hRii; rw [hBrV] at hgRii
                                have hProgGet : (prog.val.map liftRv32iInstr)[bplan.br_idx.val]? = some (liftRv32iInstr rii) := by
                                  simp [List.getElem?_map, hgRii]
                                have hDecBr := decode_branch_zero_info_spec rii (some (is_bne, cond_reg)) ho
                                simp only [Option.map_some] at hDecBr
                                simp only [liftIrBranchProvenance, hOut, liftIrBranchOutcome, hOptFLift, hFPlanLift,
                                  hBvLift, hBPlanLift, hBvTermLift, hThenBpLift, hElseBpLift, liftRv32iBlockPlan]
                                have hCondTrue : (decide (bplan.br_idx.val < (prog.val.map liftRv32iInstr).length) &&
                                    decide (bplan.br_idx.val + 1 ≤ (prog.val.map liftRv32iInstr).length) &&
                                    decide (bplan.else_stub_idx.val ≤ (prog.val.map liftRv32iInstr).length)) = true := by
                                  simp only [List.length_map, Bool.and_eq_true, decide_eq_true_eq]
                                  omega
                                simp only [hCondTrue, ↓reduceIte, hProgGet, ← hDecBr]
                                simp only [liftRv32iBranchTraceEntry, liftRv32iBranchTraceKind, hTeEq, hEeEq,
                                  hBrMul, hThenMul, hElseMul]
                                cases is_bne <;> simp only [↓reduceIte, Bool.false_eq_true, hFallMul, hTakenMul]

private theorem build_rv32i_trace_at_spec
    (opt : magnetite_ir_v2.ModuleV2) (plan : RPlan) (prog : Slice RInstr)
    (provs : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrBranchProvenance)
    (codeBytes : List UInt8)
    (hVal : validateRv32iV2 (liftModuleV2 opt) (liftRv32iPlan plan) codeBytes = true)
    (hDec : decodeProgram codeBytes = some (prog.val.map liftRv32iInstr)) :
    ∀ (n : Nat) (i : Std.Usize) (out res : alloc.vec.Vec RTraceEntry),
      provs.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.build_rv32i_trace_at opt plan prog provs i out = ok (some res) →
      ∃ tail,
        buildRv32iTraceList (liftModuleV2 opt) (liftRv32iPlan plan) (prog.val.map liftRv32iInstr)
          ((provs.val.drop i.val).map liftIrBranchProvenance) = some tail ∧
        res.val.map liftRv32iBranchTraceEntry = out.val.map liftRv32iBranchTraceEntry ++ tail
  | 0, i, out, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.build_rv32i_trace_at] at h
      have hge : i ≥ Slice.len provs := by
        show (Slice.len provs).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Option.some.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨[], rfl, by simp⟩
  | n + 1, i, out, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.build_rv32i_trace_at] at h
      have hlt : ¬(i ≥ Slice.len provs) := by
        show ¬((Slice.len provs).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨ibp, hibp, h1⟩
      rcases ok_bind_elim h1 with ⟨o, ho, h2⟩
      cases o with
      | none => simp only [ok.injEq] at h2; cases h2
      | some entry =>
          rcases ok_bind_elim h2 with ⟨out1, hout1, h3⟩
          rcases ok_bind_elim h3 with ⟨i2, hi2, hrec⟩
          have hi2v := uscalar_add_ok hi2
          have h1u : (1#usize).val = 1 := rfl
          rw [h1u] at hi2v
          have hout1v := vec_push_ok hout1
          have ⟨_, hgibp⟩ := slice_index_ok hibp
          have hEntry := build_rv32i_trace_entry_spec opt plan prog ibp codeBytes entry hVal hDec ho
          rcases build_rv32i_trace_at_spec opt plan prog provs codeBytes hVal hDec n i2 out1 res (by omega) hrec with
            ⟨tail, hTail, hResEq⟩
          have hDrop : provs.val.drop i.val = ibp :: provs.val.drop (i.val + 1) := by
            have hlt' : i.val < provs.val.length := by omega
            have hGet : provs.val[i.val] = ibp := by
              have := List.getElem?_eq_getElem hlt'; rw [this] at hgibp; cases hgibp; rfl
            rw [← hGet]
            exact List.drop_eq_getElem_cons hlt'
          rw [hDrop]
          simp only [List.map_cons, buildRv32iTraceList, hEntry]
          have hTail' : buildRv32iTraceList (liftModuleV2 opt) (liftRv32iPlan plan) (prog.val.map liftRv32iInstr)
              ((provs.val.drop (i.val + 1)).map liftIrBranchProvenance) = some tail := by
            simpa [hi2v] using hTail
          rw [hTail']
          refine ⟨liftRv32iBranchTraceEntry entry :: tail, rfl, ?_⟩
          rw [hResEq, hout1v, List.map_append]; simp

/--
  **Implementation Refinement of Rust `extract_rv32i_v2_branch_trace`.**
-/
theorem extract_rv32i_v2_branch_trace_refines
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8) (entries : alloc.vec.Vec RTraceEntry)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.extract_rv32i_v2_branch_trace
      orig opt cert plan codeBytes = ok (some entries)) :
    extractRv32iV2BranchTrace (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert)
      (liftRv32iPlan plan) (bytesToList codeBytes.val) =
      some (entries.val.map liftRv32iBranchTraceEntry) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.extract_rv32i_v2_branch_trace at h
  rcases ok_bind_elim h with ⟨b, hb, h1⟩
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1; cases h1
  | true =>
      simp only [↓reduceIte] at h1
      have ⟨hIr, hRv⟩ := validate_v2_pipeline_refines orig opt cert plan codeBytes hb
      rcases ok_bind_elim h1 with ⟨oProg, hProg, h2⟩
      cases oProg with
      | none => simp only [ok.injEq] at h2; cases h2
      | some p =>
          rcases ok_bind_elim h2 with ⟨oProv, hProv, h3⟩
          cases oProv with
          | none => simp only [ok.injEq] at h3; cases h3
          | some p1 =>
              have hDecCode := decode_code_bytes_spec codeBytes hProg
              have hDecProg := decodeCodeBytes_implies_decodeProgram hDecCode
              have hProvSpec := extract_ir_branch_provenance_refines orig opt cert p1 hProv
              have hpD : (alloc.vec.Vec.deref p).val = p.val := by rw [vec_deref_eq]; rfl
              have hp1D : (alloc.vec.Vec.deref p1).val = p1.val := by rw [vec_deref_eq]; rfl
              have h0u : (0#usize).val = 0 := rfl
              have hDecProgD : decodeProgram (bytesToList codeBytes.val) =
                  some ((alloc.vec.Vec.deref p).val.map liftRv32iInstr) := by
                rw [hpD]; exact hDecProg
              rcases build_rv32i_trace_at_spec opt plan (alloc.vec.Vec.deref p) (alloc.vec.Vec.deref p1)
                  (bytesToList codeBytes.val) hRv hDecProgD p1.val.length 0#usize
                  (alloc.vec.Vec.new _) entries (by rw [hp1D, h0u]; omega) h3 with ⟨tail, hTail, hResEq⟩
              have hNil : (alloc.vec.Vec.new RTraceEntry).val.map liftRv32iBranchTraceEntry = [] := rfl
              rw [hNil, List.nil_append] at hResEq
              rw [hpD, hp1D, h0u, List.drop_zero] at hTail
              unfold extractRv32iV2BranchTrace
              simp only [hIr, hRv, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hDecProg, hProvSpec, hResEq]
              exact hTail

/-! ## 5. Boot-Image Branch Trace Refinement -/

private theorem lift_boot_trace_entry_spec (codeBase : Std.U32) (e : RTraceEntry) (res : RBootTraceEntry)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.lift_boot_trace_entry codeBase e = ok res) :
    liftRv32iBootBranchTraceEntry res = liftBootTraceEntry (u32ToUInt32 codeBase) (liftRv32iBranchTraceEntry e) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.lift_boot_trace_entry at h
  cases hk : e.kind with
  | Emitted ob brOff isBne cr te ee tb eb =>
      rw [hk] at h
      simp only [lift, bind_ok, ok.injEq] at h; subst h
      simp only [liftRv32iBootBranchTraceEntry, liftRv32iBootBranchTraceKind,
        liftBootTraceEntry, liftRv32iBranchTraceEntry, hk, liftRv32iBranchTraceKind,
        u32_wrapping_add_ofNat]
  | ConstantFolded taken =>
      rw [hk] at h; simp only [ok.injEq] at h; subst h
      simp [liftRv32iBootBranchTraceEntry, liftRv32iBootBranchTraceKind,
        liftBootTraceEntry, liftRv32iBranchTraceEntry, hk, liftRv32iBranchTraceKind]
  | SameTargetFolded =>
      rw [hk] at h; simp only [ok.injEq] at h; subst h
      simp [liftRv32iBootBranchTraceEntry, liftRv32iBootBranchTraceKind,
        liftBootTraceEntry, liftRv32iBranchTraceEntry, hk, liftRv32iBranchTraceKind]
  | JumpThreaded =>
      rw [hk] at h; simp only [ok.injEq] at h; subst h
      simp [liftRv32iBootBranchTraceEntry, liftRv32iBootBranchTraceKind,
        liftBootTraceEntry, liftRv32iBranchTraceEntry, hk, liftRv32iBranchTraceKind]
  | DeadBlock =>
      rw [hk] at h; simp only [ok.injEq] at h; subst h
      simp [liftRv32iBootBranchTraceEntry, liftRv32iBootBranchTraceKind,
        liftBootTraceEntry, liftRv32iBranchTraceEntry, hk, liftRv32iBranchTraceKind]

private theorem lift_boot_trace_at_spec (codeBase : Std.U32) (entries : Slice RTraceEntry) :
    ∀ (n : Nat) (i : Std.Usize) (out res : alloc.vec.Vec RBootTraceEntry),
      entries.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.lift_boot_trace_at codeBase entries i out = ok res →
      res.val.map liftRv32iBootBranchTraceEntry =
        out.val.map liftRv32iBootBranchTraceEntry ++
          ((entries.val.drop i.val).map (fun e => liftBootTraceEntry (u32ToUInt32 codeBase) (liftRv32iBranchTraceEntry e)))
  | 0, i, out, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.lift_boot_trace_at] at h
      have hge : i ≥ Slice.len entries := by
        show (Slice.len entries).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]; simp
  | n + 1, i, out, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.lift_boot_trace_at] at h
      have hlt : ¬(i ≥ Slice.len entries) := by
        show ¬((Slice.len entries).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨e, he, h1⟩
      rcases ok_bind_elim h1 with ⟨be, hbe, h2⟩
      rcases ok_bind_elim h2 with ⟨out1, hout1, h3⟩
      rcases ok_bind_elim h3 with ⟨i2, hi2, hrec⟩
      have hi2v := uscalar_add_ok hi2
      have h1u : (1#usize).val = 1 := rfl
      rw [h1u] at hi2v
      have hout1v := vec_push_ok hout1
      have ⟨_, hge⟩ := slice_index_ok he
      have hBeEq := lift_boot_trace_entry_spec codeBase e be hbe
      have hIh := lift_boot_trace_at_spec codeBase entries n i2 out1 res (by omega) hrec
      have hDrop : entries.val.drop i.val = e :: entries.val.drop (i.val + 1) := by
        have hlt' : i.val < entries.val.length := by omega
        have hGet : entries.val[i.val] = e := by
          have := List.getElem?_eq_getElem hlt'; rw [this] at hge; cases hge; rfl
        rw [← hGet]
        exact List.drop_eq_getElem_cons hlt'
      rw [hDrop, hIh, hout1v, List.map_append]
      simp [hi2v, hBeEq]

/--
  **Implementation Refinement of Rust `extract_rv32i_v2_boot_branch_trace`.**
-/
theorem extract_rv32i_v2_boot_branch_trace_refines
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8) (cfg : RBootConfig)
    (entries : alloc.vec.Vec RBootTraceEntry)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.extract_rv32i_v2_boot_branch_trace
      orig opt cert plan codeBytes cfg = ok (some entries)) :
    extractRv32iV2BootBranchTrace (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert)
      (liftRv32iPlan plan) (bytesToList codeBytes.val) (liftBootImageConfig cfg) =
      some (entries.val.map liftRv32iBootBranchTraceEntry) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.extract_rv32i_v2_boot_branch_trace at h
  rcases ok_bind_elim h with ⟨oImg, hImg, h1⟩
  cases oImg with
  | none => simp only [ok.injEq] at h1; cases h1
  | some img =>
      rcases ok_bind_elim h1 with ⟨oEnt, hEnt, h2⟩
      cases oEnt with
      | none => simp only [ok.injEq] at h2; cases h2
      | some baseEnt =>
          simp only [lift, bind_ok] at h2
          rcases ok_bind_elim h2 with ⟨v, hv, h3⟩
          simp only [ok.injEq, Option.some.injEq] at h3; subst h3
          have hBootSpec := build_rv32i_v2_boot_image_refines orig opt cert plan codeBytes cfg img hImg
          have hTrSpec := extract_rv32i_v2_branch_trace_refines orig opt cert plan codeBytes baseEnt hEnt
          have hbD : (alloc.vec.Vec.deref baseEnt).val = baseEnt.val := by rw [vec_deref_eq]; rfl
          have h0u : (0#usize).val = 0 := rfl
          have hLift := lift_boot_trace_at_spec
            (core.num.U32.wrapping_add cfg.image_base img.stub_bytes_len)
            (alloc.vec.Vec.deref baseEnt) baseEnt.val.length 0#usize
            (alloc.vec.Vec.new _) v (by rw [hbD, h0u]; omega) hv
          have hNil : (alloc.vec.Vec.new RBootTraceEntry).val.map liftRv32iBootBranchTraceEntry = [] := rfl
          rw [hNil, List.nil_append, hbD, h0u, List.drop_zero] at hLift
          unfold extractRv32iV2BootBranchTrace
          rw [hBootSpec, hTrSpec]
          dsimp only [liftBootImageConfig, liftBootImage]
          rw [u32_wrapping_add_ofNat] at hLift
          simpa [List.map_map, Function.comp_def] using congrArg some hLift.symm

/-! ## 6. End-to-End Rust Branch Traceability Theorems -/

/--
  **End-to-End Branch Traceability Theorem on the Extracted Rust Extractor.**

  Whenever the Charon+Aeneas-extracted Rust function
  `magnetite_v2_validator::rv32i_trace::extract_rv32i_v2_branch_trace` accepts
  `(orig, opt, cert, plan, codeBytes)` and returns `ok (some entries)`:
  1. Both Gate 1 and Gate 2 accept the lifted inputs;
  2. Every entry in `entries` is sound (every surviving branch decodes directly from
     `codeBytes` at `branch_pc_offset` with exact `then`/`else` edge and block PC offsets;
     every eliminated branch carries proved Gate 1 elimination soundness);
  3. Every `TermV2.brIf` in `orig` has a corresponding entry in `entries` (totality);
  4. Entries are strictly ordered and unique by `(funcIdx, origBlock)`.
-/
theorem rust_v2_branch_trace_sound_and_complete
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8) (entries : alloc.vec.Vec RTraceEntry)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.extract_rv32i_v2_branch_trace
      orig opt cert plan codeBytes = ok (some entries)) :
    let lifted := entries.val.map liftRv32iBranchTraceEntry
    validateIrOpt (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert) = true ∧
    validateRv32iV2 (liftModuleV2 opt) (liftRv32iPlan plan) (bytesToList codeBytes.val) = true ∧
    (∀ e ∈ lifted,
      Rv32iBranchTraceEntrySound (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert)
        (liftRv32iPlan plan) (bytesToList codeBytes.val) e) ∧
    (∀ fi bi origF origB c tt ta et ea,
      (liftModuleV2 orig).functions[fi]? = some origF →
      origF.blocks[bi]? = some origB →
      origB.term = .brIf c tt ta et ea →
      ∃ e ∈ lifted, e.funcIdx = fi ∧ e.origBlock = bi) ∧
    (∀ (i j : Nat) (e1 e2 : Rv32iBranchTraceEntry), i < j → lifted[i]? = some e1 → lifted[j]? = some e2 →
      e1.funcIdx < e2.funcIdx ∨ (e1.funcIdx = e2.funcIdx ∧ e1.origBlock < e2.origBlock)) :=
  extractRv32iV2BranchTrace_sound_and_complete
    (extract_rv32i_v2_branch_trace_refines orig opt cert plan codeBytes entries h)

/--
  **End-to-End Bootable Flat-Image Branch Traceability Theorem on the Extracted Rust Extractor.**

  Whenever the Charon+Aeneas-extracted Rust function
  `magnetite_v2_validator::rv32i_trace::extract_rv32i_v2_boot_branch_trace` accepts
  `(orig, opt, cert, plan, codeBytes, cfg)` and returns `ok (some entries)`:
  1. `buildRv32iV2BootImage` succeeds with `bootImg`;
  2. Every entry in `entries` is sound: surviving branches decode directly from
     `bootImg.imageBytes` at `bootImg.stubBytesLen + branchPcOffset` with exact non-wrapping
     absolute boot PCs `branchPc`, `thenEdgePc`, `elseEdgePc`, `thenBlockPc`, and `elseBlockPc`,
     while eliminated branches carry proved Gate 1 elimination soundness;
  3. Every `TermV2.brIf` in `orig` has a corresponding entry in `entries` (totality);
  4. Entries are strictly ordered and unique by `(funcIdx, origBlock)`.
-/
theorem rust_v2_boot_branch_trace_sound_and_complete
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8) (cfg : RBootConfig)
    (entries : alloc.vec.Vec RBootTraceEntry)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_trace.extract_rv32i_v2_boot_branch_trace
      orig opt cert plan codeBytes cfg = ok (some entries)) :
    let lifted := entries.val.map liftRv32iBootBranchTraceEntry
    ∃ bootImg,
      buildRv32iV2BootImage (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert)
        (liftRv32iPlan plan) (bytesToList codeBytes.val) (liftBootImageConfig cfg) = some bootImg ∧
      (∀ e ∈ lifted,
        Rv32iBootBranchTraceEntrySound (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert)
          (liftRv32iPlan plan) (bytesToList codeBytes.val) (liftBootImageConfig cfg) bootImg e) ∧
      (∀ fi bi origF origB c tt ta et ea,
        (liftModuleV2 orig).functions[fi]? = some origF →
        origF.blocks[bi]? = some origB →
        origB.term = .brIf c tt ta et ea →
        ∃ e ∈ lifted, e.funcIdx = fi ∧ e.origBlock = bi) ∧
      (∀ (i j : Nat) (e1 e2 : Rv32iBootBranchTraceEntry), i < j → lifted[i]? = some e1 → lifted[j]? = some e2 →
        e1.funcIdx < e2.funcIdx ∨ (e1.funcIdx = e2.funcIdx ∧ e1.origBlock < e2.origBlock)) :=
  extractRv32iV2BootBranchTrace_sound_and_complete
    (extract_rv32i_v2_boot_branch_trace_refines orig opt cert plan codeBytes cfg entries h)

end Magnetite.Proofs.Rv32iV2TraceRefinement
