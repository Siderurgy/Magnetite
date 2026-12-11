import Aeneas
import Magnetite.Extracted.MagnetiteV2Core
import Magnetite.Rv32i.V2BootImageSpec
import Magnetite.Proofs.Rv32iV2ValRefinement

/-!
# Aeneas Implementation Refinement for the Bootable RV32I Flat Image Builder

Connects the Charon+Aeneas-extracted Rust function
`magnetite_v2_validator::rv32i_image::build_rv32i_v2_boot_image` in
`Magnetite.Extracted.MagnetiteV2Core` directly to the pure Lean 4 specification
`Magnetite.Rv32i.V2BootImageSpec.buildRv32iV2BootImage`.

Whenever the Rust builder succeeds (`ok (some rustImg)`), the pure Lean specification succeeds
on the lifted inputs and produces the exact lifted `BootImage` (`liftBootImage rustImg`).
Standard Lean axioms only (no `sorry`, no `admit`, no `bv_decide`).
-/

namespace Magnetite.Proofs.Rv32iV2BootRefinement

open Aeneas Aeneas.Std Result
open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.Rv32i (Instr Reg)
open Magnetite.Rv32i.Encode
open Magnetite.Rv32i.V2ValidatorSpec
open Magnetite.Rv32i.V2BootImageSpec
open Magnetite.Proofs.V2EvalRefinement
open Magnetite.Proofs.V2IrOptRefinement
open Magnetite.Proofs.Rv32iV2IsaSymRefinement
open Magnetite.Proofs.Rv32iV2ValRefinement

/-! ## 1. Type Aliases & Lifting Functions -/

abbrev RBootConfig := magnetite_ir_v2.magnetite_v2_validator.rv32i_image.BootImageConfig
abbrev RBootImage  := magnetite_ir_v2.magnetite_v2_validator.rv32i_image.BootImage

def liftBootImageConfig (cfg : RBootConfig) : BootImageConfig :=
  { imageBase   := u32ToUInt32 cfg.image_base
    stackTop    := u32ToUInt32 cfg.stack_top
    stackBudget := u32ToUInt32 cfg.stack_budget
    memBase     := u32ToUInt32 cfg.mem_base
    argsBase    := u32ToUInt32 cfg.args_base }

def liftBootImage (img : RBootImage) : BootImage :=
  { imageBytes      := bytesToList img.image_bytes.val
    stubBytesLen    := img.stub_bytes_len.val
    haltOffset      := img.halt_offset.val
    staticPeakStack := img.static_peak_stack.val
    argWords        := img.arg_words.val }

/-! ## 2. Scalar Cast & Helper Lemmas -/

private theorem u32_cast_u64_val (x : Std.U32) : (UScalar.cast .U64 x).val = x.val := by
  have hx : x.val < 2 ^ 32 := x.hBounds
  have h1 : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by
    change (UScalar.cast .U64 x).bv.toNat = _
    rw [UScalar.cast_bv_eq .U64 x, BitVec.toNat_setWidth]; rfl
  rw [h1]; exact Nat.mod_eq_of_lt (by omega)

private theorem usize_cast_u64_val (x : Std.Usize) : (UScalar.cast .U64 x).val = x.val := by
  have hbits : UScalarTy.Usize.numBits ≤ 64 := by
    have := System.Platform.numBits_eq; rcases this with h | h <;> simp [h]
  have hx : x.val < 2 ^ UScalarTy.Usize.numBits := x.hBounds
  have hpow : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hbits
  have h1 : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by
    change (UScalar.cast .U64 x).bv.toNat = _
    rw [UScalar.cast_bv_eq .U64 x, BitVec.toNat_setWidth]; rfl
  rw [h1]; exact Nat.mod_eq_of_lt (by omega)

private theorem u32_cast_u8_toUInt8 (x : Std.U32) :
    u8ToUInt8 (UScalar.cast .U8 x) = (u32ToUInt32 x).toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq
  show (UScalar.cast .U8 x).bv = x.bv.setWidth 8
  exact UScalar.cast_bv_eq .U8 x

private theorem max_u32_spec {a b c : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_image.max_u32 a b = ok c) :
    c.val = max a.val b.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_image.max_u32 at h
  by_cases hge : a >= b
  · simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
    have hge' : b.val ≤ a.val := hge; omega
  · simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
    have hlt' : ¬(b.val ≤ a.val) := hge; omega

private theorem regions_disjoint_spec {lo1 hi1 lo2 hi2 : Std.U64} {b : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_image.regions_disjoint lo1 hi1 lo2 hi2 = ok b) :
    b = regionsDisjoint lo1.val hi1.val lo2.val hi2.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_image.regions_disjoint at h
  unfold regionsDisjoint
  by_cases h1 : lo1 = hi1
  · simp only [h1, ↓reduceIte, ok.injEq] at h; subst h
    have h1' : lo1.val = hi1.val := congrArg UScalar.val h1
    simp [h1']
  · simp only [h1, ↓reduceIte] at h
    have h1' : lo1.val ≠ hi1.val := fun he => h1 (UScalar.eq_of_val_eq he)
    by_cases h2 : lo2 = hi2
    · simp only [h2, ↓reduceIte, ok.injEq] at h; subst h
      have h2' : lo2.val = hi2.val := congrArg UScalar.val h2
      simp [h2']
    · simp only [h2, ↓reduceIte] at h
      have h2' : lo2.val ≠ hi2.val := fun he => h2 (UScalar.eq_of_val_eq he)
      by_cases h3 : hi1 <= lo2
      · simp only [h3, ↓reduceIte, ok.injEq] at h; subst h
        have h3' : hi1.val ≤ lo2.val := h3
        simp [h3']
      · simp only [h3, ↓reduceIte, ok.injEq] at h; subst h
        have h3' : ¬(hi1.val ≤ lo2.val) := h3
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, uscalar_le_iff]
        omega

/-! ## 3. Argument Word Counting Refinement -/

private theorem count_arg_words_at_spec (value_types : Slice magnetite_ir_v2.IntTy)
    (params : Slice Std.U32) :
    ∀ (n : Nat) (i : Std.Usize) (o : Option Std.U32),
      params.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_image.count_arg_words_at value_types params i = ok o →
      o.map (·.val) = countArgWords (value_types.val.map liftIntTy) ((u32sToNatList params.val).drop i.val)
  | 0, i, o, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_image.count_arg_words_at] at h
      have hge : i >= Slice.len params := by
        show (Slice.len params).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      have hlen : (u32sToNatList params.val).length ≤ i.val := by simp [u32sToNatList]; omega
      rw [List.drop_of_length_le hlen]; rfl
  | n + 1, i, o, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_image.count_arg_words_at] at h
      have hlt : ¬(i >= Slice.len params) := by
        show ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i2, hi2, h⟩
      have ⟨_, hgi2⟩ := slice_index_ok hi2
      simp only [lift, bind_ok] at h
      have hpVal : (UScalar.cast .Usize i2).val = i2.val := u32_cast_usize_val i2
      have hdrop : (u32sToNatList params.val).drop i.val =
          i2.val :: (u32sToNatList params.val).drop (i.val + 1) := by
        apply list_drop_cons
        rw [u32sToNatList, List.getElem?_map, hgi2]; rfl
      rw [hdrop, countArgWords]
      by_cases hpge : UScalar.cast .Usize i2 >= Slice.len value_types
      · simp only [hpge, ↓reduceIte, ok.injEq] at h; subst h
        have hpge' : value_types.val.length ≤ i2.val := by
          have : (Slice.len value_types).val ≤ (UScalar.cast .Usize i2).val := hpge
          rw [slice_len_val, hpVal] at this; exact this
        have hnone : (value_types.val.map liftIntTy)[i2.val]? = none :=
          List.getElem?_eq_none (by simp; omega)
        simp [hnone]
      · simp only [hpge, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨it, hit, h⟩
        have ⟨_, hgit⟩ := slice_index_ok hit
        rw [hpVal] at hgit
        have htyGet : (value_types.val.map liftIntTy)[i2.val]? = some (liftIntTy it) := by
          rw [List.getElem?_map, hgit]; rfl
        rw [htyGet]
        rw [intTy_is_64_spec it, bind_ok] at h
        rcases ok_bind_elim h with ⟨w, hw, h⟩
        have hwVal : w.val = if (liftIntTy it).is64 then 2 else 1 := by
          cases h64 : (liftIntTy it).is64 <;> simp [h64] at hw <;> subst hw <;> rfl
        rcases ok_bind_elim h with ⟨i4, hi4, h⟩
        have hi4v := uscalar_add_ok hi4
        have h1u : (1#usize).val = 1 := rfl
        rw [h1u] at hi4v
        rcases ok_bind_elim h with ⟨oRest, hoRest, h⟩
        have ih := count_arg_words_at_spec value_types params n i4 oRest (by omega) hoRest
        rw [hi4v] at ih
        rw [← ih]
        cases oRest with
        | none =>
            simp only [ok.injEq] at h; subst h; rfl
        | some rest =>
            simp only [Option.map_some]
            by_cases hgt : rest > 8#u32
            · simp only [hgt, ↓reduceIte, ok.injEq] at h; subst h
              have hgt' : rest.val > 8 := hgt
              simp [hgt']
            · simp only [hgt, ↓reduceIte] at h
              have hle' : ¬(rest.val > 8) := hgt
              rcases ok_bind_elim h with ⟨i5, hi5, h⟩
              simp only [ok.injEq] at h; subst h
              have hi5v := uscalar_add_ok hi5
              simp only [hle', ↓reduceIte, Option.map_some, Option.some.injEq]
              rw [hi5v, hwVal]

private theorem func_entry_arg_words_spec (orig : magnetite_ir_v2.ModuleV2) (fi : Std.Usize)
    {o : Option Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_image.func_entry_arg_words orig fi = ok o) :
    o.map (·.val) = funcEntryArgWords (liftModuleV2 orig) fi.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_image.func_entry_arg_words at h
  unfold funcEntryArgWords liftModuleV2
  by_cases hge : fi >= alloc.vec.Vec.len orig.functions
  · simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
    have hge' : orig.functions.val.length ≤ fi.val := by
      have : (alloc.vec.Vec.len orig.functions).val ≤ fi.val := hge
      rw [vec_len_val] at this; exact this
    rw [List.getElem?_eq_none (by simp; omega)]; rfl
  · simp only [hge, ↓reduceIte] at h
    rcases ok_bind_elim h with ⟨f, hf, h⟩
    have ⟨_, hgf⟩ := vec_index_ok hf
    have hfGet : (orig.functions.val.map liftFunctionV2)[fi.val]? = some (liftFunctionV2 f) := by
      rw [List.getElem?_map, hgf]; rfl
    rw [hfGet]
    rcases ok_bind_elim h with ⟨bEmpty, hbEmpty, h⟩
    have hbEq : bEmpty = f.blocks.val.isEmpty := by
      unfold alloc.vec.Vec.is_empty at hbEmpty
      simp only [ok.injEq] at hbEmpty; subst hbEmpty
      cases hbv : f.blocks.val <;> simp [alloc.vec.Vec.length, hbv]
    rw [hbEq] at h
    cases hbe : f.blocks.val.isEmpty with
    | true =>
        simp only [hbe, ↓reduceIte, ok.injEq] at h; subst h
        have hnil : f.blocks.val = [] := by cases hbv : f.blocks.val <;> simp [hbv] at hbe; rfl
        simp [liftFunctionV2, hnil]
    | false =>
        simp only [hbe, Bool.false_eq_true, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨bv, hbv, h⟩
        have ⟨_, hgbv⟩ := vec_index_ok hbv
        have h0u : (0#usize).val = 0 := rfl
        rw [h0u] at hgbv
        have hb0Get : (liftFunctionV2 f).blocks[0]? = some (liftBlockV2 bv) := by
          simp only [liftFunctionV2, List.getElem?_map, hgbv]; rfl
        dsimp only; rw [hb0Get]
        simp only [vec_deref_eq] at h
        have hspec := count_arg_words_at_spec f.value_types.slice bv.params.slice
          bv.params.val.length 0#usize o (by simp) h
        simpa [liftFunctionV2, liftBlockV2] using hspec

/-! ## 4. Static Acyclic Peak-Stack Refinement -/

private theorem maxOptionNat_append (f : Nat → Option Nat) :
    ∀ (xs ys : List Nat),
      maxOptionNat f (xs ++ ys) =
        match maxOptionNat f xs, maxOptionNat f ys with
        | some a, some b => some (max a b)
        | _, _ => none
  | [], ys => by
      simp only [List.nil_append, maxOptionNat]
      cases maxOptionNat f ys with
      | none => rfl
      | some b => simp
  | x :: xs, ys => by
      simp only [List.cons_append, maxOptionNat, maxOptionNat_append f xs ys]
      cases f x with
      | none => rfl
      | some d1 =>
          cases maxOptionNat f xs with
          | none => rfl
          | some a =>
              cases maxOptionNat f ys with
              | none => rfl
              | some b =>
                  simp only [Option.some.injEq]
                  omega

private def instrDirectCallee : InstrV2 → Option Nat
  | .call _ callee _ => some callee
  | _ => none

private theorem static_peak_stack_aux_spec (orig : magnetite_ir_v2.ModuleV2) (plan : RPlan)
    (hFLen : plan.funcs.val.length = orig.functions.val.length) :
    ∀ (limitNat : Nat) (limit fi : Std.Usize) (p : Std.U32),
      limit.val = limitNat →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_image.static_peak_stack_aux orig plan limit fi = ok (some p) →
      staticPeakStackAux (bootPlanFrameWeight (liftRv32iPlan plan)) (liftModuleV2 orig) limitNat fi.val = some p.val
  | 0, limit, fi, p, hlim, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_image.static_peak_stack_aux] at h
      have h0 : limit = 0#usize := UScalar.eq_of_val_eq hlim
      simp [h0] at h
  | limitNat + 1, limit, fi, p, hlim, h => by
      have ihStack : ∀ (lim' fi' : Std.Usize) (p' : Std.U32),
          lim'.val = limitNat →
          magnetite_ir_v2.magnetite_v2_validator.rv32i_image.static_peak_stack_aux orig plan lim' fi' = ok (some p') →
          staticPeakStackAux (bootPlanFrameWeight (liftRv32iPlan plan)) (liftModuleV2 orig) limitNat fi'.val = some p'.val :=
        fun lim' fi' p' hl' hp' => static_peak_stack_aux_spec orig plan hFLen limitNat lim' fi' p' hl' hp'
      have ihInstrs : ∀ (lim' : Std.Usize) (instrs : Slice magnetite_ir_v2.InstrV2)
          (k : Nat) (i : Std.Usize) (r : Std.U32),
          lim'.val = limitNat →
          instrs.val.length - i.val = k →
          magnetite_ir_v2.magnetite_v2_validator.rv32i_image.static_peak_instrs_at orig plan lim' instrs i = ok (some r) →
          maxOptionNat (staticPeakStackAux (bootPlanFrameWeight (liftRv32iPlan plan)) (liftModuleV2 orig) limitNat)
            (((instrs.val.map liftInstrV2).drop i.val).filterMap instrDirectCallee) = some r.val := by
        intro lim' instrs k
        induction k with
        | zero =>
            intro i r _ hk hi
            rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_image.static_peak_instrs_at] at hi
            have hge : i >= Slice.len instrs := by
              show (Slice.len instrs).val ≤ i.val; rw [slice_len_val]; omega
            simp only [hge, ↓reduceIte, ok.injEq, Option.some.injEq] at hi; subst hi
            have hlen : (instrs.val.map liftInstrV2).length ≤ i.val := by simp; omega
            rw [List.drop_of_length_le hlen]; rfl
        | succ k' ihk =>
            intro i r hl' hk hi
            rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_image.static_peak_instrs_at] at hi
            have hlt : ¬(i >= Slice.len instrs) := by
              show ¬((Slice.len instrs).val ≤ i.val); rw [slice_len_val]; omega
            simp only [hlt, ↓reduceIte] at hi
            rcases ok_bind_elim hi with ⟨i2, hi2, hi⟩
            have hi2v := uscalar_add_ok hi2
            have h1u : (1#usize).val = 1 := rfl
            rw [h1u] at hi2v
            rcases ok_bind_elim hi with ⟨oRest, hoRest, hi⟩
            cases oRest with
            | none => simp at hi
            | some rest_max =>
                have ihR := ihk i2 rest_max hl' (by omega) hoRest
                rw [hi2v] at ihR
                rcases ok_bind_elim hi with ⟨iv, hiv, hi⟩
                have ⟨_, hgiv⟩ := slice_index_ok hiv
                have hdrop : (instrs.val.map liftInstrV2).drop i.val =
                    liftInstrV2 iv :: (instrs.val.map liftInstrV2).drop (i.val + 1) := by
                  apply list_drop_cons; rw [List.getElem?_map, hgiv]; rfl
                rw [hdrop]
                cases iv with
                | Call dst callee args =>
                    simp only [lift, bind_ok] at hi
                    rcases ok_bind_elim hi with ⟨oCallee, hoCallee, hi⟩
                    cases oCallee with
                    | none => simp at hi
                    | some c_peak =>
                        rcases ok_bind_elim hi with ⟨m4, hm4, hi⟩
                        simp only [ok.injEq, Option.some.injEq] at hi; subst hi
                        have hm4v := max_u32_spec hm4
                        have hC := ihStack lim' (UScalar.cast .Usize callee) c_peak hl' hoCallee
                        rw [u32_cast_usize_val] at hC
                        simp only [liftInstrV2, List.filterMap_cons, instrDirectCallee,
                          maxOptionNat, hC, ihR, hm4v]
                | Const _ _ _ | Copy _ _ | Binary _ _ _ _ _ | Cast _ _ _ _ _ | Load _ _ _ _ _ | Store _ _ _ =>
                    simp only [ok.injEq, Option.some.injEq] at hi; subst hi
                    simpa [liftInstrV2, List.filterMap_cons, instrDirectCallee] using ihR
      have ihBlocks : ∀ (lim' : Std.Usize) (blocks : Slice magnetite_ir_v2.BlockV2)
          (k : Nat) (bi : Std.Usize) (r : Std.U32),
          lim'.val = limitNat →
          blocks.val.length - bi.val = k →
          magnetite_ir_v2.magnetite_v2_validator.rv32i_image.static_peak_blocks_at orig plan lim' blocks bi = ok (some r) →
          maxOptionNat (staticPeakStackAux (bootPlanFrameWeight (liftRv32iPlan plan)) (liftModuleV2 orig) limitNat)
            (((blocks.val.map liftBlockV2).drop bi.val).flatMap blockDirectCallees) = some r.val := by
        intro lim' blocks k
        induction k with
        | zero =>
            intro bi r _ hk hb
            rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_image.static_peak_blocks_at] at hb
            have hge : bi >= Slice.len blocks := by
              show (Slice.len blocks).val ≤ bi.val; rw [slice_len_val]; omega
            simp only [hge, ↓reduceIte, ok.injEq, Option.some.injEq] at hb; subst hb
            have hlen : (blocks.val.map liftBlockV2).length ≤ bi.val := by simp; omega
            rw [List.drop_of_length_le hlen]; rfl
        | succ k' ihk =>
            intro bi r hl' hk hb
            rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_image.static_peak_blocks_at] at hb
            have hlt : ¬(bi >= Slice.len blocks) := by
              show ¬((Slice.len blocks).val ≤ bi.val); rw [slice_len_val]; omega
            simp only [hlt, ↓reduceIte] at hb
            rcases ok_bind_elim hb with ⟨bv, hbv, hb⟩
            have ⟨_, hgbv⟩ := slice_index_ok hbv
            simp only [vec_deref_eq] at hb
            rcases ok_bind_elim hb with ⟨oB, hoB, hb⟩
            cases oB with
            | none => simp at hb
            | some b_max =>
                rcases ok_bind_elim hb with ⟨bi1, hbi1, hb⟩
                have hbi1v := uscalar_add_ok hbi1
                have h1u : (1#usize).val = 1 := rfl
                rw [h1u] at hbi1v
                rcases ok_bind_elim hb with ⟨oRest, hoRest, hb⟩
                cases oRest with
                | none => simp at hb
                | some rest_max =>
                    rcases ok_bind_elim hb with ⟨m2, hm2, hb⟩
                    simp only [ok.injEq, Option.some.injEq] at hb; subst hb
                    have hm2v := max_u32_spec hm2
                    have hB := ihInstrs lim' bv.instrs.slice bv.instrs.val.length 0#usize b_max hl' (by simp) hoB
                    have hR := ihk bi1 rest_max hl' (by omega) hoRest
                    rw [hbi1v] at hR
                    have hdrop : (blocks.val.map liftBlockV2).drop bi.val =
                        liftBlockV2 bv :: (blocks.val.map liftBlockV2).drop (bi.val + 1) := by
                      apply list_drop_cons; rw [List.getElem?_map, hgbv]; rfl
                    rw [hdrop, List.flatMap_cons, maxOptionNat_append]
                    have hBC : maxOptionNat
                        (staticPeakStackAux (bootPlanFrameWeight (liftRv32iPlan plan)) (liftModuleV2 orig) limitNat)
                        (blockDirectCallees (liftBlockV2 bv)) = some b_max.val := by
                      have h0u : (0#usize).val = 0 := rfl
                      rw [h0u, List.drop_zero] at hB
                      exact hB
                    rw [hBC, hR, hm2v]
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_image.static_peak_stack_aux] at h
      have hnz : ¬(limit = 0#usize) := by
        intro he
        have h0u : (0#usize).val = 0 := rfl
        have := congrArg UScalar.val he; rw [h0u] at this; omega
      simp only [hnz, ↓reduceIte] at h
      by_cases hfi1 : fi >= alloc.vec.Vec.len orig.functions
      · simp [hfi1] at h
      · simp only [hfi1, ↓reduceIte] at h
        by_cases hfi2 : fi >= alloc.vec.Vec.len plan.funcs
        · simp [hfi2] at h
        · simp only [hfi2, ↓reduceIte] at h
          rcases ok_bind_elim h with ⟨f, hf, h⟩
          rcases ok_bind_elim h with ⟨rifp, hrifp, h⟩
          have ⟨_, hgf⟩ := vec_index_ok hf
          have ⟨_, hgrifp⟩ := vec_index_ok hrifp
          rcases ok_bind_elim h with ⟨lim1, hlim1, h⟩
          have ⟨_, hlim1v⟩ := uscalar_sub_ok hlim1
          have h1u : (1#usize).val = 1 := rfl
          rw [h1u] at hlim1v
          simp only [vec_deref_eq] at h
          rcases ok_bind_elim h with ⟨oSub, hoSub, h⟩
          cases oSub with
          | none => simp at h
          | some sub =>
              rcases ok_bind_elim h with ⟨i3, _, h⟩
              by_cases hgt : sub > i3
              · simp [hgt] at h
              · simp only [hgt, ↓reduceIte] at h
                rcases ok_bind_elim h with ⟨i4, hi4, h⟩
                simp only [ok.injEq, Option.some.injEq] at h; subst h
                have hi4v := uscalar_add_ok hi4
                have h0u : (0#usize).val = 0 := rfl
                have hSub := ihBlocks lim1 f.blocks.slice f.blocks.val.length 0#usize sub
                  (by omega) (by rw [h0u]; simp) hoSub
                have hfGet : (liftModuleV2 orig).functions[fi.val]? = some (liftFunctionV2 f) := by
                  simp only [liftModuleV2, List.getElem?_map, hgf, Option.map_some]
                simp only [staticPeakStackAux, hfGet]
                have hSub' : maxOptionNat
                    (staticPeakStackAux (bootPlanFrameWeight (liftRv32iPlan plan)) (liftModuleV2 orig) limitNat)
                    (funcDirectCallees (liftFunctionV2 f)) = some sub.val := by
                  rw [h0u, List.drop_zero] at hSub
                  simpa [funcDirectCallees, liftFunctionV2] using hSub
                rw [hSub']
                have hW : bootPlanFrameWeight (liftRv32iPlan plan) fi.val = rifp.frame_bytes.val := by
                  unfold bootPlanFrameWeight liftRv32iPlan
                  rw [List.getElem?_map, hgrifp]; rfl
                rw [hW, hi4v]

private theorem static_peak_stack_v2_spec (orig : magnetite_ir_v2.ModuleV2) (plan : RPlan)
    (fi : Std.Usize) (p : Std.U32)
    (hFLen : plan.funcs.val.length = orig.functions.val.length)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_image.static_peak_stack_v2 orig plan fi = ok (some p)) :
    staticPeakStack (bootPlanFrameWeight (liftRv32iPlan plan)) (liftModuleV2 orig) fi.val = some p.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_image.static_peak_stack_v2 at h
  have h1 := static_peak_stack_aux_spec orig plan hFLen orig.functions.val.length
    (alloc.vec.Vec.len orig.functions) fi p (vec_len_val _) h
  simpa [staticPeakStack, liftModuleV2] using h1

/-! ## 5. Startup Stub Byte-Emission Refinement -/

private theorem emit_word_le_spec {out out' : alloc.vec.Vec Std.U8} {w : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_image.emit_word_le out w = ok out') :
    bytesToList out'.val = bytesToList out.val ++ wordToBytesLE (u32ToUInt32 w) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_image.emit_word_le at h
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨out1, hout1, h⟩
  rcases ok_bind_elim h with ⟨i2, hi2, h⟩
  rcases ok_bind_elim h with ⟨out2, hout2, h⟩
  rcases ok_bind_elim h with ⟨i5, hi5, h⟩
  rcases ok_bind_elim h with ⟨out3, hout3, h⟩
  rcases ok_bind_elim h with ⟨i8, hi8, h⟩
  have ho1 := vec_push_ok hout1
  have ho2 := vec_push_ok hout2
  have ho3 := vec_push_ok hout3
  have ho4 := vec_push_ok h
  have hsh8 := (u32_shr_i32_elim hi2).2.2
  have hsh16 := (u32_shr_i32_elim hi5).2.2
  have hsh24 := (u32_shr_i32_elim hi8).2.2
  have h255 : u32ToUInt32 255#u32 = 0xFF := rfl
  have hb0 : u8ToUInt8 (UScalar.cast .U8 (w &&& 255#u32)) = (u32ToUInt32 w &&& 0xFF).toUInt8 := by
    rw [u32_cast_u8_toUInt8, u32ToUInt32_and, h255]
  have hb1 : u8ToUInt8 (UScalar.cast .U8 (i2 &&& 255#u32)) = ((u32ToUInt32 w >>> 8) &&& 0xFF).toUInt8 := by
    rw [u32_cast_u8_toUInt8, u32ToUInt32_and, hsh8, h255]; rfl
  have hb2 : u8ToUInt8 (UScalar.cast .U8 (i5 &&& 255#u32)) = ((u32ToUInt32 w >>> 16) &&& 0xFF).toUInt8 := by
    rw [u32_cast_u8_toUInt8, u32ToUInt32_and, hsh16, h255]; rfl
  have hb3 : u8ToUInt8 (UScalar.cast .U8 (i8 &&& 255#u32)) = ((u32ToUInt32 w >>> 24) &&& 0xFF).toUInt8 := by
    rw [u32_cast_u8_toUInt8, u32ToUInt32_and, hsh24, h255]; rfl
  simp only [bytesToList, ho4, ho3, ho2, ho1, List.map_append, List.map_cons, List.map_nil,
    hb0, hb1, hb2, hb3, wordToBytesLE, List.append_assoc, List.cons_append, List.nil_append]

private theorem emit_instr_bytes_spec {out out' : alloc.vec.Vec Std.U8} {ins : RInstr}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_image.emit_instr_bytes out ins = ok out') :
    bytesToList out'.val = bytesToList out.val ++ wordToBytesLE (encodeInstr (liftRv32iInstr ins)) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_image.emit_instr_bytes at h
  rcases ok_bind_elim h with ⟨w, hw, h⟩
  rw [emit_word_le_spec h, encode_instr_spec ins hw]

private theorem emit_const32_spec {out out' : alloc.vec.Vec Std.U8} {rd : Std.U8} {val : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_image.emit_const32 out rd val = ok out') :
    bytesToList out'.val = bytesToList out.val ++ encodeProgram (emitConst32Instrs rd.val (u32ToUInt32 val)) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_image.emit_const32 at h
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨out1, hout1, h⟩
  rw [emit_instr_bytes_spec h, emit_instr_bytes_spec hout1]
  have hlo : u32ToUInt32 (val &&& 4095#u32) = u32ToUInt32 val &&& 0xFFF := by
    rw [u32ToUInt32_and]; rfl
  have hhi : u32ToUInt32 (core.num.U32.wrapping_add val 2048#u32 &&& 4294963200#u32) =
      (u32ToUInt32 val + 0x800) &&& (0xFFFFF000 : UInt32) := by
    rw [u32ToUInt32_and, u32ToUInt32_wrapping_add]; rfl
  simp only [liftRv32iInstr, hlo, hhi, emitConst32Instrs, encodeProgram, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem emit_load_args_at_spec (start_reg : Std.U8) (arg_words : Std.U32) :
    ∀ (n : Nat) (k : Std.U32) (out out' : alloc.vec.Vec Std.U8),
      arg_words.val - k.val = n →
      arg_words.val ≤ 8 →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_image.emit_load_args_at out start_reg k arg_words = ok out' →
      bytesToList out'.val = bytesToList out.val ++ encodeProgram (emitLoadArgsInstrs start_reg.val k.val n)
  | 0, k, out, out', hn, _, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_image.emit_load_args_at] at h
      have hge : ¬(k < arg_words) := by show ¬(k.val < arg_words.val); omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      simp [emitLoadArgsInstrs, encodeProgram]
  | n + 1, k, out, out', hn, hargLe, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_image.emit_load_args_at] at h
      have hlt : k < arg_words := by show k.val < arg_words.val; omega
      simp only [hlt, ↓reduceIte, lift, bind_ok] at h
      rcases ok_bind_elim h with ⟨i1, hi1, h⟩
      rcases ok_bind_elim h with ⟨i2, hi2, h⟩
      rcases ok_bind_elim h with ⟨out1, hout1, h⟩
      rcases ok_bind_elim h with ⟨i3, hi3, h⟩
      have hi1v := uscalar_add_ok hi1
      have hi2v := uscalar_mul_ok hi2
      have hi3v := uscalar_add_ok hi3
      have hku8 : (UScalar.cast .U8 k).val = k.val := u32_cast_u8_val (by omega)
      have h4u : (4#u32).val = 4 := rfl
      have h1u : (1#u32).val = 1 := rfl
      rw [hku8] at hi1v
      rw [h4u] at hi2v
      rw [h1u] at hi3v
      have hi2Eq : u32ToUInt32 i2 = UInt32.ofNat (k.val * 4) := by
        rw [← u32_ofNat_eq i2, hi2v]
      have ht0 : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_T0.val = Magnetite.Rv32i.regT0 := by
        unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_T0; rfl
      have ih := emit_load_args_at_spec start_reg arg_words n i3 out1 out' (by omega) hargLe h
      rw [ih, emit_instr_bytes_spec hout1, hi3v]
      simp only [liftRv32iInstr, hi1v, ht0, hi2Eq, emitLoadArgsInstrs, encodeProgram,
        List.flatMap_cons, List.append_assoc]

private theorem append_bytes_at_spec (src : Slice Std.U8) :
    ∀ (n : Nat) (i : Std.Usize) (out out' : alloc.vec.Vec Std.U8),
      src.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_image.append_bytes_at out src i = ok out' →
      bytesToList out'.val = bytesToList out.val ++ (bytesToList src.val).drop i.val
  | 0, i, out, out', hn, h => by
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_image.append_bytes_at
        magnetite_ir_v2.magnetite_v2_validator.rv32i_image.append_bytes_at_loop at h
      rw [loop] at h
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_image.append_bytes_at_loop.body at h
      have hge : ¬(i < Slice.len src) := by
        show ¬(i.val < (Slice.len src).val); rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, bind_ok, ok.injEq] at h; subst h
      have hlen : (bytesToList src.val).length ≤ i.val := by simp [bytesToList]; omega
      rw [List.drop_of_length_le hlen, List.append_nil]
  | n + 1, i, out, out', hn, h => by
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_image.append_bytes_at
        magnetite_ir_v2.magnetite_v2_validator.rv32i_image.append_bytes_at_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_image.append_bytes_at_loop.body at hcf
      have hlt : i < Slice.len src := by
        show i.val < (Slice.len src).val; rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨i2, hi2, hcf⟩
      rcases ok_bind_elim hcf with ⟨out1, hout1, hcf⟩
      rcases ok_bind_elim hcf with ⟨i3, hi3, hcf⟩
      simp only [ok.injEq] at hcf; subst hcf
      dsimp only at hloop
      have ⟨_, hgi2⟩ := slice_index_ok hi2
      have ho1 := vec_push_ok hout1
      have hi3v := uscalar_add_ok hi3
      have h1u : (1#usize).val = 1 := rfl
      rw [h1u] at hi3v
      have ih := append_bytes_at_spec src n i3 out1 out' (by omega) hloop
      rw [ih, hi3v]
      have hdrop : (bytesToList src.val).drop i.val =
          u8ToUInt8 i2 :: (bytesToList src.val).drop (i.val + 1) := by
        apply list_drop_cons; rw [bytesToList, List.getElem?_map, hgi2]; rfl
      rw [hdrop]
      simp only [bytesToList, ho1, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append]

private theorem boot_setup_instr_count_spec {has_mem : Bool} {arg_words res : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_image.boot_setup_instr_count has_mem arg_words = ok res) :
    res.val = bootSetupInstrCount has_mem arg_words.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_image.boot_setup_instr_count at h
  unfold bootSetupInstrCount
  rcases ok_bind_elim h with ⟨arg_instrs, harg, h⟩
  rcases ok_bind_elim h with ⟨mem_instrs, hmem, h⟩
  rcases ok_bind_elim h with ⟨i, hi, h⟩
  have hiv := uscalar_add_ok hi
  have hrv := uscalar_add_ok h
  have h2u : (2#u32).val = 2 := rfl
  have haVal : arg_instrs.val = if arg_words.val > 0 then 2 + arg_words.val else 0 := by
    by_cases hgt : arg_words > 0#u32
    · simp only [hgt, ↓reduceIte] at harg
      have hav := uscalar_add_ok harg
      have hgt' : arg_words.val > 0 := hgt
      simp [hgt', hav, h2u]
    · simp only [hgt, ↓reduceIte, ok.injEq] at harg; subst harg
      have hle' : ¬(arg_words.val > 0) := hgt
      simp [hle']
  have hmVal : mem_instrs.val = if has_mem then 2 else 0 := by
    cases has_mem <;> simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hmem <;>
      subst hmem <;> rfl
  rw [hrv, hiv, h2u, haVal, hmVal]

private theorem emit_boot_stub_bytes_spec (cfg : RBootConfig) (entry_idx : Std.U32)
    (has_mem : Bool) (arg_words : Std.U32) {out : alloc.vec.Vec Std.U8}
    (hArgLe : arg_words.val ≤ 8)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_image.emit_boot_stub_bytes
      cfg entry_idx has_mem arg_words = ok out) :
    bytesToList out.val =
      emitBootStubBytes (liftBootImageConfig cfg) entry_idx.val has_mem arg_words.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_image.emit_boot_stub_bytes at h
  rcases ok_bind_elim h with ⟨out0, hout0, h⟩
  rcases ok_bind_elim h with ⟨out1, hout1, h⟩
  rcases ok_bind_elim h with ⟨out2, hout2, h⟩
  rcases ok_bind_elim h with ⟨i, hi, h⟩
  rcases ok_bind_elim h with ⟨rel_bytes, hrel, h⟩
  rcases ok_bind_elim h with ⟨out3, hout3, h⟩
  have hiv := uscalar_add_ok hi
  have hrelv := uscalar_mul_ok hrel
  have h2u : (2#u32).val = 2 := rfl
  have h4u : (4#u32).val = 4 := rfl
  rw [h2u] at hiv; rw [h4u, hiv] at hrelv
  have hrelEq : u32ToUInt32 rel_bytes = UInt32.ofNat ((2 + entry_idx.val) * 4) := by
    rw [← u32_ofNat_eq rel_bytes, hrelv]
  have hNew : bytesToList (alloc.vec.Vec.new Std.U8).val = [] := rfl
  have hspR : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP.val = Magnetite.Rv32i.regSp := by
    unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP; rfl
  have hSp : bytesToList out0.val =
      encodeProgram (emitConst32Instrs Magnetite.Rv32i.regSp (liftBootImageConfig cfg).stackTop) := by
    rw [emit_const32_spec hout0, hNew, List.nil_append, hspR]; rfl
  have hOut1 : bytesToList out1.val = bytesToList out0.val ++
      encodeProgram (if arg_words.val > 0 then
        emitConst32Instrs Magnetite.Rv32i.regT0 (liftBootImageConfig cfg).argsBase ++
          emitLoadArgsInstrs (if has_mem then Magnetite.Rv32i.regA1 else Magnetite.Rv32i.regA0) 0 arg_words.val
        else []) := by
    by_cases hgt : arg_words > 0#u32
    · have hgt' : arg_words.val > 0 := hgt
      simp only [hgt, ↓reduceIte] at hout1
      simp only [hgt', ↓reduceIte]
      rcases ok_bind_elim hout1 with ⟨outA, houtA, hout1⟩
      rcases ok_bind_elim hout1 with ⟨start_reg, hsr, hout1⟩
      have hsrEq : start_reg.val = if has_mem then Magnetite.Rv32i.regA1 else Magnetite.Rv32i.regA0 := by
        cases has_mem
        · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hsr; subst hsr
          unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0; rfl
        · simp only [↓reduceIte, ok.injEq] at hsr; subst hsr
          unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A1; rfl
      have hld := emit_load_args_at_spec start_reg arg_words arg_words.val 0#u32 outA out1
        (by simp) hArgLe hout1
      rw [hld, emit_const32_spec houtA, hsrEq]
      have ht0 : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_T0.val = Magnetite.Rv32i.regT0 := by
        unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_T0; rfl
      rw [ht0]
      simp only [liftBootImageConfig, encodeProgram, List.flatMap_append, List.append_assoc]; rfl
    · have hle' : ¬(arg_words.val > 0) := hgt
      simp only [hgt, ↓reduceIte, ok.injEq] at hout1; subst hout1
      simp [hle', encodeProgram]
  have hOut2 : bytesToList out2.val = bytesToList out1.val ++
      encodeProgram (if has_mem then emitConst32Instrs Magnetite.Rv32i.regA0 (liftBootImageConfig cfg).memBase else []) := by
    cases has_mem with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hout2; subst hout2
        simp [encodeProgram]
    | true =>
        simp only [↓reduceIte] at hout2
        rw [emit_const32_spec hout2]
        have ha0 : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0.val = Magnetite.Rv32i.regA0 := by
          unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0; rfl
        rw [ha0]; rfl
  have hra : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_RA.val = Magnetite.Rv32i.regRa := by
    unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_RA; rfl
  have hzr : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO.val = Magnetite.Rv32i.regZero := by
    unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO; rfl
  have h0u : u32ToUInt32 0#u32 = 0 := rfl
  rw [emit_instr_bytes_spec h, emit_instr_bytes_spec hout3, hOut2, hOut1, hSp]
  unfold emitBootStubBytes emitBootStubInstrs
  simp only [liftRv32iInstr, hra, hzr, hrelEq, h0u, encodeProgram, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-! ## 6. Top-Level Aeneas Refinement Theorem -/

/--
**Implementation Refinement of Rust `build_rv32i_v2_boot_image`.**

Whenever the Charon+Aeneas-extracted Rust boot image builder
`magnetite_v2_validator::rv32i_image::build_rv32i_v2_boot_image` returns `ok (some rustImg)`,
the pure Lean specification `buildRv32iV2BootImage` succeeds on the lifted inputs and produces
the exact lifted `BootImage` (`liftBootImage rustImg`).
-/
theorem build_rv32i_v2_boot_image_refines
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8)
    (cfg : RBootConfig) (rustImg : RBootImage)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_image.build_rv32i_v2_boot_image
      orig opt cert plan codeBytes cfg = ok (some rustImg)) :
    buildRv32iV2BootImage (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert)
      (liftRv32iPlan plan) (bytesToList codeBytes.val) (liftBootImageConfig cfg) =
      some (liftBootImage rustImg) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_image.build_rv32i_v2_boot_image at h
  rcases ok_bind_elim h with ⟨bPipe, hbPipe, h⟩
  cases bPipe with
  | false => simp at h
  | true =>
      simp only [↓reduceIte, lift, bind_ok] at h
      have ⟨hIr, hRv⟩ := validate_v2_pipeline_refines orig opt cert plan codeBytes hbPipe
      have hOrigOptLen : orig.functions.val.length = opt.functions.val.length := by
        unfold validateIrOpt at hIr
        simp only [Bool.and_eq_true, beq_iff_eq, liftModuleV2, List.length_map] at hIr
        exact hIr.1.1.2
      have hPlanOptLen : plan.funcs.val.length = opt.functions.val.length := by
        unfold validateRv32iV2 at hRv
        cases hvo : validateModuleV2 (liftModuleV2 opt) with
        | false => simp [hvo] at hRv
        | true =>
            simp only [hvo, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRv
            by_cases hne : ((liftRv32iPlan plan).funcs.length != (liftModuleV2 opt).functions.length) = true
            · simp [hne] at hRv
            · simp only [bne_iff_ne, ne_eq, Decidable.not_not, liftRv32iPlan, liftModuleV2,
                List.length_map] at hne
              exact hne
      have hPlanOrigLen : plan.funcs.val.length = orig.functions.val.length := by omega
      let fi := UScalar.cast .Usize orig.entry_func
      have hfiVal : fi.val = orig.entry_func.val := u32_cast_usize_val orig.entry_func
      by_cases hfi1 : fi >= alloc.vec.Vec.len orig.functions
      · simp [fi, hfi1] at h
      · simp only [fi, hfi1, ↓reduceIte] at h
        by_cases hfi2 : fi >= alloc.vec.Vec.len plan.funcs
        · simp [fi, hfi2] at h
        · simp only [fi, hfi2, ↓reduceIte] at h
          have hfiLtOrig : orig.entry_func.val < orig.functions.val.length := by
            have : ¬((alloc.vec.Vec.len orig.functions).val ≤ fi.val) := hfi1
            rw [vec_len_val, hfiVal] at this; omega
          rcases ok_bind_elim h with ⟨rifp, hrifp, h⟩
          have ⟨_, hgrifp⟩ := vec_index_ok hrifp
          rw [hfiVal] at hgrifp
          rcases ok_bind_elim h with ⟨i3, hi3, h⟩
          have hi3v := uscalar_mul_ok hi3
          have h4u64 : (4#u64).val = 4 := rfl
          rw [h4u64, u32_cast_u64_val] at hi3v
          have hcbLenV : (UScalar.cast .U64 (Slice.len codeBytes)).val = codeBytes.val.length := by
            rw [usize_cast_u64_val, slice_len_val]
          by_cases hentOob : i3 >= UScalar.cast .U64 (Slice.len codeBytes)
          · simp [hentOob] at h
          · simp only [hentOob, ↓reduceIte] at h
            have hEntOk : ¬(rifp.entry_idx.val * 4 ≥ (bytesToList codeBytes.val).length) := by
              have : ¬((UScalar.cast .U64 (Slice.len codeBytes)).val ≤ i3.val) := hentOob
              rw [hcbLenV, hi3v] at this; simp only [bytesToList, List.length_map]; omega
            rcases ok_bind_elim h with ⟨oW, hoW, h⟩
            cases oW with
            | none => simp at h
            | some w =>
                have hArgW := func_entry_arg_words_spec orig fi hoW
                rw [hfiVal, Option.map_some] at hArgW
                rcases ok_bind_elim h with ⟨max_arg_words, hmax, h⟩
                have hMemBool : decide (orig.mem_size > 0#u32) = decide ((liftModuleV2 orig).memSize > 0) := by
                  simp [liftModuleV2]
                have hMaxVal : max_arg_words.val = if (liftModuleV2 orig).memSize > 0 then 7 else 8 := by
                  by_cases hm : orig.mem_size > 0#u32
                  · simp only [hm, ↓reduceIte, ok.injEq] at hmax; subst hmax
                    have hm' : (liftModuleV2 orig).memSize > 0 := hm
                    simp [hm']
                  · simp only [hm, ↓reduceIte, ok.injEq] at hmax; subst hmax
                    have hm' : ¬((liftModuleV2 orig).memSize > 0) := hm
                    simp [hm']
                by_cases hwGt : w > max_arg_words
                · simp [hwGt] at h
                · simp only [hwGt, ↓reduceIte] at h
                  have hwLe : ¬(w.val > (if (liftModuleV2 orig).memSize > 0 then 7 else 8)) := by
                    have : ¬(max_arg_words.val < w.val) := hwGt; omega
                  have hwLe8 : w.val ≤ 8 := by
                    by_cases hm : (liftModuleV2 orig).memSize > 0 <;> simp [hm] at hwLe <;> omega
                  rcases ok_bind_elim h with ⟨oP, hoP, h⟩
                  cases oP with
                  | none => simp at h
                  | some p =>
                      have hPeak := static_peak_stack_v2_spec orig plan fi p hPlanOrigLen hoP
                      rw [hfiVal] at hPeak
                      by_cases hpGt : p > cfg.stack_budget
                      · simp [hpGt] at h
                      · simp only [hpGt, ↓reduceIte] at h
                        have hpLe : ¬(p.val > (liftBootImageConfig cfg).stackBudget.toNat) := by
                          have : ¬(cfg.stack_budget.val < p.val) := hpGt
                          simpa [liftBootImageConfig, u32ToUInt32_toNat] using this
                        rcases ok_bind_elim h with ⟨i6, hi6, h⟩
                        have ⟨_, hi6v⟩ := uscalar_rem_ok hi6
                        by_cases h6ne : (i6 != 0#u32) = true
                        · simp [h6ne] at h
                        · simp only [h6ne, Bool.false_eq_true, ↓reduceIte] at h
                          have h6z : cfg.image_base.val % 4 = 0 := by
                            have := uscalar_bne_false h6ne; rw [hi6v] at this; exact this
                          rcases ok_bind_elim h with ⟨i7, hi7, h⟩
                          have ⟨_, hi7v⟩ := uscalar_rem_ok hi7
                          by_cases h7ne : (i7 != 0#u32) = true
                          · simp [h7ne] at h
                          · simp only [h7ne, Bool.false_eq_true, ↓reduceIte] at h
                            have h7z : cfg.stack_top.val % 16 = 0 := by
                              have := uscalar_bne_false h7ne; rw [hi7v] at this; exact this
                            rcases ok_bind_elim h with ⟨i8, hi8, h⟩
                            have ⟨_, hi8v⟩ := uscalar_rem_ok hi8
                            by_cases h8ne : (i8 != 0#u32) = true
                            · simp [h8ne] at h
                            · simp only [h8ne, Bool.false_eq_true, ↓reduceIte] at h
                              have h8z : cfg.mem_base.val % 4 = 0 := by
                                have := uscalar_bne_false h8ne; rw [hi8v] at this; exact this
                              rcases ok_bind_elim h with ⟨i9, hi9, h⟩
                              have ⟨_, hi9v⟩ := uscalar_rem_ok hi9
                              by_cases h9ne : (i9 != 0#u32) = true
                              · simp [h9ne] at h
                              · simp only [h9ne, Bool.false_eq_true, ↓reduceIte] at h
                                have h9z : cfg.args_base.val % 4 = 0 := by
                                  have := uscalar_bne_false h9ne; rw [hi9v] at this; exact this
                                by_cases hStkGt : cfg.stack_budget > cfg.stack_top
                                · simp [hStkGt] at h
                                · simp only [hStkGt, ↓reduceIte] at h
                                  have hStkLe : ¬(cfg.stack_budget.val > cfg.stack_top.val) := hStkGt
                                  rcases ok_bind_elim h with ⟨setup_instrs, hsetup, h⟩
                                  have hSetupV := boot_setup_instr_count_spec hsetup
                                  rcases ok_bind_elim h with ⟨i10, hi10, h⟩
                                  rcases ok_bind_elim h with ⟨halt_offset, hhalt, h⟩
                                  rcases ok_bind_elim h with ⟨i11, hi11, h⟩
                                  rcases ok_bind_elim h with ⟨stub_bytes_len, hstub, h⟩
                                  have hi10v := uscalar_add_ok hi10
                                  have hhaltv := uscalar_mul_ok hhalt
                                  have hi11v := uscalar_add_ok hi11
                                  have hstubv := uscalar_mul_ok hstub
                                  have hHaltEq : halt_offset.val = (bootSetupInstrCount (decide (orig.mem_size > 0#u32)) w.val + 1) * 4 := by
                                    rw [hhaltv, hi10v, hSetupV]; rfl
                                  have hStubEq : stub_bytes_len.val = (bootSetupInstrCount (decide (orig.mem_size > 0#u32)) w.val + 2) * 4 := by
                                    rw [hstubv, hi11v, hSetupV]; rfl
                                  rcases ok_bind_elim h with ⟨i13, hi13, h⟩
                                  rcases ok_bind_elim h with ⟨img_hi, himgHi, h⟩
                                  rcases ok_bind_elim h with ⟨stk_lo, hstkLo, h⟩
                                  rcases ok_bind_elim h with ⟨mem_hi, hmemHi, h⟩
                                  rcases ok_bind_elim h with ⟨i19, hi19, h⟩
                                  rcases ok_bind_elim h with ⟨arg_hi, hargHi, h⟩
                                  have hi13v := uscalar_add_ok hi13
                                  have himgHiv := uscalar_add_ok himgHi
                                  have ⟨_, hstkLov⟩ := uscalar_sub_ok hstkLo
                                  have hmemHiv := uscalar_add_ok hmemHi
                                  have hi19v := uscalar_mul_ok hi19
                                  have hargHiv := uscalar_add_ok hargHi
                                  rw [u32_cast_u64_val, u32_cast_u64_val] at hi13v
                                  rw [hi13v, hcbLenV] at himgHiv
                                  rw [u32_cast_u64_val, u32_cast_u64_val] at hstkLov
                                  rw [u32_cast_u64_val, u32_cast_u64_val] at hmemHiv
                                  rw [u32_cast_u64_val] at hi19v
                                  rw [u32_cast_u64_val, hi19v] at hargHiv
                                  by_cases hbImg : img_hi > 4294967296#u64
                                  · simp [hbImg] at h
                                  · simp only [hbImg, ↓reduceIte] at h
                                    by_cases hbMem : mem_hi > 4294967296#u64
                                    · simp [hbMem] at h
                                    · simp only [hbMem, ↓reduceIte] at h
                                      by_cases hbArg : arg_hi > 4294967296#u64
                                      · simp [hbArg] at h
                                      · simp only [hbArg, ↓reduceIte] at h
                                        rcases ok_bind_elim h with ⟨b1, hb1, h⟩
                                        cases b1 with
                                        | false => simp at h
                                        | true =>
                                            simp only [↓reduceIte] at h
                                            rcases ok_bind_elim h with ⟨b2, hb2, h⟩
                                            cases b2 with
                                            | false => simp at h
                                            | true =>
                                                simp only [↓reduceIte] at h
                                                rcases ok_bind_elim h with ⟨b3, hb3, h⟩
                                                cases b3 with
                                                | false => simp at h
                                                | true =>
                                                    simp only [↓reduceIte] at h
                                                    rcases ok_bind_elim h with ⟨b4, hb4, h⟩
                                                    cases b4 with
                                                    | false => simp at h
                                                    | true =>
                                                        simp only [↓reduceIte] at h
                                                        rcases ok_bind_elim h with ⟨b5, hb5, h⟩
                                                        cases b5 with
                                                        | false => simp at h
                                                        | true =>
                                                            simp only [↓reduceIte] at h
                                                            rcases ok_bind_elim h with ⟨b6, hb6, h⟩
                                                            cases b6 with
                                                            | false => simp at h
                                                            | true =>
                                                                simp only [↓reduceIte] at h
                                                                rcases ok_bind_elim h with ⟨stubVec, hstubVec, h⟩
                                                                rcases ok_bind_elim h with ⟨imgVec, himgVec, h⟩
                                                                simp only [ok.injEq, Option.some.injEq] at h
                                                                subst h
                                                                have hd1 := regions_disjoint_spec hb1
                                                                have hd2 := regions_disjoint_spec hb2
                                                                have hd3 := regions_disjoint_spec hb3
                                                                have hd4 := regions_disjoint_spec hb4
                                                                have hd5 := regions_disjoint_spec hb5
                                                                have hd6 := regions_disjoint_spec hb6
                                                                have hStubB := emit_boot_stub_bytes_spec cfg rifp.entry_idx
                                                                  (decide (orig.mem_size > 0#u32)) w hwLe8 hstubVec
                                                                have hAppB := append_bytes_at_spec codeBytes
                                                                  codeBytes.val.length 0#usize stubVec imgVec (by simp) himgVec
                                                                have hImgB : bytesToList imgVec.val =
                                                                    emitBootStubBytes (liftBootImageConfig cfg) rifp.entry_idx.val
                                                                      (decide ((liftModuleV2 orig).memSize > 0)) w.val ++
                                                                      bytesToList codeBytes.val := by
                                                                  rw [hAppB, hStubB, ← hMemBool]; simp
                                                                -- Assemble pure Lean buildRv32iV2BootImage
                                                                have hfGet : (liftModuleV2 orig).functions[orig.entry_func.val]? =
                                                                    some (liftFunctionV2 (orig.functions.val[orig.entry_func.val]'hfiLtOrig)) := by
                                                                  simp only [liftModuleV2, List.getElem?_map,
                                                                    List.getElem?_eq_getElem hfiLtOrig, Option.map_some]
                                                                have hfpGet : (liftRv32iPlan plan).funcs[orig.entry_func.val]? =
                                                                    some (liftRv32iFuncPlan rifp) := by
                                                                  simp only [liftRv32iPlan, List.getElem?_map, hgrifp, Option.map_some]
                                                                have hImgLoV : (UScalar.cast .U64 cfg.image_base).val = cfg.image_base.val := u32_cast_u64_val _
                                                                have hStkHiV : (UScalar.cast .U64 cfg.stack_top).val = cfg.stack_top.val := u32_cast_u64_val _
                                                                have hMemLoV : (UScalar.cast .U64 cfg.mem_base).val = cfg.mem_base.val := u32_cast_u64_val _
                                                                have hArgLoV : (UScalar.cast .U64 cfg.args_base).val = cfg.args_base.val := u32_cast_u64_val _
                                                                rw [hImgLoV, himgHiv, hstkLov, hStkHiV] at hd1
                                                                rw [hImgLoV, himgHiv, hMemLoV, hmemHiv] at hd2
                                                                rw [hMemLoV, hmemHiv, hstkLov, hStkHiV] at hd3
                                                                rw [hArgLoV, hargHiv, hImgLoV, himgHiv] at hd4
                                                                rw [hArgLoV, hargHiv, hstkLov, hStkHiV] at hd5
                                                                rw [hArgLoV, hargHiv, hMemLoV, hmemHiv] at hd6
                                                                have hImgHiN : ¬(cfg.image_base.val + stub_bytes_len.val + codeBytes.val.length > 4294967296) := by
                                                                  have : ¬(4294967296 < img_hi.val) := hbImg; omega
                                                                have hMemHiN : ¬(cfg.mem_base.val + orig.mem_size.val > 4294967296) := by
                                                                  have : ¬(4294967296 < mem_hi.val) := hbMem; omega
                                                                have hArgHiN : ¬(cfg.args_base.val + w.val * 4 > 4294967296) := by
                                                                  have : ¬(4294967296 < arg_hi.val) := hbArg
                                                                  have h4u' : (4#u64).val = 4 := rfl
                                                                  rw [h4u'] at hargHiv
                                                                  omega
                                                                have hArgHiEq : w.val * (4#u64).val = w.val * 4 := rfl
                                                                rw [hArgHiEq] at hd4 hd5 hd6
                                                                unfold buildRv32iV2BootImage
                                                                simp only [hIr, hRv, Bool.and_self, Bool.not_true,
                                                                  Bool.false_eq_true, ↓reduceIte]
                                                                have hentEq : (liftModuleV2 orig).entryFunc = orig.entry_func.val := rfl
                                                                rw [hentEq, hfGet, hfpGet]
                                                                dsimp only [liftRv32iFuncPlan]
                                                                simp only [hEntOk, ↓reduceIte, ← hArgW, hwLe, hPeak,
                                                                  hpLe]
                                                                have hAlFalse : ((liftBootImageConfig cfg).imageBase.toNat % 4 != 0
                                                                    || (liftBootImageConfig cfg).stackTop.toNat % 16 != 0
                                                                    || (liftBootImageConfig cfg).memBase.toNat % 4 != 0
                                                                    || (liftBootImageConfig cfg).argsBase.toNat % 4 != 0) = false := by
                                                                  simp [liftBootImageConfig, u32ToUInt32_toNat,
                                                                    h6z, h7z, h8z, h9z]
                                                                simp only [hAlFalse, Bool.false_eq_true, ↓reduceIte]
                                                                have hStkFalse : ¬((liftBootImageConfig cfg).stackBudget.toNat >
                                                                    (liftBootImageConfig cfg).stackTop.toNat) := by
                                                                  simpa [liftBootImageConfig, u32ToUInt32_toNat] using hStkLe
                                                                simp only [hStkFalse, ↓reduceIte]
                                                                have hStubEq' : (bootSetupInstrCount (decide ((liftModuleV2 orig).memSize > 0)) w.val + 2) * 4 =
                                                                    stub_bytes_len.val := by rw [← hMemBool, hStubEq]
                                                                have hHaltEq' : (bootSetupInstrCount (decide ((liftModuleV2 orig).memSize > 0)) w.val + 1) * 4 =
                                                                    halt_offset.val := by rw [← hMemBool, hHaltEq]
                                                                have hLenBytes : (bytesToList codeBytes.val).length = codeBytes.val.length := by
                                                                  simp [bytesToList]
                                                                have hBndFalse :
                                                                    ((liftBootImageConfig cfg).imageBase.toNat +
                                                                      (bootSetupInstrCount (decide ((liftModuleV2 orig).memSize > 0)) w.val + 2) * 4 +
                                                                      (bytesToList codeBytes.val).length > 4294967296 ||
                                                                    (liftBootImageConfig cfg).memBase.toNat + (liftModuleV2 orig).memSize > 4294967296 ||
                                                                    (liftBootImageConfig cfg).argsBase.toNat + w.val * 4 > 4294967296) = false := by
                                                                  rw [hStubEq', hLenBytes]
                                                                  simp [liftBootImageConfig, liftModuleV2,
                                                                    u32ToUInt32_toNat, hImgHiN, hMemHiN, hArgHiN]
                                                                simp only [hBndFalse, Bool.false_eq_true, ↓reduceIte]
                                                                have hDisjFalse :
                                                                    (!regionsDisjoint (liftBootImageConfig cfg).imageBase.toNat
                                                                        ((liftBootImageConfig cfg).imageBase.toNat +
                                                                          (bootSetupInstrCount (decide ((liftModuleV2 orig).memSize > 0)) w.val + 2) * 4 +
                                                                          (bytesToList codeBytes.val).length)
                                                                        ((liftBootImageConfig cfg).stackTop.toNat - (liftBootImageConfig cfg).stackBudget.toNat)
                                                                        (liftBootImageConfig cfg).stackTop.toNat ||
                                                                    !regionsDisjoint (liftBootImageConfig cfg).imageBase.toNat
                                                                        ((liftBootImageConfig cfg).imageBase.toNat +
                                                                          (bootSetupInstrCount (decide ((liftModuleV2 orig).memSize > 0)) w.val + 2) * 4 +
                                                                          (bytesToList codeBytes.val).length)
                                                                        (liftBootImageConfig cfg).memBase.toNat
                                                                        ((liftBootImageConfig cfg).memBase.toNat + (liftModuleV2 orig).memSize) ||
                                                                    !regionsDisjoint (liftBootImageConfig cfg).memBase.toNat
                                                                        ((liftBootImageConfig cfg).memBase.toNat + (liftModuleV2 orig).memSize)
                                                                        ((liftBootImageConfig cfg).stackTop.toNat - (liftBootImageConfig cfg).stackBudget.toNat)
                                                                        (liftBootImageConfig cfg).stackTop.toNat ||
                                                                    !regionsDisjoint (liftBootImageConfig cfg).argsBase.toNat
                                                                        ((liftBootImageConfig cfg).argsBase.toNat + w.val * 4)
                                                                        (liftBootImageConfig cfg).imageBase.toNat
                                                                        ((liftBootImageConfig cfg).imageBase.toNat +
                                                                          (bootSetupInstrCount (decide ((liftModuleV2 orig).memSize > 0)) w.val + 2) * 4 +
                                                                          (bytesToList codeBytes.val).length) ||
                                                                    !regionsDisjoint (liftBootImageConfig cfg).argsBase.toNat
                                                                        ((liftBootImageConfig cfg).argsBase.toNat + w.val * 4)
                                                                        ((liftBootImageConfig cfg).stackTop.toNat - (liftBootImageConfig cfg).stackBudget.toNat)
                                                                        (liftBootImageConfig cfg).stackTop.toNat ||
                                                                    !regionsDisjoint (liftBootImageConfig cfg).argsBase.toNat
                                                                        ((liftBootImageConfig cfg).argsBase.toNat + w.val * 4)
                                                                        (liftBootImageConfig cfg).memBase.toNat
                                                                        ((liftBootImageConfig cfg).memBase.toNat + (liftModuleV2 orig).memSize)) = false := by
                                                                  rw [hStubEq', hLenBytes]
                                                                  simp only [liftBootImageConfig, liftModuleV2, u32ToUInt32_toNat]
                                                                  rw [← hd1, ← hd2, ← hd3, ← hd4, ← hd5, ← hd6]
                                                                  rfl
                                                                simp only [hDisjFalse, Bool.false_eq_true, ↓reduceIte]
                                                                rw [hStubEq', hHaltEq', ← hImgB]
                                                                rfl

end Magnetite.Proofs.Rv32iV2BootRefinement
