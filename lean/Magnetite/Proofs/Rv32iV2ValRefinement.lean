import Aeneas
import Magnetite.Extracted.MagnetiteV2Core
import Magnetite.MiniIRv2.Spec
import Magnetite.MiniIRv2.OptValidatorSpec
import Magnetite.Rv32i.Syntax
import Magnetite.Rv32i.Encode
import Magnetite.Rv32i.Semantics
import Magnetite.Rv32i.V2ValidatorSpec
import Magnetite.Proofs.Rv32iV2SymAlg
import Magnetite.Proofs.V2EvalRefinement
import Magnetite.Proofs.V2IrOptRefinement
import Magnetite.Proofs.Rv32iV2IsaSymRefinement

/-!
# Gate 2 Aeneas Refinement — Part 2: Machine Symbolic Execution, Validator & Full Pipeline

Connects the remaining Charon+Aeneas-extracted Rust functions in `Magnetite.Extracted.MagnetiteV2Core`
for `magnetite_v2_validator::rv32i_val` and `magnetite_v2_validator::validate_v2_pipeline` directly
to the pure Lean 4 specifications `validateRv32iV2` and `validateIrOpt`.

Proves unconditionally (zero extra bounds hypotheses — monotonicity of the symbolic 32-bit arena
and effect log, together with the Rust `< NO_SYM` and `code_bytes.len() <= 65536` guards, propagates
all bounds backward to every `as u32` / `as u8` cast):
- `validate_rv32i_v2_refines`
- `validate_v2_pipeline_refines`

Standard Lean axioms only (no `sorry`, no `admit`, no `bv_decide`).
-/

namespace Magnetite.Proofs.Rv32iV2ValRefinement

open Aeneas Aeneas.Std Result
open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.Rv32i
open Magnetite.Rv32i.Encode
open Magnetite.Rv32i.Semantics
open Magnetite.Rv32i.V2ValidatorSpec
open Magnetite.Proofs.Rv32iV2SymAlg
open Magnetite.Proofs.V2EvalRefinement
open Magnetite.Proofs.V2IrOptRefinement
open Magnetite.Proofs.Rv32iV2IsaSymRefinement

/-! ## 1. Scalar, Vector, and `SymMachStateWF` Helpers -/

private theorem no_sym_val :
    magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM.val = 4294967295 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM; rfl

private theorem u32_ne_no_sym_of_lt {x : Std.U32} (h : x.val < 4294967295) :
    x ≠ magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM := by
  intro he; have := congrArg UScalar.val he; rw [no_sym_val] at this; omega

private theorem liftOptSymId_no_sym :
    liftOptSymId magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM = none := by
  simp [liftOptSymId]

private theorem liftOptSymId_of_ne {x : Std.U32}
    (h : x ≠ magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) :
    liftOptSymId x = some x.val := by
  simp [liftOptSymId, h]

private theorem liftOptSymId_of_lt {x : Std.U32} (h : x.val < 4294967295) :
    liftOptSymId x = some x.val :=
  liftOptSymId_of_ne (u32_ne_no_sym_of_lt h)

private theorem uscalar_div_ok {ty : UScalarTy} {a b c : UScalar ty} (h : a / b = ok c) :
    b.val ≠ 0 ∧ c.val = a.val / b.val := by
  change UScalar.div a b = ok c at h
  unfold UScalar.div at h
  split at h
  · rename_i hne
    simp only [ok.injEq] at h; subst h
    have hbnz : b.val ≠ 0 := by
      intro hz
      have hbv : b.bv = 0 := BitVec.eq_of_toNat_eq (by change b.val = 0; exact hz)
      simp [hbv] at hne
    refine ⟨hbnz, ?_⟩
    exact BitVec.toNat_udiv
  · simp at h

private theorem u32ToUInt32_wrapping_mul (x y : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_mul x y) = u32ToUInt32 x * u32ToUInt32 y :=
  u32ToUInt32_of_bv _ _ (by simp [core.num.U32.wrapping_mul, u32ToUInt32])

private theorem u32ToUInt32_ofNat_eq {x : Std.U32} {n : Nat} (h : x.val = n) :
    u32ToUInt32 x = UInt32.ofNat n := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hx : x.val < 2 ^ 32 := x.hBounds
  change x.val = (UInt32.ofNat n).toNat
  have hMod : (UInt32.ofNat n).toNat = n % 2 ^ 32 := rfl
  rw [hMod, h, Nat.mod_eq_of_lt (by omega)]

private theorem uscalar_rem_ok {ty : UScalarTy} {a b c : UScalar ty} (h : a % b = ok c) :
    b.val ≠ 0 ∧ c.val = a.val % b.val := by
  change UScalar.rem a b = ok c at h
  unfold UScalar.rem at h
  split at h
  · rename_i hne
    simp only [ok.injEq] at h; subst h
    have hbnz : b.val ≠ 0 := by intro hz; simp [hz] at hne
    refine ⟨hbnz, ?_⟩
    exact BitVec.toNat_umod
  · simp at h

private theorem intern32_wf_step {a a1 : RSymArena} {nd : RSym32} {id : Std.U32}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hB1 : a1.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.intern32 a nd = ok (id, a1))
    (hNd : Sym32NodeWF (liftSym32Arena a).length (liftSym32 nd) := by simp [Sym32NodeWF, liftSym32]) :
    (liftSym32Arena a1, id.val) = arenaIntern32 (liftSym32Arena a) (liftSym32 nd) ∧
    Sym32ArenaWF (liftSym32Arena a1) ∧
    a.nodes.val.length ≤ a1.nodes.val.length ∧
    id.val < a1.nodes.val.length := by
  have ⟨hEq, hM, hLt⟩ := intern32_spec hB1 h
  have hWF1 : Sym32ArenaWF (liftSym32Arena a1) := by
    have hSp := arenaIntern32_spec hWF hNd
    rw [← hEq] at hSp
    exact hSp.2.1
  exact ⟨hEq, hWF1, hM, hLt⟩

/-- Well-formedness of a Rust `SymMachState`: 32 register slots and every defined (`≠ NO_SYM`)
    symbolic ID in `regs` or `spills` is strictly below `arenaLen`. -/
def SymMachStateWF (arenaLen : Nat) (st : RSymMach) : Prop :=
  st.regs.val.length = 32 ∧
  (∀ (r : Nat) (x : Std.U32), st.regs.val[r]? = some x → x ≠ magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM → x.val < arenaLen) ∧
  (∀ (s : Nat) (x : Std.U32), st.spills.val[s]? = some x → x ≠ magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM → x.val < arenaLen)

private theorem SymMachStateWF.mono {n m : Nat} {st : RSymMach}
    (h : SymMachStateWF n st) (hle : n ≤ m) : SymMachStateWF m st :=
  ⟨h.1,
   fun r x hr hne => Nat.lt_of_lt_of_le (h.2.1 r x hr hne) hle,
   fun s x hs hne => Nat.lt_of_lt_of_le (h.2.2 s x hs hne) hle⟩

private theorem SymMachStateWF.set_reg {n : Nat} {st : RSymMach} {v : alloc.vec.Vec Std.U32}
    {idx : Nat} {val : Std.U32}
    (h : SymMachStateWF n st) (hv : v.val = st.regs.val.set idx val)
    (hVal : val ≠ magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM → val.val < n) :
    SymMachStateWF n { st with regs := v } := by
  refine ⟨by rw [hv, List.length_set, h.1], ?_, h.2.2⟩
  intro r x hr hne
  rw [hv, List.getElem?_set] at hr
  split at hr
  · rename_i heq
    split at hr
    · cases hr; exact hVal hne
    · cases hr
  · exact h.2.1 r x hr hne

private theorem SymMachStateWF.set_spill {n : Nat} {st : RSymMach} {v : alloc.vec.Vec Std.U32}
    {idx : Nat} {val : Std.U32}
    (h : SymMachStateWF n st) (hv : v.val = st.spills.val.set idx val)
    (hVal : val ≠ magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM → val.val < n) :
    SymMachStateWF n { st with spills := v } := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro s x hs hne
  rw [hv, List.getElem?_set] at hs
  split at hs
  · split at hs
    · cases hs; exact hVal hne
    · cases hs
  · exact h.2.2 s x hs hne

private theorem SymMachStateWF.with_effects {n : Nat} {st : RSymMach}
    {effs : alloc.vec.Vec RMachEff} (h : SymMachStateWF n st) :
    SymMachStateWF n { st with effects := effs } :=
  ⟨h.1, h.2.1, h.2.2⟩

private theorem decodeProgram_len (bytes : List UInt8) (prog : List Instr)
    (h : decodeProgram bytes = some prog) :
    prog.length * 4 = bytes.length := by
  match bytes with
  | [] => simp [decodeProgram] at h; subst h; rfl
  | [_] | [_, _] | [_, _, _] => simp [decodeProgram] at h
  | b0 :: b1 :: b2 :: b3 :: rest =>
      unfold decodeProgram at h
      cases hdec : decodeInstr (bytes4ToWordLE b0 b1 b2 b3) with
      | none => simp [hdec] at h
      | some ins =>
          cases hrest : decodeProgram rest with
          | none => simp [hdec, hrest] at h
          | some tail =>
              simp [hdec, hrest] at h; subst h
              have := decodeProgram_len rest tail hrest
              simp; omega

/-! ## 2. Cloning & Machine-Effect Equality Helpers -/

private theorem clone_u32_vec_at_spec (src : Slice Std.U32) :
    ∀ (n : Nat) (i : Std.Usize) (out res : alloc.vec.Vec Std.U32),
      src.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.clone_u32_vec_at src i out = ok res →
      res.val = out.val ++ src.val.drop i.val
  | 0, i, out, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.clone_u32_vec_at] at h
      have hge : i ≥ Slice.len src := by show (Slice.len src).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
  | n + 1, i, out, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.clone_u32_vec_at] at h
      have hlt : ¬(i ≥ Slice.len src) := by show ¬((Slice.len src).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨x, hx, h⟩
      rcases ok_bind_elim h with ⟨out1, hout1, h⟩
      rcases ok_bind_elim h with ⟨i3, hi3, hrec⟩
      have ⟨_, hgx⟩ := slice_index_ok hx
      have hout1v := vec_push_ok hout1
      have hi3v : i3.val = i.val + 1 := uscalar_add_ok hi3
      have hih := clone_u32_vec_at_spec src n i3 out1 res (by omega) hrec
      rw [list_drop_cons hgx, hih, hout1v, hi3v, List.append_assoc]; rfl

private theorem clone_sym_mach_state_no_effects_spec (st st' : RSymMach)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.clone_sym_mach_state_no_effects st = ok st') :
    st'.regs.val = st.regs.val ∧ st'.spills.val = st.spills.val ∧ st'.effects.val = [] := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.clone_sym_mach_state_no_effects at h
  simp only [vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨v, hv, h⟩
  rcases ok_bind_elim h with ⟨v1, hv1, h⟩
  simp only [ok.injEq] at h; subst h
  have hvEq := clone_u32_vec_at_spec st.regs.slice st.regs.val.length 0#usize _ v (by simp) hv
  have hv1Eq := clone_u32_vec_at_spec st.spills.slice st.spills.val.length 0#usize _ v1 (by simp) hv1
  have hnil : (alloc.vec.Vec.new Std.U32).val = [] := rfl
  have hnilE : (alloc.vec.Vec.new RMachEff).val = [] := rfl
  have h0u : (0#usize).val = 0 := rfl
  simp only [vec_slice_val, hnil, h0u, List.drop_zero, List.nil_append] at hvEq hv1Eq
  exact ⟨hvEq, hv1Eq, hnilE⟩

private theorem vec_u32_eq_at_v_spec (a b : Slice Std.U32) :
    ∀ (n : Nat) (i : Std.Usize) (res : Bool),
      a.val.length - i.val = n →
      a.val.length = b.val.length →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.vec_u32_eq_at_v a b i = ok res →
      res = (u32sToNatList (a.val.drop i.val) == u32sToNatList (b.val.drop i.val))
  | 0, i, res, hn, hlen, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.vec_u32_eq_at_v] at h
      have hge : i ≥ Slice.len a := by show (Slice.len a).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, res, hn, hlen, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.vec_u32_eq_at_v] at h
      have hlt : ¬(i ≥ Slice.len a) := by show ¬((Slice.len a).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨x, hx, h⟩
      rcases ok_bind_elim h with ⟨y, hy, h⟩
      have ⟨_, hgx⟩ := slice_index_ok hx
      have ⟨_, hgy⟩ := slice_index_ok hy
      rw [list_drop_cons hgx, list_drop_cons hgy]
      simp only [u32sToNatList, List.map_cons]
      split at h
      · rename_i hne
        simp only [ok.injEq] at h; subst h
        have hF : (x.val == y.val) = false := beq_false_of_ne (uscalar_bne_true hne)
        simp [hF]
      · rename_i heq
        have heq' : x.val = y.val := uscalar_bne_false heq
        rcases ok_bind_elim h with ⟨i4, hi4, hrec⟩
        have hi4v : i4.val = i.val + 1 := uscalar_add_ok hi4
        have hih := vec_u32_eq_at_v_spec a b n i4 res (by omega) hlen hrec
        rw [hi4v] at hih
        simp only [u32sToNatList] at hih ⊢
        have hcons : ((x.val :: List.map (fun x : Std.U32 => x.val) (a.val.drop (i.val + 1))) ==
            (y.val :: List.map (fun x : Std.U32 => x.val) (b.val.drop (i.val + 1)))) =
            ((x.val == y.val) && (List.map (fun x : Std.U32 => x.val) (a.val.drop (i.val + 1)) ==
              List.map (fun x : Std.U32 => x.val) (b.val.drop (i.val + 1)))) := rfl
        rw [hcons, heq', beq_self_eq_true, Bool.true_and]; exact hih

private theorem bool_eq_v_spec (a b : Bool) :
    magnetite_ir_v2.magnetite_v2_validator.rv32i_val.bool_eq_v a b = ok (a == b) := by
  cases a <;> cases b <;> rfl

private theorem mach_effect_eq_spec (a b : RMachEff) (res : Bool)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.mach_effect_eq a b = ok res) :
    res = (liftMachEffect a == liftMachEffect b) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.mach_effect_eq at h
  cases a <;> cases b <;>
    simp only [liftMachEffect, memWidth_eq_spec, bool_eq_v_spec, bind_ok, vec_deref_eq] at h ⊢
  all_goals try (simp only [ok.injEq] at h; subst h; rfl)
  · -- Load32 / Load32
    split at h
    · split at h
      · simp only [ok.injEq] at h; subst h
        apply Bool.eq_iff_iff.mpr; simp_all [beq_iff_eq, uscalar_eq_iff]
      · simp only [ok.injEq] at h; subst h; simp_all [beq_iff_eq]
    · simp only [ok.injEq] at h; subst h; simp_all [beq_iff_eq]
  · -- Store32 / Store32
    split at h
    · split at h
      · simp only [ok.injEq] at h; subst h
        apply Bool.eq_iff_iff.mpr; simp_all [beq_iff_eq, uscalar_eq_iff]
      · rename_i hneA
        simp only [ok.injEq] at h; subst h
        have hne : _ ≠ _ := fun he => hneA (UScalar.eq_of_val_eq he)
        simp_all [beq_iff_eq]
    · simp only [ok.injEq] at h; subst h; simp_all [beq_iff_eq]
  · -- Call / Call
    split at h
    · rename_i hc
      split at h
      · rename_i hlen
        have hlen' := congrArg UScalar.val hlen
        simp only [vec_len_val] at hlen'
        have hv := vec_u32_eq_at_v_spec _ _ _ 0#usize res rfl hlen' h
        have h0u : (0#usize).val = 0 := rfl
        simp only [vec_slice_val, h0u, List.drop_zero] at hv
        rw [hv, hc]; simp
      · rename_i hnl
        simp only [ok.injEq] at h; subst h
        have hneL : u32sToNatList _ ≠ u32sToNatList _ := fun he => by
          apply hnl; apply UScalar.eq_of_val_eq
          have := congrArg List.length he; simpa [u32sToNatList, vec_len_val] using this
        exact (beq_false_of_ne (fun he => by injection he with _ h2; exact hneL h2)).symm
    · rename_i hnc
      simp only [ok.injEq] at h; subst h
      have hne : _ ≠ _ := fun he => hnc (UScalar.eq_of_val_eq he)
      simp [hne]

private theorem mach_effects_eq_at_spec (a b : Slice RMachEff) :
    ∀ (n : Nat) (i : Std.Usize) (res : Bool),
      a.val.length - i.val = n →
      a.val.length = b.val.length →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.mach_effects_eq_at a b i = ok res →
      res = ((a.val.drop i.val).map liftMachEffect == (b.val.drop i.val).map liftMachEffect)
  | 0, i, res, hn, hlen, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.mach_effects_eq_at] at h
      have hge : i ≥ Slice.len a := by show (Slice.len a).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, res, hn, hlen, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.mach_effects_eq_at] at h
      have hlt : ¬(i ≥ Slice.len a) := by show ¬((Slice.len a).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨e1, he1, h⟩
      rcases ok_bind_elim h with ⟨e2, he2, h⟩
      rcases ok_bind_elim h with ⟨b1, hb1, h⟩
      have ⟨_, hge1⟩ := slice_index_ok he1
      have ⟨_, hge2⟩ := slice_index_ok he2
      have hb1Eq := mach_effect_eq_spec e1 e2 b1 hb1
      rw [list_drop_cons hge1, list_drop_cons hge2]
      simp only [List.map_cons]
      cases b1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
          have hne : liftMachEffect e1 ≠ liftMachEffect e2 := fun he => by rw [he, beq_self_eq_true] at hb1Eq; cases hb1Eq
          exact (beq_false_of_ne (fun he => by injection he with h1; exact hne h1)).symm
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨i2, hi2, hrec⟩
          have hi2v : i2.val = i.val + 1 := uscalar_add_ok hi2
          have hih := mach_effects_eq_at_spec a b n i2 res (by omega) hlen hrec
          rw [hi2v] at hih
          have hEq : liftMachEffect e1 = liftMachEffect e2 := beq_iff_eq.mp hb1Eq.symm
          have hcons : ((liftMachEffect e1 :: (a.val.drop (i.val + 1)).map liftMachEffect) ==
              (liftMachEffect e2 :: (b.val.drop (i.val + 1)).map liftMachEffect)) =
              ((liftMachEffect e1 == liftMachEffect e2) &&
               ((a.val.drop (i.val + 1)).map liftMachEffect == (b.val.drop (i.val + 1)).map liftMachEffect)) := rfl
          rw [hcons, hEq, beq_self_eq_true, Bool.true_and]; exact hih

private theorem mach_effects_eq_spec (a b : Slice RMachEff) (res : Bool)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.mach_effects_eq a b = ok res) :
    res = (a.val.map liftMachEffect == b.val.map liftMachEffect) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.mach_effects_eq at h
  have hla := slice_len_val a
  have hlb := slice_len_val b
  simp +zetaHave only [] at h
  split at h
  · rename_i heq
    have hlen : a.val.length = b.val.length := by have := congrArg UScalar.val heq; omega
    have h0 := mach_effects_eq_at_spec a b a.val.length 0#usize res (by simp) hlen h
    have h0u : (0#usize).val = 0 := rfl
    simpa [h0u] using h0
  · rename_i hne
    simp only [ok.injEq] at h; subst h
    have hne' : a.val.length ≠ b.val.length := fun heq => hne (UScalar.eq_of_val_eq (by omega))
    have hneL : a.val.map liftMachEffect ≠ b.val.map liftMachEffect := fun heq =>
      hne' (by have := congrArg List.length heq; simpa using this)
    exact (beq_false_of_ne hneL).symm

/-! ## 3. Register, ABI, and Jump Helpers -/

private theorem reg_in_list_at_spec (list : Slice Std.U8) (r : Std.U8) :
    ∀ (n : Nat) (i : Std.Usize) (res : Bool),
      list.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.reg_in_list_at list r i = ok res →
      res = (u8sToNatList (list.val.drop i.val)).contains r.val
  | 0, i, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.reg_in_list_at] at h
      have hge : i ≥ Slice.len list := by show (Slice.len list).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.reg_in_list_at] at h
      have hlt : ¬(i ≥ Slice.len list) := by show ¬((Slice.len list).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨x, hx, h⟩
      have ⟨_, hgx⟩ := slice_index_ok hx
      rw [list_drop_cons hgx]
      simp only [u8sToNatList, List.map_cons, List.contains_cons]
      split at h
      · rename_i heq
        simp only [ok.injEq] at h; subst h
        have hxv : (r.val == x.val) = true := by rw [heq]; simp
        simp [hxv]
      · rename_i hne
        rcases ok_bind_elim h with ⟨i3, hi3, hrec⟩
        have hi3v : i3.val = i.val + 1 := uscalar_add_ok hi3
        have hih := reg_in_list_at_spec list r n i3 res (by omega) hrec
        rw [hi3v] at hih
        have hF : (r.val == x.val) = false := beq_false_of_ne (fun hv => hne (UScalar.eq_of_val_eq hv.symm))
        simp only [u8sToNatList] at hih ⊢
        rw [hF, Bool.false_or]; exact hih

private theorem check_saved_regs_valid_at_spec (saved : Slice Std.U8) :
    ∀ (n : Nat) (i : Std.Usize),
      saved.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_saved_regs_valid_at saved i = ok true →
      checkSavedRegsValid (u8sToNatList (saved.val.drop i.val)) = true
  | 0, i, hn, _ => by
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_saved_regs_valid_at] at h
      have hlt : ¬(i ≥ Slice.len saved) := by show ¬((Slice.len saved).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨r, hr, h⟩
      have ⟨_, hgr⟩ := slice_index_ok hr
      rw [is_callee_saved_reg_spec, bind_ok] at h
      cases hcs : isCalleeSavedReg r.val with
      | false => simp only [hcs, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      | true =>
          simp only [hcs, ↓reduceIte] at h
          rcases ok_bind_elim h with ⟨i2, hi2, h⟩
          rcases ok_bind_elim h with ⟨b1, hb1, h⟩
          have hi2v : i2.val = i.val + 1 := uscalar_add_ok hi2
          have hb1Eq := reg_in_list_at_spec saved r (saved.val.length - i2.val) i2 b1 rfl hb1
          cases b1 with
          | true => simp only [↓reduceIte, ok.injEq] at h; cases h
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              have hih := check_saved_regs_valid_at_spec saved n i2 (by omega) h
              rw [list_drop_cons hgr]
              simp only [u8sToNatList, List.map_cons, checkSavedRegsValid, hcs, Bool.true_and]
              rw [hi2v] at hb1Eq hih
              simp only [u8sToNatList] at hb1Eq hih
              rw [← hb1Eq]; simpa using hih

private theorem reg_writable_spec (rd : Std.U8) (saved : Slice Std.U8) (hasMem allowS11 res : Bool)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.reg_writable rd saved hasMem allowS11 = ok res) :
    res = regWritable rd.val (u8sToNatList saved.val) hasMem allowS11 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.reg_writable at h
  unfold regWritable
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_RA
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_GP
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_TP
    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_S11 at h
  unfold V2ValidatorSpec.regZero V2ValidatorSpec.regSp V2ValidatorSpec.regRa
    V2ValidatorSpec.regGp V2ValidatorSpec.regTp V2ValidatorSpec.regS11
  have hTail : ∀ (hT : (do
      let b ← magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.is_callee_saved_reg rd
      if b = true then magnetite_ir_v2.magnetite_v2_validator.rv32i_val.reg_in_list_at saved rd 0#usize
      else ok true) = ok res),
      res = if isCalleeSavedReg rd.val = true then (u8sToNatList saved.val).contains rd.val else true := by
    intro hT
    rw [is_callee_saved_reg_spec, bind_ok] at hT
    cases hcs : isCalleeSavedReg rd.val with
    | true =>
        simp only [hcs, ↓reduceIte] at hT ⊢
        have hr := reg_in_list_at_spec saved rd saved.val.length 0#usize res (by simp) hT
        have h0u : (0#usize).val = 0 := rfl
        simpa [h0u] using hr
    | false =>
        simp only [hcs, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hT ⊢; exact hT.symm
  have h0v : (0#u8).val = 0 := rfl
  have h1v : (1#u8).val = 1 := rfl
  have h2v : (2#u8).val = 2 := rfl
  have h3v : (3#u8).val = 3 := rfl
  have h4v : (4#u8).val = 4 := rfl
  have h27v : (27#u8).val = 27 := rfl
  have h32v : (32#u8).val = 32 := rfl
  by_cases h0 : rd = 0#u8
  · simp only [h0, ↓reduceIte, ok.injEq] at h; subst h; simp [h0, h0v]
  · have h0' : (rd.val == 0) = false := beq_false_of_ne (fun hv => h0 (UScalar.eq_of_val_eq hv))
    simp only [h0, ↓reduceIte, h0', Bool.false_eq_true] at h ⊢
    by_cases h32 : rd ≥ 32#u8
    · have h32' : decide (rd.val ≥ 32) = true := decide_eq_true (by have : (32#u8).val ≤ rd.val := h32; omega)
      simp only [h32, ↓reduceIte, ok.injEq] at h; subst h; simp [h32']
    · have h32' : decide (rd.val ≥ 32) = false := decide_eq_false (by intro hc; apply h32; show (32#u8).val ≤ rd.val; omega)
      simp only [h32, ↓reduceIte] at h
      by_cases h2 : rd = 2#u8
      · simp only [h2, ↓reduceIte, ok.injEq] at h; subst h; simp [h2, h2v]
      · have h2' : (rd.val == 2) = false := beq_false_of_ne (fun hv => h2 (UScalar.eq_of_val_eq hv))
        simp only [h2, ↓reduceIte] at h
        by_cases h1 : rd = 1#u8
        · simp only [h1, ↓reduceIte, ok.injEq] at h; subst h; simp [h1, h1v]
        · have h1' : (rd.val == 1) = false := beq_false_of_ne (fun hv => h1 (UScalar.eq_of_val_eq hv))
          simp only [h1, ↓reduceIte] at h
          by_cases h3 : rd = 3#u8
          · simp only [h3, ↓reduceIte, ok.injEq] at h; subst h; simp [h3, h3v]
          · have h3' : (rd.val == 3) = false := beq_false_of_ne (fun hv => h3 (UScalar.eq_of_val_eq hv))
            simp only [h3, ↓reduceIte] at h
            by_cases h4 : rd = 4#u8
            · simp only [h4, ↓reduceIte, ok.injEq] at h; subst h; simp [h4, h4v]
            · have h4' : (rd.val == 4) = false := beq_false_of_ne (fun hv => h4 (UScalar.eq_of_val_eq hv))
              simp only [h4, ↓reduceIte] at h
              simp only [h32', h2', h1', h3', h4', Bool.or_false, Bool.false_eq_true, ↓reduceIte]
              cases hasMem with
              | false =>
                  simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte] at h ⊢
                  exact hTail h
              | true =>
                  simp only [↓reduceIte, Bool.true_and] at h ⊢
                  by_cases h27 : rd = 27#u8
                  · subst h27
                    simp only [↓reduceIte, h27v, beq_self_eq_true, Bool.true_and] at h ⊢
                    cases allowS11 with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Bool.not_false] at h ⊢; exact h.symm
                    | true => simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢; exact hTail h
                  · have h27' : (rd.val == 27) = false := beq_false_of_ne (fun hv => h27 (UScalar.eq_of_val_eq hv))
                    simp only [h27, ↓reduceIte, h27', Bool.false_and, Bool.false_eq_true] at h ⊢
                    exact hTail h

private theorem read_sym_reg_mono {a a' : RSymArena} {st : RSymMach} {r : Std.U8} {o : Option Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.read_sym_reg a st r = ok (o, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.read_sym_reg at h
  split at h
  · rcases ok_bind_elim h with ⟨⟨_, a1⟩, hc, h⟩
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
    exact c32_mono hc
  · simp only [lift, bind_ok] at h
    split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
    · rcases ok_bind_elim h with ⟨v, _, h⟩
      split at h <;> (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _)

private theorem read_sym_reg_refines {a a' : RSymArena} {st : RSymMach} {r : Std.U8} {o : Option Std.U32}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hStWF : SymMachStateWF a.nodes.val.length st)
    (hBound : a'.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.read_sym_reg a st r = ok (o, a')) :
    (match o with
     | some v => readSymReg (liftSym32Arena a) (liftSymMachState st) r.val = some (liftSym32Arena a', v.val) ∧
                 Sym32ArenaWF (liftSym32Arena a') ∧ v.val < a'.nodes.val.length
     | none   => readSymReg (liftSym32Arena a) (liftSymMachState st) r.val = none ∧ a' = a) ∧
    a.nodes.val.length ≤ a'.nodes.val.length := by
  have hmono := read_sym_reg_mono h
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.read_sym_reg at h
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO at h
  unfold readSymReg V2ValidatorSpec.regZero
  by_cases h0 : r = 0#u8
  · simp only [h0, ↓reduceIte] at h
    rcases ok_bind_elim h with ⟨⟨id, a1⟩, hc, h⟩
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have ⟨hEq, hWF1, hM, hLt⟩ := c32_wf_step hWF hBound hc
    have hr0 : r.val = 0 := by rw [h0]; rfl
    have h0u32 : u32ToUInt32 0#u32 = 0 := rfl
    rw [h0u32] at hEq
    refine ⟨⟨?_, hWF1, hLt⟩, hM⟩
    simp [hr0, ← hEq]
  · have hne0 : (r.val == 0) = false := beq_false_of_ne (fun hv => h0 (UScalar.eq_of_val_eq hv))
    simp only [h0, ↓reduceIte, lift, bind_ok] at h
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    have hru : (UScalar.cast .Usize r).val = r.val := u8_cast_usize_val r
    split at h
    · rename_i hge
      simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      have hge' : st.regs.val.length ≤ r.val := by
        have : (alloc.vec.Vec.len st.regs).val ≤ (UScalar.cast .Usize r).val := hge
        rw [vec_len_val, hru] at this; exact this
      refine ⟨⟨?_, rfl⟩, Nat.le_refl _⟩
      simp [liftSymMachState, List.getElem?_eq_none hge']
    · rcases ok_bind_elim h with ⟨v, hv, h⟩
      have ⟨_, hgv⟩ := vec_index_ok hv; rw [hru] at hgv
      by_cases hns : v = magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM
      · simp only [hns, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        refine ⟨⟨?_, rfl⟩, Nat.le_refl _⟩
        simp [liftSymMachState, List.getElem?_map, hgv, hns, liftOptSymId_no_sym]
      · simp only [hns, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        have hvLt := hStWF.2.1 r.val v hgv hns
        refine ⟨⟨?_, hWF, hvLt⟩, Nat.le_refl _⟩
        simp [liftSymMachState, List.getElem?_map, hgv, liftOptSymId_of_ne hns]

private theorem write_sym_reg_refines {n : Nat} {st st' : RSymMach} {rd : Std.U8} {v : Std.U32}
    (hStWF : SymMachStateWF n st) (hvLt : v.val < n) (hn : n < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.write_sym_reg st rd v = ok st') :
    liftSymMachState st' = writeSymReg (liftSymMachState st) rd.val v.val ∧
    SymMachStateWF n st' ∧
    st'.effects = st.effects := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.write_sym_reg at h
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO at h
  unfold writeSymReg V2ValidatorSpec.regZero
  have hru : (UScalar.cast .Usize rd).val = rd.val := u8_cast_usize_val rd
  by_cases h0 : rd = 0#u8
  · have h0b : (rd != 0#u8) = false := by rw [h0]; rfl
    have h0n : (rd.val != 0) = false := by rw [h0]; rfl
    simp only [h0b, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
    simp [h0n, hStWF]
  · have h0b : (rd != 0#u8) = true := by simp [bne, beq_false_of_ne h0]
    have h0n : (rd.val != 0) = true := bne_iff_ne.mpr (fun hv => h0 (UScalar.eq_of_val_eq hv))
    simp +zetaHave only [h0b, ↓reduceIte, lift, bind_ok] at h
    split at h
    · rename_i hlt
      have hlt' : rd.val < st.regs.val.length := by
        have : (UScalar.cast .Usize rd).val < (alloc.vec.Vec.len st.regs).val := hlt
        rw [hru, vec_len_val] at this; exact this
      rcases ok_bind_elim h with ⟨⟨_, back⟩, him, h⟩
      simp only [uncurry_apply_pair, ok.injEq] at h; subst h
      have ⟨_, _, hBack⟩ := vec_index_mut_ok him
      have hSet := hBack v; rw [hru] at hSet
      refine ⟨?_, hStWF.set_reg hSet (fun _ => hvLt), rfl⟩
      simp only [h0n, Bool.true_and, liftSymMachState, List.length_map, decide_eq_true hlt', ↓reduceIte]
      congr 1
      rw [hSet, List.map_set, liftOptSymId_of_lt (by omega)]
    · rename_i hge
      have hge' : ¬(rd.val < st.regs.val.length) := by
        intro hc; apply hge
        show (UScalar.cast .Usize rd).val < (alloc.vec.Vec.len st.regs).val
        rw [hru, vec_len_val]; exact hc
      simp only [ok.injEq] at h; subst h
      refine ⟨?_, hStWF, rfl⟩
      simp [h0n, liftSymMachState, hge']

private theorem clobber_caller_saved_at_spec :
    ∀ (n : Nat) (regs regs' : Slice Std.U32) (r : Std.Usize),
      regs.val.length = 32 →
      regs.val.length - r.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.clobber_caller_saved_at regs r = ok regs' →
      regs'.val.length = 32 ∧
      (∀ k, k < 32 →
        regs'.val[k]? =
          if k < r.val then regs.val[k]?
          else if isCallerSavedReg k then some magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM
          else regs.val[k]?)
  | 0, regs, regs', r, h32, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.clobber_caller_saved_at] at h
      have hge : r ≥ Slice.len regs := by show (Slice.len regs).val ≤ r.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      exact ⟨h32, fun k hk => by simp [show k < r.val by omega]⟩
  | n + 1, regs, regs', r, h32, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.clobber_caller_saved_at] at h
      have hlt : ¬(r ≥ Slice.len regs) := by show ¬((Slice.len regs).val ≤ r.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte, lift, bind_ok] at h
      rw [is_caller_saved_reg_spec, bind_ok] at h
      have hru : (UScalar.cast .U8 r).val = r.val := usize_cast_u8_val (by omega)
      rw [hru] at h
      cases hcs : isCallerSavedReg r.val with
      | true =>
          simp only [hcs, ↓reduceIte] at h
          rcases ok_bind_elim h with ⟨regs1, hupd, h⟩
          rcases ok_bind_elim h with ⟨r2, hr2, hrec⟩
          have ⟨_, hupdV⟩ := slice_update_ok hupd
          have hr2v : r2.val = r.val + 1 := uscalar_add_ok hr2
          have hlen1 : regs1.val.length = 32 := by rw [hupdV, List.length_set, h32]
          have ⟨hlen', hget⟩ := clobber_caller_saved_at_spec n regs1 regs' r2 hlen1 (by omega) hrec
          refine ⟨hlen', fun k hk => ?_⟩
          rw [hget k hk, hr2v, hupdV]
          by_cases hkr : k < r.val
          · have hlt1 : k < r.val + 1 := by omega
            have hne : r.val ≠ k := by omega
            simp [hkr, hlt1, List.getElem?_set_ne hne]
          · by_cases hkeq : k = r.val
            · subst hkeq
              have hlt1 : r.val < r.val + 1 := by omega
              have hltL : r.val < regs.val.length := by omega
              simp [hlt1, hcs, List.getElem?_set_self hltL]
            · have hge1 : ¬(k < r.val + 1) := by omega
              have hne : r.val ≠ k := by omega
              simp [hkr, hge1, List.getElem?_set_ne hne]
      | false =>
          simp only [hcs, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
          rcases ok_bind_elim h with ⟨r2, hr2, hrec⟩
          have hr2v : r2.val = r.val + 1 := uscalar_add_ok hr2
          have ⟨hlen', hget⟩ := clobber_caller_saved_at_spec n regs regs' r2 h32 (by omega) hrec
          refine ⟨hlen', fun k hk => ?_⟩
          rw [hget k hk, hr2v]
          by_cases hkr : k < r.val
          · simp [hkr, show k < r.val + 1 by omega]
          · by_cases hkeq : k = r.val
            · subst hkeq; simp [hcs]
            · simp [hkr, show ¬(k < r.val + 1) by omega]

private theorem clobber_caller_saved_list_eq {regs regs' : Slice Std.U32}
    (h32 : regs.val.length = 32)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.clobber_caller_saved_at regs 0#usize = ok regs') :
    regs'.val.length = 32 ∧
    regs'.val.map liftOptSymId = clobberCallerSaved (regs.val.map liftOptSymId) ∧
    (∀ arenaLen,
      (∀ (r : Nat) (x : Std.U32), regs.val[r]? = some x → x ≠ magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM → x.val < arenaLen) →
      (∀ (r : Nat) (x : Std.U32), regs'.val[r]? = some x → x ≠ magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM → x.val < arenaLen)) := by
  have ⟨hlen', hget⟩ := clobber_caller_saved_at_spec regs.val.length regs regs' 0#usize h32 (by simp) h
  have h0u : (0#usize).val = 0 := rfl
  simp only [h0u, Nat.not_lt_zero, ↓reduceIte] at hget
  refine ⟨hlen', ?_, ?_⟩
  · apply List.ext_getElem?
    intro k
    unfold clobberCallerSaved
    by_cases hk : k < 32
    · rw [List.getElem?_map, hget k hk]
      have hlenM : (regs.val.map liftOptSymId).length = 32 := by simp [h32]
      rw [List.getElem?_map, hlenM, List.getElem?_range hk]
      cases hcs : isCallerSavedReg k with
      | true => simp [hcs, liftOptSymId_no_sym]
      | false =>
          have hltR : k < regs.val.length := by omega
          simp [hcs, List.getElem?_eq_getElem hltR, List.getD_eq_getElem?_getD, List.getElem?_map]
    · have hge1 : regs'.val.length ≤ k := by omega
      have hge2 : (List.range (regs.val.map liftOptSymId).length).length ≤ k := by simp [h32]; omega
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
      rfl
  · intro arenaLen hwf r x hr hne
    by_cases hk : r < 32
    · rw [hget r hk] at hr
      split at hr
      · cases hr; exact absurd rfl hne
      · exact hwf r x hr hne
    · rw [List.getElem?_eq_none (by omega)] at hr; cases hr

private theorem extract_mem_offset_mono {a a' : RSymArena} {addr : Std.U32} {o : Option Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.extract_mem_offset a addr = ok (o, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.extract_mem_offset at h
  rcases get_sym32_spec a addr with ⟨nd, hnd, _⟩
  rw [hnd, bind_ok] at h
  cases nd with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
  | some s =>
      cases s with
      | MemBase =>
          rcases ok_bind_elim h with ⟨⟨_, a1⟩, hc, h⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
          exact c32_mono hc
      | Op rao lhs rhs =>
          cases rao with
          | Add =>
              dsimp only at h
              rcases get_sym32_spec a lhs with ⟨nd1, hnd1, _⟩
              rw [hnd1, bind_ok] at h
              cases nd1 with
              | none => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
              | some s1 =>
                  cases s1 <;> (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _)
          | _ => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
      | _ => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _

private theorem extract_mem_offset_refines {a a' : RSymArena} {addr : Std.U32} {o : Option Std.U32}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hBound : a'.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.extract_mem_offset a addr = ok (o, a')) :
    (match o with
     | some off => extractMemOffset (liftSym32Arena a) addr.val = some (liftSym32Arena a', off.val) ∧
                   Sym32ArenaWF (liftSym32Arena a') ∧ off.val < a'.nodes.val.length
     | none     => extractMemOffset (liftSym32Arena a) addr.val = none ∧ a' = a) ∧
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.extract_mem_offset at h
  rcases get_sym32_spec a addr with ⟨nd, hnd, hndEq⟩
  rw [hnd, bind_ok] at h
  unfold extractMemOffset
  rw [← hndEq]
  cases nd with
  | none =>
      simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, Nat.le_refl _⟩
  | some s =>
      cases s with
      | MemBase =>
          rcases ok_bind_elim h with ⟨⟨id, a1⟩, hc, h⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ⟨hEq, hWF1, hM, hLt⟩ := c32_wf_step hWF hBound hc
          have h0u32 : u32ToUInt32 0#u32 = 0 := rfl
          rw [h0u32] at hEq
          exact ⟨⟨by simp [liftSym32, ← hEq], hWF1, hLt⟩, hM⟩
      | Op rao lhs rhs =>
          cases rao with
          | Add =>
              dsimp only at h
              rcases get_sym32_spec a lhs with ⟨nd1, hnd1, hnd1Eq⟩
              rw [hnd1, bind_ok] at h
              simp only [Option.map_some, liftSym32, liftRvAluOp]
              rw [← hnd1Eq]
              cases nd1 with
              | none =>
                  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, Nat.le_refl _⟩
              | some s1 =>
                  cases s1 with
                  | MemBase =>
                      simp only [bind_ok, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      have hOpNode : (liftSym32Arena a)[addr.val]? = some (.op .add lhs.val rhs.val) := by
                        simpa [liftSym32, liftRvAluOp] using hndEq.symm
                      have ⟨_, hRhsLt⟩ := hWF addr.val .add lhs.val rhs.val hOpNode
                      have hAddrLt : addr.val < (liftSym32Arena a).length := (List.getElem?_eq_some_iff.mp hOpNode).1
                      have hRhsLt' : rhs.val < a.nodes.val.length := by
                        simp [liftSym32Arena] at hAddrLt; omega
                      exact ⟨⟨rfl, hWF, hRhsLt'⟩, Nat.le_refl _⟩
                  | _ =>
                      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, Nat.le_refl _⟩
          | _ =>
              simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              exact ⟨⟨rfl, rfl⟩, Nat.le_refl _⟩
      | _ =>
          simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨⟨rfl, rfl⟩, Nat.le_refl _⟩

private theorem find_callee_by_entry_at_spec (funcs : Slice RFuncPlan) (target : Std.U32)
    (hBound : funcs.val.length < 4294967295) :
    ∀ (n : Nat) (i : Std.Usize) (o : Option Std.U32),
      funcs.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.find_callee_by_entry_at funcs target i = ok o →
      o.map (fun x => x.val) =
        findCalleeByEntryAux ((funcs.val.drop i.val).map liftRv32iFuncPlan) target.val i.val
  | 0, i, o, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.find_callee_by_entry_at] at h
      have hge : i ≥ Slice.len funcs := by show (Slice.len funcs).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, o, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.find_callee_by_entry_at] at h
      have hlt : ¬(i ≥ Slice.len funcs) := by show ¬((Slice.len funcs).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨fp, hfp, h⟩
      have ⟨hlti, hgfp⟩ := slice_index_ok hfp
      rw [list_drop_cons hgfp]
      simp only [List.map_cons, findCalleeByEntryAux, liftRv32iFuncPlan]
      by_cases heq : fp.entry_idx = target
      · have heqv : (fp.entry_idx.val == target.val) = true := by rw [heq]; simp
        simp only [heq, ↓reduceIte, lift, bind_ok, ok.injEq] at h; subst h
        simp only [heqv, ↓reduceIte, Option.map_some, Option.some.injEq]
        exact usize_cast_u32_val (x := i) (by omega)
      · have hnev : (fp.entry_idx.val == target.val) = false :=
          beq_false_of_ne (fun hv => heq (UScalar.eq_of_val_eq hv))
        simp only [heq, ↓reduceIte, hnev, Bool.false_eq_true] at h ⊢
        rcases ok_bind_elim h with ⟨i2, hi2, hrec⟩
        have hi2v : i2.val = i.val + 1 := uscalar_add_ok hi2
        have hih := find_callee_by_entry_at_spec funcs target hBound n i2 o (by omega) hrec
        rwa [hi2v] at hih

private theorem func_arg_word_count_at_spec (f : magnetite_ir_v2.FunctionV2) (params : Slice Std.U32) :
    ∀ (n : Nat) (i : Std.Usize) (acc : Std.U32) (res : Std.U32),
      params.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.func_arg_word_count_at f params i acc = ok (some res) →
      ∃ tail, funcArgWordCount (liftFunctionV2 f) (u32sToNatList (params.val.drop i.val)) = some tail ∧
        res.val = acc.val + tail
  | 0, i, acc, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.func_arg_word_count_at] at h
      have hge : i ≥ Slice.len params := by show (Slice.len params).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Option.some.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨0, rfl, by omega⟩
  | n + 1, i, acc, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.func_arg_word_count_at] at h
      have hlt : ¬(i ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i2, hi2, h⟩
      simp +zetaHave only [lift, bind_ok] at h
      have ⟨_, hgi2⟩ := slice_index_ok hi2
      have hpv : (UScalar.cast .Usize i2).val = i2.val := u32_cast_usize_val i2
      split at h
      · simp only [ok.injEq] at h; cases h
      · rcases ok_bind_elim h with ⟨it, hit, h⟩
        have ⟨_, hgit⟩ := vec_index_ok hit; rw [hpv] at hgit
        rw [intTy_is_64_spec, bind_ok] at h
        have hadd : (if (liftIntTy it).is64 = true then ok 2#u32 else ok 1#u32) =
            ok (if (liftIntTy it).is64 then 2#u32 else 1#u32) := by cases (liftIntTy it).is64 <;> rfl
        rw [hadd, bind_ok] at h
        rcases ok_bind_elim h with ⟨i4, hi4, h⟩
        rcases ok_bind_elim h with ⟨i5, hi5, hrec⟩
        have hi4v : i4.val = i.val + 1 := uscalar_add_ok hi4
        have hi5v : i5.val = acc.val + (if (liftIntTy it).is64 then 2#u32 else 1#u32).val := uscalar_add_ok hi5
        have hAddV : (if (liftIntTy it).is64 then 2#u32 else 1#u32).val = if (liftIntTy it).is64 then 2 else 1 := by
          cases (liftIntTy it).is64 <;> rfl
        rcases func_arg_word_count_at_spec f params n i4 i5 res (by omega) hrec with ⟨tail, hfc, hresV⟩
        rw [list_drop_cons hgi2]
        simp only [u32sToNatList, List.map_cons, funcArgWordCount]
        have hvt : (liftFunctionV2 f).valueTypes[i2.val]? = some (liftIntTy it) := by
          simp [liftFunctionV2, List.getElem?_map, hgit]
        rw [hi4v] at hfc
        simp only [u32sToNatList] at hfc
        rw [hvt, hfc]
        exact ⟨(if (liftIntTy it).is64 then 2 else 1) + tail, rfl, by omega⟩

private theorem read_abi_call_args_at_mono (st : RSymMach) (startReg : Std.U8) (count : Std.U32) :
    ∀ (rem : Nat) (k : Std.U32) (a a' : RSymArena) (out : alloc.vec.Vec Std.U32)
      (res : Option (alloc.vec.Vec Std.U32)),
      count.val - k.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.read_abi_call_args_at a st startReg count k out = ok (res, a') →
      a.nodes.val.length ≤ a'.nodes.val.length
  | 0, k, a, a', out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.read_abi_call_args_at] at h
      have hge : k ≥ count := by show count.val ≤ k.val; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
  | rem + 1, k, a, a', out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.read_abi_call_args_at] at h
      have hlt : ¬(k ≥ count) := by show ¬(count.val ≤ k.val); omega
      simp only [hlt, ↓reduceIte, lift, bind_ok] at h
      rcases ok_bind_elim h with ⟨reg, _, h⟩
      rcases ok_bind_elim h with ⟨⟨o, a1⟩, hr, h⟩; simp only [uncurry_apply_pair] at h
      have hm1 := read_sym_reg_mono hr
      cases o with
      | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hm1
      | some s =>
          rcases ok_bind_elim h with ⟨out1, _, h⟩
          rcases ok_bind_elim h with ⟨k1, hk1, hrec⟩
          have hk1v : k1.val = k.val + 1 := uscalar_add_ok hk1
          exact Nat.le_trans hm1 (read_abi_call_args_at_mono st startReg count rem k1 a1 a' out1 res (by omega) hrec)

private theorem read_abi_call_args_at_refines (st : RSymMach) (startReg : Std.U8) (count : Std.U32)
    (hCntB : count.val < 256) :
    ∀ (rem : Nat) (k : Std.U32) (a a' : RSymArena) (out res : alloc.vec.Vec Std.U32),
      count.val - k.val = rem →
      Sym32ArenaWF (liftSym32Arena a) →
      SymMachStateWF a.nodes.val.length st →
      a'.nodes.val.length < 4294967295 →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.read_abi_call_args_at a st startReg count k out = ok (some res, a') →
      readAbiCallArgsAux (liftSym32Arena a) (liftSymMachState st) startReg.val rem k.val (u32sToNatList out.val) =
        some (liftSym32Arena a', u32sToNatList res.val) ∧
      Sym32ArenaWF (liftSym32Arena a') ∧
      a.nodes.val.length ≤ a'.nodes.val.length
  | 0, k, a, a', out, res, hrem, hWF, _, _, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.read_abi_call_args_at] at h
      have hge : k ≥ count := by show count.val ≤ k.val; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, hWF, Nat.le_refl _⟩
  | rem + 1, k, a, a', out, res, hrem, hWF, hStWF, hB, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.read_abi_call_args_at] at h
      have hlt : ¬(k ≥ count) := by show ¬(count.val ≤ k.val); omega
      simp only [hlt, ↓reduceIte, lift, bind_ok] at h
      rcases ok_bind_elim h with ⟨reg, hreg, h⟩
      rcases ok_bind_elim h with ⟨⟨o, a1⟩, hr, h⟩; simp only [uncurry_apply_pair] at h
      have hkv8 : (UScalar.cast .U8 k).val = k.val := u32_cast_u8_val (by omega)
      have hregV : reg.val = startReg.val + k.val := by rw [uscalar_add_ok hreg, hkv8]
      cases o with
      | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      | some s =>
          rcases ok_bind_elim h with ⟨out1, hout1, h⟩
          rcases ok_bind_elim h with ⟨k1, hk1, hrec⟩
          have hk1v : k1.val = k.val + 1 := uscalar_add_ok hk1
          have hout1v := vec_push_ok hout1
          have hmRec := read_abi_call_args_at_mono st startReg count rem k1 a1 a' out1 (some res) (by omega) hrec
          have ⟨⟨hrEq, hWF1, _⟩, hm1⟩ := read_sym_reg_refines hWF hStWF (by omega) hr
          have ⟨hih, hWF2, hm2⟩ := read_abi_call_args_at_refines st startReg count hCntB rem k1 a1 a' out1 res
            (by omega) hWF1 (hStWF.mono hm1) hB hrec
          unfold readAbiCallArgsAux
          rw [← hregV, hrEq]
          dsimp only
          have houtL : u32sToNatList out1.val = u32sToNatList out.val ++ [s.val] := by
            simp [u32sToNatList, hout1v]
          rw [hk1v, houtL] at hih
          exact ⟨hih, hWF2, Nat.le_trans hm1 hm2⟩

private theorem check_edge_jump_spec {prog : Slice RInstr} {startIdx endIdx targetStart moveEnd : Std.Usize}
    {jumpOk : Bool}
    (hEndB : endIdx.val < 2 ^ 32)
    (hTgtB : targetStart.val < 2 ^ 32)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_edge_jump prog startIdx endIdx targetStart = ok (moveEnd, jumpOk)) :
    (moveEnd.val, jumpOk) =
      checkEdgeJump (prog.val.map liftRv32iInstr) startIdx.val endIdx.val targetStart.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_edge_jump at h
  unfold checkEdgeJump
  by_cases hgt : endIdx > startIdx
  · have hgt' : endIdx.val > startIdx.val := hgt
    simp only [hgt, ↓reduceIte] at h
    simp only [hgt', ↓reduceIte]
    rcases ok_bind_elim h with ⟨last, hlast, h⟩
    have ⟨_, hlastV⟩ := uscalar_sub_ok hlast
    have h1u : (1#usize).val = 1 := rfl
    rw [h1u] at hlastV
    rcases ok_bind_elim h with ⟨ins, hins, h⟩
    have ⟨_, hgins⟩ := slice_index_ok hins
    rcases as_jal_zero_imm_spec ins with ⟨o, ho, hoEq⟩
    rw [ho, bind_ok] at h
    have hProgGet : (prog.val.map liftRv32iInstr)[endIdx.val - 1]? = some (liftRv32iInstr ins) := by
      rw [← hlastV, List.getElem?_map, hgins]; rfl
    rw [hProgGet]; dsimp only; rw [← hoEq]
    cases o with
    | none =>
        simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        simp only [Option.map_none, Prod.mk.injEq, true_and]
        apply Bool.eq_iff_iff.mpr; simp [uscalar_eq_iff, beq_iff_eq]
    | some imm21 =>
        simp only [lift, bind_ok] at h
        rcases sext21_spec imm21 with ⟨sx, hsx, hsxEq⟩
        rw [hsx, bind_ok] at h
        simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        have hLastCast : u32ToUInt32 (UScalar.cast .U32 last) = UInt32.ofNat (endIdx.val - 1) :=
          u32ToUInt32_ofNat_eq (by rw [usize_cast_u32_val (x := last) (by omega), hlastV])
        have hTgtCast : u32ToUInt32 (UScalar.cast .U32 targetStart) = UInt32.ofNat targetStart.val :=
          u32ToUInt32_ofNat_eq (usize_cast_u32_val (x := targetStart) hTgtB)
        have h4eq : u32ToUInt32 4#u32 = 4 := rfl
        have hDstEq : u32ToUInt32 (core.num.U32.wrapping_add (core.num.U32.wrapping_mul (UScalar.cast .U32 last) 4#u32) sx) =
            UInt32.ofNat (endIdx.val - 1) * 4 + sext21 (u32ToUInt32 imm21) := by
          rw [u32ToUInt32_wrapping_add, u32ToUInt32_wrapping_mul, hLastCast, h4eq, hsxEq]
        have hTgtMul : u32ToUInt32 (core.num.U32.wrapping_mul (UScalar.cast .U32 targetStart) 4#u32) =
            UInt32.ofNat targetStart.val * 4 := by
          rw [u32ToUInt32_wrapping_mul, hTgtCast, h4eq]
        simp only [Option.map_some, hlastV, Prod.mk.injEq, true_and]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, beq_iff_eq, ← u32ToUInt32_inj, hDstEq, hTgtMul]
  · have hle' : ¬(endIdx.val > startIdx.val) := hgt
    simp only [hgt, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    simp only [hle', ↓reduceIte, Prod.mk.injEq, true_and]
    apply Bool.eq_iff_iff.mpr; simp [uscalar_eq_iff, beq_iff_eq]

/-! ## 4. Machine Symbolic Execution Refinement (`sym_step_*` & `sym_exec_range_at`) -/

private theorem sym_step_rr_mono {a a' : RSymArena} {fp : RFuncPlan} {hasMem allowS11 b : Bool}
    {op : RAluOp} {rd rs1 rs2 : Std.U8} {st st' : RSymMach}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_rr a fp hasMem allowS11 op rd rs1 rs2 st =
      ok (b, a', st')) :
    a.nodes.val.length ≤ a'.nodes.val.length ∧ st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_rr at h
  rcases ok_bind_elim h with ⟨bw, _, h⟩
  cases bw with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨⟨o1, a1⟩, hr1, h⟩; simp only [uncurry_apply_pair] at h
      have hm1 := read_sym_reg_mono hr1
      cases o1 with
      | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      | some x =>
          rcases ok_bind_elim h with ⟨⟨o2, a2⟩, hr2, h⟩; simp only [uncurry_apply_pair] at h
          have hm2 := read_sym_reg_mono hr2
          cases o2 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_trans hm1 hm2, Nat.le_refl _⟩
          | some y =>
              rcases ok_bind_elim h with ⟨⟨v, a3⟩, hmk, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨st1, hwr, h⟩
              simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
              have hEff : st1.effects = st.effects := by
                unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.write_sym_reg at hwr
                split at hwr
                · simp +zetaHave only [lift, bind_ok] at hwr
                  split at hwr
                  · rcases ok_bind_elim hwr with ⟨⟨_, _⟩, _, hwr⟩
                    simp only [uncurry_apply_pair, ok.injEq] at hwr; subst hwr; rfl
                  · simp only [ok.injEq] at hwr; subst hwr; rfl
                · simp only [ok.injEq] at hwr; subst hwr; rfl
              exact ⟨Nat.le_trans hm1 (Nat.le_trans hm2 (mk_op32_mono hmk)), by rw [hEff]⟩

private theorem sym_step_rr_refines {a a' : RSymArena} {fp : RFuncPlan} {hasMem allowS11 : Bool}
    {op : RAluOp} {rd rs1 rs2 : Std.U8} {st st' : RSymMach}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hStWF : SymMachStateWF a.nodes.val.length st)
    (hBoundA : a'.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_rr a fp hasMem allowS11 op rd rs1 rs2 st =
      ok (true, a', st')) :
    symStepRR (liftSym32Arena a) (liftRv32iFuncPlan fp) hasMem allowS11 (liftRvAluOp op)
      rd.val rs1.val rs2.val (liftSymMachState st) = some (liftSym32Arena a', liftSymMachState st') ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    SymMachStateWF a'.nodes.val.length st' ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    st'.effects = st.effects := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_rr at h
  simp only [vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨bw, hbw, h⟩
  have hbwEq := reg_writable_spec rd fp.saved_regs.slice hasMem allowS11 bw hbw
  simp only [vec_slice_val] at hbwEq
  cases bw with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨⟨o1, a1⟩, hr1, h⟩; simp only [uncurry_apply_pair] at h
      cases o1 with
      | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      | some x =>
          rcases ok_bind_elim h with ⟨⟨o2, a2⟩, hr2, h⟩; simp only [uncurry_apply_pair] at h
          cases o2 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
          | some y =>
              rcases ok_bind_elim h with ⟨⟨v, a3⟩, hmk, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨st1, hwr, h⟩
              simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
              have hmMk := mk_op32_mono hmk
              have hm2 := read_sym_reg_mono hr2
              have ⟨⟨hr1Eq, hWF1, hxLt⟩, hm1⟩ := read_sym_reg_refines hWF hStWF (by omega) hr1
              have ⟨⟨hr2Eq, hWF2, hyLt⟩, _⟩ := read_sym_reg_refines hWF1 (hStWF.mono hm1) (by omega) hr2
              have ⟨hmkEq, hWF3, hm3, hvLt⟩ := mk_op32_refines hWF2 (by omega) hyLt hBoundA hmk
              have ⟨hwrEq, hStWF', hEff⟩ := write_sym_reg_refines (hStWF.mono (by omega)) hvLt hBoundA hwr
              unfold symStepRR
              have hWrT : regWritable rd.val (liftRv32iFuncPlan fp).savedRegs hasMem allowS11 = true := hbwEq.symm
              rw [hWrT]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hr1Eq]; dsimp only; rw [hr2Eq]; dsimp only; rw [← hmkEq, ← hwrEq]
              exact ⟨rfl, hWF3, hStWF', by omega, hEff⟩

private theorem sym_step_ri_mono {a a' : RSymArena} {fp : RFuncPlan} {hasMem allowS11 b : Bool}
    {op : RAluOp} {rd rs1 : Std.U8} {imm : Std.U32} {st st' : RSymMach}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_ri a fp hasMem allowS11 op rd rs1 imm st =
      ok (b, a', st')) :
    a.nodes.val.length ≤ a'.nodes.val.length ∧ st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_ri at h
  rcases ok_bind_elim h with ⟨bw, _, h⟩
  cases bw with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨⟨o1, a1⟩, hr1, h⟩; simp only [uncurry_apply_pair] at h
      have hm1 := read_sym_reg_mono hr1
      cases o1 with
      | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
      | some x =>
          rcases ok_bind_elim h with ⟨⟨ci, a2⟩, hc, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨v, a3⟩, hmk, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨st1, hwr, h⟩
          simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
          have hEff : st1.effects = st.effects := by
            unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.write_sym_reg at hwr
            split at hwr
            · simp +zetaHave only [lift, bind_ok] at hwr
              split at hwr
              · rcases ok_bind_elim hwr with ⟨⟨_, _⟩, _, hwr⟩
                simp only [uncurry_apply_pair, ok.injEq] at hwr; subst hwr; rfl
              · simp only [ok.injEq] at hwr; subst hwr; rfl
            · simp only [ok.injEq] at hwr; subst hwr; rfl
          exact ⟨Nat.le_trans hm1 (Nat.le_trans (c32_mono hc) (mk_op32_mono hmk)), by rw [hEff]⟩

private theorem sym_step_ri_refines {a a' : RSymArena} {fp : RFuncPlan} {hasMem allowS11 : Bool}
    {op : RAluOp} {rd rs1 : Std.U8} {imm : Std.U32} {st st' : RSymMach}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hStWF : SymMachStateWF a.nodes.val.length st)
    (hBoundA : a'.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_ri a fp hasMem allowS11 op rd rs1 imm st =
      ok (true, a', st')) :
    symStepRI (liftSym32Arena a) (liftRv32iFuncPlan fp) hasMem allowS11 (liftRvAluOp op)
      rd.val rs1.val (u32ToUInt32 imm) (liftSymMachState st) = some (liftSym32Arena a', liftSymMachState st') ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    SymMachStateWF a'.nodes.val.length st' ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    st'.effects = st.effects := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_ri at h
  simp only [vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨bw, hbw, h⟩
  have hbwEq := reg_writable_spec rd fp.saved_regs.slice hasMem allowS11 bw hbw
  simp only [vec_slice_val] at hbwEq
  cases bw with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨⟨o1, a1⟩, hr1, h⟩; simp only [uncurry_apply_pair] at h
      cases o1 with
      | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      | some x =>
          rcases ok_bind_elim h with ⟨⟨ci, a2⟩, hc, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨⟨v, a3⟩, hmk, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨st1, hwr, h⟩
          simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
          have hmMk := mk_op32_mono hmk
          have hmC := c32_mono hc
          have ⟨⟨hr1Eq, hWF1, hxLt⟩, hm1⟩ := read_sym_reg_refines hWF hStWF (by omega) hr1
          have ⟨hcEq, hWF2, _, hciLt⟩ := c32_wf_step hWF1 (by omega) hc
          have ⟨hmkEq, hWF3, hm3, hvLt⟩ := mk_op32_refines hWF2 (by omega) hciLt hBoundA hmk
          have ⟨hwrEq, hStWF', hEff⟩ := write_sym_reg_refines (hStWF.mono (by omega)) hvLt hBoundA hwr
          unfold symStepRI
          have hWrT : regWritable rd.val (liftRv32iFuncPlan fp).savedRegs hasMem allowS11 = true := hbwEq.symm
          rw [hWrT]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hr1Eq]; dsimp only; rw [← hcEq, ← hmkEq, ← hwrEq]
          exact ⟨rfl, hWF3, hStWF', by omega, hEff⟩

private theorem sym_step_mem_load_mono {a a' : RSymArena} {fp : RFuncPlan}
    {hasMem allowEff allowS11 signed b : Bool} {w : magnetite_ir_v2.MemWidth}
    {rd rs1 : Std.U8} {imm12 : Std.U32} {st st' : RSymMach}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_mem_load
      a fp hasMem allowEff allowS11 w signed rd rs1 imm12 st = ok (b, a', st')) :
    a.nodes.val.length ≤ a'.nodes.val.length ∧ st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_mem_load at h
  cases allowEff with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | true =>
      cases hasMem with
      | false => simp only [↓reduceIte, Bool.false_eq_true, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨bw, _, h⟩
          cases bw with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
          | true =>
              simp only [↓reduceIte] at h
              rcases ok_bind_elim h with ⟨⟨o1, a1⟩, hr1, h⟩; simp only [uncurry_apply_pair] at h
              have hm1 := read_sym_reg_mono hr1
              cases o1 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
              | some x =>
                  rcases ok_bind_elim h with ⟨_, _, h⟩
                  rcases ok_bind_elim h with ⟨⟨_, a2⟩, hc, h⟩; simp only [uncurry_apply_pair] at h
                  rcases ok_bind_elim h with ⟨⟨_, a3⟩, hmk, h⟩; simp only [uncurry_apply_pair] at h
                  rcases ok_bind_elim h with ⟨⟨o2, a4⟩, hex, h⟩; simp only [uncurry_apply_pair] at h
                  have hm14 := Nat.le_trans hm1 (Nat.le_trans (c32_mono hc) (Nat.le_trans (mk_op32_mono hmk) (extract_mem_offset_mono hex)))
                  cases o2 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm14, Nat.le_refl _⟩
                  | some o3 =>
                      simp +zetaHave only [lift, bind_ok] at h
                      rcases ok_bind_elim h with ⟨ve, hve, h⟩
                      rcases ok_bind_elim h with ⟨⟨_, a5⟩, hi, h⟩; simp only [uncurry_apply_pair] at h
                      rcases ok_bind_elim h with ⟨st1, hwr, h⟩
                      simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
                      have hEff : st1.effects = ve := by
                        unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.write_sym_reg at hwr
                        split at hwr
                        · simp +zetaHave only [lift, bind_ok] at hwr
                          split at hwr
                          · rcases ok_bind_elim hwr with ⟨⟨_, _⟩, _, hwr⟩
                            simp only [uncurry_apply_pair, ok.injEq] at hwr; subst hwr; rfl
                          · simp only [ok.injEq] at hwr; subst hwr; rfl
                        · simp only [ok.injEq] at hwr; subst hwr; rfl
                      refine ⟨Nat.le_trans hm14 (intern32_mono hi), ?_⟩
                      rw [hEff, vec_push_ok hve]; simp

private theorem sym_step_mem_load_refines {a a' : RSymArena} {fp : RFuncPlan}
    {hasMem allowEff allowS11 signed : Bool} {w : magnetite_ir_v2.MemWidth}
    {rd rs1 : Std.U8} {imm12 : Std.U32} {st st' : RSymMach}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hStWF : SymMachStateWF a.nodes.val.length st)
    (hBoundA : a'.nodes.val.length < 4294967295)
    (hBoundE : st'.effects.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_mem_load
      a fp hasMem allowEff allowS11 w signed rd rs1 imm12 st = ok (true, a', st')) :
    symStepMemLoad (liftSym32Arena a) (liftRv32iFuncPlan fp) hasMem allowEff allowS11
      (liftMemWidth w) signed rd.val rs1.val (u32ToUInt32 imm12) (liftSymMachState st) =
        some (liftSym32Arena a', liftSymMachState st') ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    SymMachStateWF a'.nodes.val.length st' ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_mem_load at h
  simp only [vec_deref_eq] at h
  cases allowEff with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  | true =>
      cases hasMem with
      | false => simp only [↓reduceIte, Bool.false_eq_true, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨bw, hbw, h⟩
          have hbwEq := reg_writable_spec rd fp.saved_regs.slice true allowS11 bw hbw
          simp only [vec_slice_val] at hbwEq
          cases bw with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
          | true =>
              simp only [↓reduceIte] at h
              rcases ok_bind_elim h with ⟨⟨o1, a1⟩, hr1, h⟩; simp only [uncurry_apply_pair] at h
              cases o1 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
              | some x =>
                  dsimp only at h
                  rcases sext12_spec imm12 with ⟨sx, hsx, hsxEq⟩
                  rw [hsx, bind_ok] at h
                  rcases ok_bind_elim h with ⟨⟨ci, a2⟩, hc, h⟩; simp only [uncurry_apply_pair] at h
                  rcases ok_bind_elim h with ⟨⟨ea, a3⟩, hmk, h⟩; simp only [uncurry_apply_pair] at h
                  rcases ok_bind_elim h with ⟨⟨o2, a4⟩, hex, h⟩; simp only [uncurry_apply_pair] at h
                  cases o2 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                  | some off =>
                      simp +zetaHave only [lift, bind_ok] at h
                      rcases ok_bind_elim h with ⟨ve, hve, h⟩
                      rcases ok_bind_elim h with ⟨⟨v1, a5⟩, hi, h⟩; simp only [uncurry_apply_pair] at h
                      rcases ok_bind_elim h with ⟨st1, hwr, h⟩
                      simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
                      have hmI := intern32_mono hi
                      have hmEx := extract_mem_offset_mono hex
                      have hmMk := mk_op32_mono hmk
                      have hmC := c32_mono hc
                      have ⟨⟨hr1Eq, hWF1, hxLt⟩, hm1⟩ := read_sym_reg_refines hWF hStWF (by omega) hr1
                      have ⟨hcEq, hWF2, _, hciLt⟩ := c32_wf_step hWF1 (by omega) hc
                      have ⟨hmkEq, hWF3, _, heaLt⟩ := mk_op32_refines hWF2 (by omega) hciLt (by omega) hmk
                      have ⟨⟨hexEq, hWF4, _⟩, _⟩ := extract_mem_offset_refines hWF3 (by omega) hex
                      have ⟨hiEq, hWF5, _, hv1Lt⟩ := intern32_wf_step hWF4 hBoundA hi
                      have ⟨hwrEq, hStWF', hEffEq⟩ := write_sym_reg_refines
                        ((hStWF.mono (by omega)).with_effects (effs := ve)) hv1Lt hBoundA hwr
                      have hveV := vec_push_ok hve
                      have hEffLen : st.effects.val.length < 4294967295 := by
                        rw [hEffEq, hveV] at hBoundE; simp at hBoundE; omega
                      have hkCast : (UScalar.cast .U32 (alloc.vec.Vec.len st.effects)).val = st.effects.val.length := by
                        rw [usize_cast_u32_val (by rw [vec_len_val]; omega), vec_len_val]
                      unfold symStepMemLoad
                      have hWrT : regWritable rd.val (liftRv32iFuncPlan fp).savedRegs true allowS11 = true := hbwEq.symm
                      rw [hWrT]; simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                      rw [hr1Eq]; dsimp only
                      rw [← hsxEq, ← hcEq]; dsimp only
                      dsimp only [liftRvAluOp] at hmkEq
                      rw [← hmkEq]; dsimp only
                      rw [hexEq]; dsimp only
                      have hiEq' : (liftSym32Arena a5, v1.val) =
                          arenaIntern32 (liftSym32Arena a4) (.effLo (liftSymMachState st).effects.length) := by
                        simpa [liftSym32, liftSymMachState, hkCast] using hiEq
                      rw [← hiEq']; dsimp only
                      have hStEff : liftSymMachState { st with effects := ve } =
                          { liftSymMachState st with
                            effects := (liftSymMachState st).effects ++
                              [.load32 (liftMemWidth w) signed off.val] } := by
                        simp [liftSymMachState, hveV, liftMachEffect]
                      rw [← hStEff, ← hwrEq]
                      exact ⟨rfl, hWF5, hStWF', by omega, by rw [hEffEq, hveV]; simp⟩

private theorem sym_step_lw_mono {a a' : RSymArena} {fp : RFuncPlan}
    {hasMem allowEff allowS11 b : Bool} {rd rs1 : Std.U8} {imm12 : Std.U32} {st st' : RSymMach}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_lw
      a fp hasMem allowEff allowS11 rd rs1 imm12 st = ok (b, a', st')) :
    a.nodes.val.length ≤ a'.nodes.val.length ∧ st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_lw at h
  rcases ok_bind_elim h with ⟨bw, _, h⟩
  cases bw with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | true =>
      simp only [↓reduceIte] at h
      split at h
      · split at h
        · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        · rcases ok_bind_elim h with ⟨_, _, h⟩
          split at h
          · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
          · rcases ok_bind_elim h with ⟨_, _, h⟩; simp +zetaHave only [lift, bind_ok] at h
            split at h
            · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
            · rcases ok_bind_elim h with ⟨_, _, h⟩
              split at h
              · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
              · rcases ok_bind_elim h with ⟨st1, hwr, h⟩
                simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
                have hEff : st1.effects = st.effects := by
                  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.write_sym_reg at hwr
                  split at hwr
                  · simp +zetaHave only [lift, bind_ok] at hwr
                    split at hwr
                    · rcases ok_bind_elim hwr with ⟨⟨_, _⟩, _, hwr⟩
                      simp only [uncurry_apply_pair, ok.injEq] at hwr; subst hwr; rfl
                    · simp only [ok.injEq] at hwr; subst hwr; rfl
                  · simp only [ok.injEq] at hwr; subst hwr; rfl
                exact ⟨Nat.le_refl _, by rw [hEff]⟩
      · exact sym_step_mem_load_mono h

private theorem sym_step_lw_refines {a a' : RSymArena} {fp : RFuncPlan}
    {hasMem allowEff allowS11 : Bool} {rd rs1 : Std.U8} {imm12 : Std.U32} {st st' : RSymMach}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hStWF : SymMachStateWF a.nodes.val.length st)
    (hBoundA : a'.nodes.val.length < 4294967295)
    (hBoundE : st'.effects.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_lw
      a fp hasMem allowEff allowS11 rd rs1 imm12 st = ok (true, a', st')) :
    symStepLw (liftSym32Arena a) (liftRv32iFuncPlan fp) hasMem allowEff allowS11
      rd.val rs1.val (u32ToUInt32 imm12) (liftSymMachState st) =
        some (liftSym32Arena a', liftSymMachState st') ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    SymMachStateWF a'.nodes.val.length st' ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_lw at h
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP at h
  simp only [vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨bw, hbw, h⟩
  have hbwEq := reg_writable_spec rd fp.saved_regs.slice hasMem allowS11 bw hbw
  simp only [vec_slice_val] at hbwEq
  cases bw with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  | true =>
      simp only [↓reduceIte] at h
      unfold symStepLw V2ValidatorSpec.regSp
      have hWrT : regWritable rd.val (liftRv32iFuncPlan fp).savedRegs hasMem allowS11 = true := hbwEq.symm
      rw [hWrT]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hsp : rs1 = 2#u8
      · have hspN : (rs1.val == 2) = true := by rw [hsp]; rfl
        simp only [hsp, ↓reduceIte] at h
        simp only [hspN, ↓reduceIte]
        split at h
        · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
        · rename_i hlt2048
          have hlt2048' : imm12.val < 2048 := by
            have : ¬((2048#u32).val ≤ imm12.val) := hlt2048
            have h2048 : (2048#u32).val = 2048 := rfl; omega
          rcases ok_bind_elim h with ⟨rem, hrem, h⟩
          have ⟨_, hremV⟩ := uscalar_rem_ok hrem
          have h4v : (4#u32).val = 4 := rfl; rw [h4v] at hremV
          split at h
          · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
          · rename_i hmod0
            have hmod0' : imm12.val % 4 = 0 := by have := uscalar_bne_false hmod0; have h0v : (0#u32).val = 0 := rfl; omega
            rcases ok_bind_elim h with ⟨q, hq, h⟩
            have ⟨_, hqV⟩ := uscalar_div_ok hq; rw [h4v] at hqV
            simp +zetaHave only [lift, bind_ok] at h
            have hqU : (UScalar.cast .Usize q).val = imm12.val / 4 := by rw [u32_cast_usize_val, hqV]
            split at h
            · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
            · rcases ok_bind_elim h with ⟨v, hv, h⟩
              have ⟨_, hgv⟩ := vec_index_ok hv; rw [hqU] at hgv
              by_cases hns : v = magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM
              · simp only [hns, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
              · simp only [hns, ↓reduceIte] at h
                rcases ok_bind_elim h with ⟨st1, hwr, h⟩
                simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
                have hvLt := hStWF.2.2 (imm12.val / 4) v hgv hns
                have ⟨hwrEq, hStWF', hEff⟩ := write_sym_reg_refines hStWF hvLt hBoundA hwr
                have hCondF : (decide ((u32ToUInt32 imm12).toNat ≥ 2048) || ((u32ToUInt32 imm12).toNat % 4 != 0)) = false := by
                  rw [u32ToUInt32_toNat]; simp [show ¬(imm12.val ≥ 2048) by omega, hmod0']
                simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
                have hSlot : (liftSymMachState st).spills[(u32ToUInt32 imm12).toNat / 4]? = some (some v.val) := by
                  rw [u32ToUInt32_toNat]
                  simp [liftSymMachState, List.getElem?_map, hgv, liftOptSymId_of_ne hns]
                rw [hSlot]; dsimp only; rw [← hwrEq]
                exact ⟨rfl, hWF, hStWF', Nat.le_refl _, by rw [hEff]⟩
      · have hspN : (rs1.val == 2) = false := beq_false_of_ne (fun hv => hsp (UScalar.eq_of_val_eq hv))
        simp only [hsp, ↓reduceIte] at h
        simp only [hspN, Bool.false_eq_true, ↓reduceIte]
        exact sym_step_mem_load_refines hWF hStWF hBoundA hBoundE h

private theorem sym_step_mem_store_mono {a a' : RSymArena} {hasMem allowEff b : Bool}
    {w : magnetite_ir_v2.MemWidth} {rs1 rs2 : Std.U8} {imm12 : Std.U32} {st st' : RSymMach}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_mem_store
      a hasMem allowEff w rs1 rs2 imm12 st = ok (b, a', st')) :
    a.nodes.val.length ≤ a'.nodes.val.length ∧ st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_mem_store at h
  cases allowEff with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | true =>
      cases hasMem with
      | false => simp only [↓reduceIte, Bool.false_eq_true, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨⟨o1, a1⟩, hr1, h⟩; simp only [uncurry_apply_pair] at h
          have hm1 := read_sym_reg_mono hr1
          cases o1 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
          | some x =>
              rcases ok_bind_elim h with ⟨⟨o2, a2⟩, hr2, h⟩; simp only [uncurry_apply_pair] at h
              have hm12 := Nat.le_trans hm1 (read_sym_reg_mono hr2)
              cases o2 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm12, Nat.le_refl _⟩
              | some y =>
                  rcases ok_bind_elim h with ⟨_, _, h⟩
                  rcases ok_bind_elim h with ⟨⟨_, a3⟩, hc, h⟩; simp only [uncurry_apply_pair] at h
                  rcases ok_bind_elim h with ⟨⟨_, a4⟩, hmk, h⟩; simp only [uncurry_apply_pair] at h
                  rcases ok_bind_elim h with ⟨⟨o3, a5⟩, hex, h⟩; simp only [uncurry_apply_pair] at h
                  have hm15 := Nat.le_trans hm12 (Nat.le_trans (c32_mono hc) (Nat.le_trans (mk_op32_mono hmk) (extract_mem_offset_mono hex)))
                  cases o3 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm15, Nat.le_refl _⟩
                  | some off =>
                      rcases ok_bind_elim h with ⟨ve, hve, h⟩
                      simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
                      exact ⟨hm15, by rw [vec_push_ok hve]; simp⟩

private theorem sym_step_mem_store_refines {a a' : RSymArena} {hasMem allowEff : Bool}
    {w : magnetite_ir_v2.MemWidth} {rs1 rs2 : Std.U8} {imm12 : Std.U32} {st st' : RSymMach}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hStWF : SymMachStateWF a.nodes.val.length st)
    (hBoundA : a'.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_mem_store
      a hasMem allowEff w rs1 rs2 imm12 st = ok (true, a', st')) :
    symStepMemStore (liftSym32Arena a) hasMem allowEff (liftMemWidth w)
      rs1.val rs2.val (u32ToUInt32 imm12) (liftSymMachState st) =
        some (liftSym32Arena a', liftSymMachState st') ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    SymMachStateWF a'.nodes.val.length st' ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_mem_store at h
  cases allowEff with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  | true =>
      cases hasMem with
      | false => simp only [↓reduceIte, Bool.false_eq_true, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨⟨o1, a1⟩, hr1, h⟩; simp only [uncurry_apply_pair] at h
          cases o1 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
          | some x =>
              rcases ok_bind_elim h with ⟨⟨o2, a2⟩, hr2, h⟩; simp only [uncurry_apply_pair] at h
              cases o2 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
              | some y =>
                  dsimp only at h
                  rcases sext12_spec imm12 with ⟨sx, hsx, hsxEq⟩
                  rw [hsx, bind_ok] at h
                  rcases ok_bind_elim h with ⟨⟨ci, a3⟩, hc, h⟩; simp only [uncurry_apply_pair] at h
                  rcases ok_bind_elim h with ⟨⟨ea, a4⟩, hmk, h⟩; simp only [uncurry_apply_pair] at h
                  rcases ok_bind_elim h with ⟨⟨o3, a5⟩, hex, h⟩; simp only [uncurry_apply_pair] at h
                  cases o3 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                  | some off =>
                      rcases ok_bind_elim h with ⟨ve, hve, h⟩
                      simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
                      have hmEx := extract_mem_offset_mono hex
                      have hmMk := mk_op32_mono hmk
                      have hmC := c32_mono hc
                      have hm2 := read_sym_reg_mono hr2
                      have ⟨⟨hr1Eq, hWF1, hxLt⟩, hm1⟩ := read_sym_reg_refines hWF hStWF (by omega) hr1
                      have ⟨⟨hr2Eq, hWF2, _⟩, _⟩ := read_sym_reg_refines hWF1 (hStWF.mono hm1) (by omega) hr2
                      have ⟨hcEq, hWF3, _, hciLt⟩ := c32_wf_step hWF2 (by omega) hc
                      have ⟨hmkEq, hWF4, _, _⟩ := mk_op32_refines hWF3 (by omega) hciLt (by omega) hmk
                      have ⟨⟨hexEq, hWF5, _⟩, _⟩ := extract_mem_offset_refines hWF4 hBoundA hex
                      have hveV := vec_push_ok hve
                      unfold symStepMemStore
                      simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                      rw [hr1Eq]; dsimp only; rw [hr2Eq]; dsimp only
                      dsimp only [liftRvAluOp] at hmkEq
                      rw [← hsxEq, ← hcEq]; dsimp only; rw [← hmkEq]; dsimp only; rw [hexEq]
                      refine ⟨?_, hWF5, (hStWF.mono (by omega)).with_effects, by omega, by rw [hveV]; simp⟩
                      simp [liftSymMachState, hveV, liftMachEffect]

private theorem sym_step_sw_mono {a a' : RSymArena} {hasMem allowEff b : Bool}
    {rs1 rs2 : Std.U8} {imm12 : Std.U32} {st st' : RSymMach}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_sw
      a hasMem allowEff rs1 rs2 imm12 st = ok (b, a', st')) :
    a.nodes.val.length ≤ a'.nodes.val.length ∧ st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_sw at h
  split at h
  · rcases ok_bind_elim h with ⟨⟨o, a1⟩, hr, h⟩; simp only [uncurry_apply_pair] at h
    have hm := read_sym_reg_mono hr
    cases o with
    | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm, Nat.le_refl _⟩
    | some x =>
        dsimp only at h
        split at h
        · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm, Nat.le_refl _⟩
        · rcases ok_bind_elim h with ⟨_, _, h⟩
          split at h
          · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm, Nat.le_refl _⟩
          · rcases ok_bind_elim h with ⟨_, _, h⟩; simp +zetaHave only [lift, bind_ok] at h
            split at h
            · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm, Nat.le_refl _⟩
            · rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩
              simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
              exact ⟨hm, Nat.le_refl _⟩
  · exact sym_step_mem_store_mono h

private theorem sym_step_sw_refines {a a' : RSymArena} {hasMem allowEff : Bool}
    {rs1 rs2 : Std.U8} {imm12 : Std.U32} {st st' : RSymMach}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hStWF : SymMachStateWF a.nodes.val.length st)
    (hBoundA : a'.nodes.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_sw
      a hasMem allowEff rs1 rs2 imm12 st = ok (true, a', st')) :
    symStepSw (liftSym32Arena a) hasMem allowEff rs1.val rs2.val (u32ToUInt32 imm12) (liftSymMachState st) =
      some (liftSym32Arena a', liftSymMachState st') ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    SymMachStateWF a'.nodes.val.length st' ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_sw at h
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP at h
  unfold symStepSw V2ValidatorSpec.regSp
  by_cases hsp : rs1 = 2#u8
  · have hspN : (rs1.val == 2) = true := by rw [hsp]; rfl
    simp only [hsp, ↓reduceIte] at h
    simp only [hspN, ↓reduceIte]
    rcases ok_bind_elim h with ⟨⟨o, a1⟩, hr, h⟩; simp only [uncurry_apply_pair] at h
    cases o with
    | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
    | some x =>
        dsimp only at h
        split at h
        · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
        · rename_i hlt2048
          have hlt2048' : imm12.val < 2048 := by
            have : ¬((2048#u32).val ≤ imm12.val) := hlt2048
            have h2048 : (2048#u32).val = 2048 := rfl; omega
          rcases ok_bind_elim h with ⟨rem, hrem, h⟩
          have ⟨_, hremV⟩ := uscalar_rem_ok hrem
          have h4v : (4#u32).val = 4 := rfl; rw [h4v] at hremV
          split at h
          · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
          · rename_i hmod0
            have hmod0' : imm12.val % 4 = 0 := by have := uscalar_bne_false hmod0; have h0v : (0#u32).val = 0 := rfl; omega
            rcases ok_bind_elim h with ⟨q, hq, h⟩
            have ⟨_, hqV⟩ := uscalar_div_ok hq; rw [h4v] at hqV
            simp +zetaHave only [lift, bind_ok] at h
            have hqU : (UScalar.cast .Usize q).val = imm12.val / 4 := by rw [u32_cast_usize_val, hqV]
            split at h
            · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
            · rename_i hltS
              have hltS' : imm12.val / 4 < st.spills.val.length := by
                have : ¬((alloc.vec.Vec.len st.spills).val ≤ (UScalar.cast .Usize q).val) := hltS
                rw [vec_len_val, hqU] at this; omega
              rcases ok_bind_elim h with ⟨⟨_, back⟩, him, h⟩
              simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl, rfl⟩
              have ⟨_, _, hBack⟩ := vec_index_mut_ok him
              have hSet := hBack x; rw [hqU] at hSet
              have ⟨⟨hrEq, hWF1, hxLt⟩, hm1⟩ := read_sym_reg_refines hWF hStWF hBoundA hr
              have hCondF : (decide ((u32ToUInt32 imm12).toNat ≥ 2048) || ((u32ToUInt32 imm12).toNat % 4 != 0)) = false := by
                rw [u32ToUInt32_toNat]; simp [show ¬(imm12.val ≥ 2048) by omega, hmod0']
              have hSlotF : ¬((u32ToUInt32 imm12).toNat / 4 ≥ (liftSymMachState st).spills.length) := by
                rw [u32ToUInt32_toNat]; simp [liftSymMachState]; omega
              rw [hrEq]; dsimp only
              simp only [hCondF, hSlotF, Bool.false_eq_true, ↓reduceIte]
              refine ⟨?_, hWF1, (hStWF.mono hm1).set_spill hSet (fun _ => hxLt), hm1, Nat.le_refl _⟩
              simp only [liftSymMachState, hSet, List.map_set, u32ToUInt32_toNat,
                liftOptSymId_of_lt (x := x) (by omega)]
  · have hspN : (rs1.val == 2) = false := beq_false_of_ne (fun hv => hsp (UScalar.eq_of_val_eq hv))
    simp only [hsp, ↓reduceIte] at h
    simp only [hspN, Bool.false_eq_true, ↓reduceIte]
    exact sym_step_mem_store_refines hWF hStWF hBoundA h

private theorem sym_step_call_mono {a a' : RSymArena} {m : magnetite_ir_v2.ModuleV2} {plan : RPlan}
    {progLen pcIdx : Std.Usize} {rd : Std.U8} {imm21 : Std.U32} {allowEff b : Bool} {st st' : RSymMach}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_call
      a m plan progLen pcIdx rd imm21 allowEff st = ok (b, a', st')) :
    a.nodes.val.length ≤ a'.nodes.val.length ∧ st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_call at h
  cases allowEff with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | true =>
      simp only [↓reduceIte] at h
      split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · simp only [lift, bind_ok] at h
        rcases ok_bind_elim h with ⟨_, _, h⟩
        rcases ok_bind_elim h with ⟨_, _, h⟩
        split at h
        · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        · rcases ok_bind_elim h with ⟨_, _, h⟩
          split at h
          · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
          · simp only [vec_deref_eq] at h
            rcases ok_bind_elim h with ⟨o, _, h⟩
            cases o with
            | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
            | some c =>
                simp +zetaHave only [] at h
                split at h
                · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
                · rcases ok_bind_elim h with ⟨fv, _, h⟩
                  rcases ok_bind_elim h with ⟨be, _, h⟩
                  cases be with
                  | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at h
                      rcases ok_bind_elim h with ⟨bv, _, h⟩
                      rcases ok_bind_elim h with ⟨o1, _, h⟩
                      cases o1 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
                      | some n =>
                          rcases ok_bind_elim h with ⟨⟨a0s, a1⟩, hr0, h⟩; simp only [uncurry_apply_pair] at h
                          have hm1 := read_sym_reg_mono hr0
                          rcases ok_bind_elim h with ⟨a0m, _, h⟩
                          split at h
                          · cases a0m with
                            | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
                            | true =>
                                simp only [↓reduceIte] at h
                                split at h
                                · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
                                · rcases ok_bind_elim h with ⟨⟨o2, a2⟩, hra, h⟩; simp only [uncurry_apply_pair] at h
                                  have hm12 := Nat.le_trans hm1 (read_abi_call_args_at_mono st _ n n.val 0#u32 a1 a2 _ o2 (by simp) hra)
                                  cases o2 with
                                  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm12, Nat.le_refl _⟩
                                  | some v =>
                                      simp +zetaHave only [alloc.vec.Vec.deref_mut, uncurry_apply_pair] at h
                                      rcases ok_bind_elim h with ⟨v1, hv1, h⟩
                                      rcases ok_bind_elim h with ⟨_, _, h⟩
                                      rcases ok_bind_elim h with ⟨⟨_, a3⟩, hi3, h⟩; simp only [uncurry_apply_pair] at h
                                      rcases ok_bind_elim h with ⟨⟨_, a4⟩, hi4, h⟩; simp only [uncurry_apply_pair] at h
                                      rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
                                      rcases ok_bind_elim h with ⟨_, _, h⟩
                                      rcases ok_bind_elim h with ⟨_, _, h⟩
                                      rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
                                      rcases h with ⟨_, rfl, rfl⟩
                                      exact ⟨Nat.le_trans hm12 (Nat.le_trans (intern32_mono hi3) (intern32_mono hi4)),
                                        by rw [vec_push_ok hv1]; simp⟩
                          · split at h
                            · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, Nat.le_refl _⟩
                            · rcases ok_bind_elim h with ⟨⟨o2, a2⟩, hra, h⟩; simp only [uncurry_apply_pair] at h
                              have hm12 := Nat.le_trans hm1 (read_abi_call_args_at_mono st _ n n.val 0#u32 a1 a2 _ o2 (by simp) hra)
                              cases o2 with
                              | none => simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm12, Nat.le_refl _⟩
                              | some v =>
                                  simp +zetaHave only [alloc.vec.Vec.deref_mut, uncurry_apply_pair] at h
                                  rcases ok_bind_elim h with ⟨v1, hv1, h⟩
                                  rcases ok_bind_elim h with ⟨_, _, h⟩
                                  rcases ok_bind_elim h with ⟨⟨_, a3⟩, hi3, h⟩; simp only [uncurry_apply_pair] at h
                                  rcases ok_bind_elim h with ⟨⟨_, a4⟩, hi4, h⟩; simp only [uncurry_apply_pair] at h
                                  rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
                                  rcases ok_bind_elim h with ⟨_, _, h⟩
                                  rcases ok_bind_elim h with ⟨_, _, h⟩
                                  rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨_, rfl, rfl⟩
                                  exact ⟨Nat.le_trans hm12 (Nat.le_trans (intern32_mono hi3) (intern32_mono hi4)),
                                    by rw [vec_push_ok hv1]; simp⟩

private theorem sym_step_call_refines {a a' : RSymArena} {m : magnetite_ir_v2.ModuleV2} {plan : RPlan}
    {progLen pcIdx : Std.Usize} {rd : Std.U8} {imm21 : Std.U32} {allowEff : Bool} {st st' : RSymMach}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hStWF : SymMachStateWF a.nodes.val.length st)
    (hFuncsB : plan.funcs.val.length < 4294967295)
    (hPcB : pcIdx.val < 2 ^ 32)
    (hBoundA : a'.nodes.val.length < 4294967295)
    (hBoundE : st'.effects.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_call
      a m plan progLen pcIdx rd imm21 allowEff st = ok (true, a', st')) :
    symStepCall (liftSym32Arena a) (liftModuleV2 m) (liftRv32iPlan plan) progLen.val pcIdx.val
      rd.val (u32ToUInt32 imm21) allowEff (liftSymMachState st) =
        some (liftSym32Arena a', liftSymMachState st') ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    SymMachStateWF a'.nodes.val.length st' ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_call at h
  cases allowEff with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  | true =>
      simp only [↓reduceIte] at h
      split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      · rename_i hrdRa
        have hrdRa' : rd.val = 1 := by
          have := uscalar_bne_false hrdRa
          unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_RA at this; exact this
        simp only [lift, bind_ok] at h
        rcases sext21_spec imm21 with ⟨sx, hsx, hsxEq⟩
        rw [hsx, bind_ok] at h
        rcases ok_bind_elim h with ⟨rem, hrem, h⟩
        have ⟨_, hremV⟩ := uscalar_rem_ok hrem
        have h4v : (4#u32).val = 4 := rfl; rw [h4v] at hremV
        split at h
        · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
        · rename_i hmod0
          have hmod0' : (core.num.U32.wrapping_add (core.num.U32.wrapping_mul (UScalar.cast .U32 pcIdx) 4#u32) sx).val % 4 = 0 := by
            have := uscalar_bne_false hmod0; have h0v : (0#u32).val = 0 := rfl; omega
          rcases ok_bind_elim h with ⟨tgt, htgt, h⟩
          have ⟨_, htgtV⟩ := uscalar_div_ok htgt; rw [h4v] at htgtV
          split at h
          · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
          · rename_i htgtLt
            have htgtLt' : tgt.val < progLen.val := by
              have : ¬(progLen.val ≤ (UScalar.cast .Usize tgt).val) := htgtLt
              rw [u32_cast_usize_val] at this; omega
            simp only [vec_deref_eq] at h
            rcases ok_bind_elim h with ⟨o, ho, h⟩
            cases o with
            | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
            | some c =>
                simp +zetaHave only [] at h
                split at h
                · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                · rcases ok_bind_elim h with ⟨fv, hfv, h⟩
                  have ⟨_, hgfv⟩ := vec_index_ok hfv; rw [u32_cast_usize_val] at hgfv
                  rcases ok_bind_elim h with ⟨be, hbe, h⟩
                  have hbeEq : be = fv.blocks.val.isEmpty := by
                    simp only [alloc.vec.Vec.is_empty,                       ok.injEq] at hbe
                    rw [← hbe]; cases hv : fv.blocks.val <;> simp [hv]
                  subst hbeEq
                  cases hEmp : fv.blocks.val.isEmpty with
                  | true => simp [hEmp] at h
                  | false =>
                      simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at h
                      rcases ok_bind_elim h with ⟨bv, hbv, h⟩
                      have ⟨_, hgbv⟩ := vec_index_ok hbv
                      have h0u : (0#usize).val = 0 := rfl; rw [h0u] at hgbv
                      rcases ok_bind_elim h with ⟨o1, ho1, h⟩
                      cases o1 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                      | some n =>
                          rcases func_arg_word_count_at_spec fv bv.params.slice bv.params.val.length 0#usize 0#u32 n (by simp) ho1
                            with ⟨argW, hArgW, hArgEq⟩
                          have h0u32 : (0#u32).val = 0 := rfl
                          simp only [vec_slice_val, h0u, List.drop_zero] at hArgW
                          have hnEq : n.val = argW := by omega
                          rcases ok_bind_elim h with ⟨⟨a0s, a1⟩, hr0, h⟩; simp only [uncurry_apply_pair] at h
                          rw [is_opt_mem_base_spec, bind_ok] at h
                          -- Common tail proof for both `hasMem = true` and `hasMem = false`
                          have hFinish : ∀ (startReg : Std.U8) (a2 : RSymArena) (v : alloc.vec.Vec Std.U32),
                              Sym32ArenaWF (liftSym32Arena a2) →
                              a.nodes.val.length ≤ a2.nodes.val.length →
                              ((do
                                let v1 ← alloc.vec.Vec.push st.effects
                                  (magnetite_ir_v2.magnetite_v2_validator.rv32i_val.MachEffect.Call c v)
                                let s3 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.clobber_caller_saved_at st.regs.slice 0#usize
                                let (eff_lo, arena3) ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.intern32 a2
                                  (magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Sym32.EffLo (UScalar.cast .U32 (alloc.vec.Vec.len st.effects)))
                                let (eff_hi, arena4) ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.intern32 arena3
                                  (magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Sym32.EffHi (UScalar.cast .U32 (alloc.vec.Vec.len st.effects)))
                                let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) ⟨s3⟩
                                  (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0)
                                let b1 ← magnetite_ir_v2.IntTy.is_64 fv.ret_ty
                                let i7 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.choose_u32 b1 eff_hi
                                  magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM
                                let (_, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
                                  (index_mut_back eff_lo) (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A1)
                                ok (true, arena4, { st with regs := index_mut_back1 i7, effects := v1 })) = ok (true, a', st')) →
                              (liftSym32Arena a', liftSymMachState st') =
                                (let k := (liftSymMachState st).effects.length
                                 let effs' := (liftSymMachState st).effects ++ [MachEffect.call c.val (u32sToNatList v.val)]
                                 let regs1 := clobberCallerSaved (liftSymMachState st).regs
                                 let (n3, effLo) := arenaIntern32 (liftSym32Arena a2) (.effLo k)
                                 let (n4, effHi) := arenaIntern32 n3 (.effHi k)
                                 let regs2 := regs1.set V2ValidatorSpec.regA0 (some effLo)
                                 let regs3 := regs2.set V2ValidatorSpec.regA1 (if (liftFunctionV2 fv).retTy.is64 then some effHi else none)
                                 (n4, { liftSymMachState st with regs := regs3, effects := effs' })) ∧
                              Sym32ArenaWF (liftSym32Arena a') ∧
                              SymMachStateWF a'.nodes.val.length st' ∧
                              a.nodes.val.length ≤ a'.nodes.val.length ∧
                              st.effects.val.length ≤ st'.effects.val.length := by
                            intro _ a2 v hWF2 hmA2 hTail
                            rcases ok_bind_elim hTail with ⟨v1, hv1, hTail⟩
                            rcases ok_bind_elim hTail with ⟨s3, hs3, hTail⟩
                            rcases ok_bind_elim hTail with ⟨⟨effLo, a3⟩, hi3, hTail⟩; simp only [uncurry_apply_pair] at hTail
                            rcases ok_bind_elim hTail with ⟨⟨effHi, a4⟩, hi4, hTail⟩; simp only [uncurry_apply_pair] at hTail
                            rcases ok_bind_elim hTail with ⟨⟨_, back0⟩, him0, hTail⟩; simp only [uncurry_apply_pair] at hTail
                            rw [intTy_is_64_spec, bind_ok, choose_u32_spec, bind_ok] at hTail
                            rcases ok_bind_elim hTail with ⟨⟨_, back1⟩, him1, hTail⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hTail
                            rcases hTail with ⟨_, rfl, rfl⟩
                            have hv1V := vec_push_ok hv1
                            have hEffLen : st.effects.val.length < 4294967295 := by
                              rw [hv1V] at hBoundE; simp at hBoundE; omega
                            have hkCast : (UScalar.cast .U32 (alloc.vec.Vec.len st.effects)).val = st.effects.val.length := by
                              rw [usize_cast_u32_val (by rw [vec_len_val]; omega), vec_len_val]
                            have hm4 := intern32_mono hi4
                            have ⟨hi3Eq, hWF3, hm3, hLoLt⟩ := intern32_wf_step hWF2 (by omega) hi3
                            have ⟨hi4Eq, hWF4, _, hHiLt⟩ := intern32_wf_step hWF3 hBoundA hi4
                            have ⟨hs3Len, hs3Map, hs3WF⟩ := clobber_caller_saved_list_eq hStWF.1 hs3
                            have ⟨_, _, hBack0⟩ := vec_index_mut_ok him0
                            have ⟨_, _, hBack1⟩ := vec_index_mut_ok him1
                            have hA0u : (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0).val = 10 := by
                              rw [u8_cast_usize_val]; unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0; rfl
                            have hA1u : (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A1).val = 11 := by
                              rw [u8_cast_usize_val]; unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A1; rfl
                            have hSet0 := hBack0 effLo; rw [hA0u] at hSet0
                            have hSet1 := hBack1 (if (liftIntTy fv.ret_ty).is64 then effHi else magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM)
                            rw [hA1u] at hSet1
                            have hStC : SymMachStateWF a4.nodes.val.length { st with regs := ⟨s3⟩ } :=
                              ⟨hs3Len, hs3WF a4.nodes.val.length (fun r x hr hne => Nat.lt_of_lt_of_le (hStWF.2.1 r x hr hne) (by omega)),
                               fun s x hs hne => Nat.lt_of_lt_of_le (hStWF.2.2 s x hs hne) (by omega)⟩
                            have hSt0 : SymMachStateWF a4.nodes.val.length { st with regs := back0 effLo } :=
                              hStC.set_reg hSet0 (fun _ => by omega)
                            have hSt1 : SymMachStateWF a4.nodes.val.length { st with regs := back1 _, effects := v1 } :=
                              (hSt0.set_reg hSet1 (fun hne => by
                                cases h64 : (liftIntTy fv.ret_ty).is64 with
                                | false => simp [h64] at hne
                                | true => exact hHiLt)).with_effects
                            have hi3Eq' : (liftSym32Arena a3, effLo.val) =
                                arenaIntern32 (liftSym32Arena a2) (.effLo (liftSymMachState st).effects.length) := by
                              simpa [liftSym32, liftSymMachState, hkCast] using hi3Eq
                            have hi4Eq' : (liftSym32Arena a4, effHi.val) =
                                arenaIntern32 (liftSym32Arena a3) (.effHi (liftSymMachState st).effects.length) := by
                              simpa [liftSym32, liftSymMachState, hkCast] using hi4Eq
                            refine ⟨?_, hWF4, hSt1, by omega, by rw [hv1V]; simp⟩
                            dsimp only
                            rw [← hi3Eq']; dsimp only; rw [← hi4Eq']; dsimp only
                            congr 1
                            simp only [liftSymMachState, hSet1, hSet0, hv1V, List.map_set, List.map_append,
                              List.map_singleton, liftMachEffect, liftFunctionV2, V2ValidatorSpec.regA0, V2ValidatorSpec.regA1]
                            have hs3M' : (alloc.vec.Vec.mk s3).val.map liftOptSymId = clobberCallerSaved (st.regs.val.map liftOptSymId) := hs3Map
                            rw [hs3M', liftOptSymId_of_lt (x := effLo) (by omega)]
                            by_cases h64 : (liftIntTy fv.ret_ty).is64 = true <;>
                              simp [h64, liftOptSymId_no_sym, liftOptSymId_of_lt (x := effHi) (by omega)]
                          -- Now unfold `symStepCall` and dispatch on `m.mem_size > 0#u32`
                          have hPcCast : u32ToUInt32 (UScalar.cast .U32 pcIdx) = UInt32.ofNat pcIdx.val :=
                            u32ToUInt32_ofNat_eq (usize_cast_u32_val (x := pcIdx) hPcB)
                          have h4u : u32ToUInt32 4#u32 = 4 := rfl
                          have hTgtBytes : u32ToUInt32 (core.num.U32.wrapping_add (core.num.U32.wrapping_mul (UScalar.cast .U32 pcIdx) 4#u32) sx) =
                              UInt32.ofNat pcIdx.val * 4 + sext21 (u32ToUInt32 imm21) := by
                            rw [u32ToUInt32_wrapping_add, u32ToUInt32_wrapping_mul, hPcCast, h4u, hsxEq]
                          have hTgtMod : (UInt32.ofNat pcIdx.val * 4 + sext21 (u32ToUInt32 imm21)).toNat % 4 = 0 := by
                            rw [← hTgtBytes, u32ToUInt32_toNat]; exact hmod0'
                          have hTgtDiv : (UInt32.ofNat pcIdx.val * 4 + sext21 (u32ToUInt32 imm21)).toNat / 4 = tgt.val := by
                            rw [← hTgtBytes, u32ToUInt32_toNat, htgtV]
                          have hFind := find_callee_by_entry_at_spec plan.funcs.slice tgt (by simpa using hFuncsB)
                            plan.funcs.val.length 0#usize (some c) (by simp) ho
                          simp only [vec_slice_val, h0u, List.drop_zero, Option.map_some] at hFind
                          have hFind' : findCalleeByEntry (liftRv32iPlan plan).funcs tgt.val = some c.val := hFind.symm
                          have hMf : (liftModuleV2 m).functions[c.val]? = some (liftFunctionV2 fv) := by
                            simp [liftModuleV2, List.getElem?_map, hgfv]
                          have hFb : (liftFunctionV2 fv).blocks[0]? = some (liftBlockV2 bv) := by
                            simp [liftFunctionV2, List.getElem?_map, hgbv]
                          unfold symStepCall V2ValidatorSpec.regRa
                          simp only [hrdRa', bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                          simp only [hTgtMod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hTgtDiv]
                          have hTgtGeF : ¬(tgt.val ≥ progLen.val) := by omega
                          simp only [hTgtGeF, ↓reduceIte, hFind', hMf, hFb]
                          have hArgW' : funcArgWordCount (liftFunctionV2 fv) (liftBlockV2 bv).params = some n.val := by
                            rw [hnEq]; exact hArgW
                          rw [hArgW']; dsimp only
                          have hA0Val : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0.val = 10 := by
                            unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0; rfl
                          have hA1Val : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A1.val = 11 := by
                            unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A1; rfl
                          by_cases hMem : m.mem_size > 0#u32
                          · have hMem' : (liftModuleV2 m).memSize > 0 := hMem
                            simp only [hMem, ↓reduceIte] at h
                            simp only [hMem', ↓reduceIte]
                            cases a0s with
                            | none => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
                            | some a0id =>
                                cases hmb : ((liftSym32Arena a1)[a0id.val]? == some Sym32.memBase) with
                                | false => simp only [hmb, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
                                | true =>
                                    simp only [hmb, ↓reduceIte] at h
                                    split at h
                                    · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                                    · rename_i hnLe7
                                      have hnLe7' : n.val ≤ 7 := by
                                        have : ¬((7#u32).val < n.val) := hnLe7
                                        have h7v : (7#u32).val = 7 := rfl; omega
                                      rcases ok_bind_elim h with ⟨⟨o2, a2⟩, hra, h⟩; simp only [uncurry_apply_pair] at h
                                      cases o2 with
                                      | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                                      | some v =>
                                          simp +zetaHave only [alloc.vec.Vec.deref_mut, uncurry_apply_pair] at h
                                          have hmA2End : a2.nodes.val.length ≤ a'.nodes.val.length := by
                                            rcases ok_bind_elim h with ⟨_, _, ht⟩
                                            rcases ok_bind_elim ht with ⟨_, _, ht⟩
                                            rcases ok_bind_elim ht with ⟨⟨_, a3⟩, hi3, ht⟩; simp only [uncurry_apply_pair] at ht
                                            rcases ok_bind_elim ht with ⟨⟨_, a4⟩, hi4, ht⟩; simp only [uncurry_apply_pair] at ht
                                            rcases ok_bind_elim ht with ⟨⟨_, _⟩, _, ht⟩; simp only [uncurry_apply_pair] at ht
                                            rcases ok_bind_elim ht with ⟨_, _, ht⟩
                                            rcases ok_bind_elim ht with ⟨_, _, ht⟩
                                            rcases ok_bind_elim ht with ⟨⟨_, _⟩, _, ht⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at ht
                                            rcases ht with ⟨_, rfl, _⟩; exact Nat.le_trans (intern32_mono hi3) (intern32_mono hi4)
                                          have hmRa := read_abi_call_args_at_mono st _ n n.val 0#u32 a1 a2 _ (some v) (by simp) hra
                                          have ⟨⟨hr0Eq, hWF1, _⟩, hm1⟩ := read_sym_reg_refines hWF hStWF (by omega) hr0
                                          have ⟨hraEq, hWF2, _⟩ := read_abi_call_args_at_refines st _ n (by omega)
                                            n.val 0#u32 a1 a2 _ v (by simp) hWF1 (hStWF.mono hm1) (by omega) hra
                                          have ⟨hFinEq, hWF4, hStWF', hmAll, hmEff⟩ := hFinish 0#u8 a2 v hWF2 (by omega) h
                                          rw [hA0Val] at hr0Eq
                                          change readSymReg (liftSym32Arena a) (liftSymMachState st) V2ValidatorSpec.regA0 = _ at hr0Eq
                                          rw [hr0Eq]; dsimp only
                                          simp only [hmb, decide_eq_true hnLe7', Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                          have hnil : u32sToNatList (alloc.vec.Vec.new Std.U32).val = [] := rfl
                                          rw [hA1Val, h0u32, hnil] at hraEq
                                          change readAbiCallArgsAux (liftSym32Arena a1) (liftSymMachState st) V2ValidatorSpec.regA1 n.val 0 [] = _ at hraEq
                                          rw [hraEq]; dsimp only
                                          exact ⟨by
  cases h3 : arenaIntern32 (liftSym32Arena a2) (.effLo (liftSymMachState st).effects.length) with
  | mk n3 effLo =>
    cases h4 : arenaIntern32 n3 (.effHi (liftSymMachState st).effects.length) with
    | mk n4 effHi =>
      simpa [h3, h4] using congrArg some hFinEq.symm, hWF4, hStWF', hmAll, hmEff⟩
                          · have hMem' : ¬((liftModuleV2 m).memSize > 0) := hMem
                            simp only [hMem, ↓reduceIte] at h
                            simp only [hMem', ↓reduceIte]
                            split at h
                            · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                            · rename_i hnLe8
                              have hnLe8' : n.val ≤ 8 := by
                                have : ¬((8#u32).val < n.val) := hnLe8
                                have h8v : (8#u32).val = 8 := rfl; omega
                              rcases ok_bind_elim h with ⟨⟨o2, a2⟩, hra, h⟩; simp only [uncurry_apply_pair] at h
                              cases o2 with
                              | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
                              | some v =>
                                  simp +zetaHave only [alloc.vec.Vec.deref_mut, uncurry_apply_pair] at h
                                  have hmA2End : a2.nodes.val.length ≤ a'.nodes.val.length := by
                                    rcases ok_bind_elim h with ⟨_, _, ht⟩
                                    rcases ok_bind_elim ht with ⟨_, _, ht⟩
                                    rcases ok_bind_elim ht with ⟨⟨_, a3⟩, hi3, ht⟩; simp only [uncurry_apply_pair] at ht
                                    rcases ok_bind_elim ht with ⟨⟨_, a4⟩, hi4, ht⟩; simp only [uncurry_apply_pair] at ht
                                    rcases ok_bind_elim ht with ⟨⟨_, _⟩, _, ht⟩; simp only [uncurry_apply_pair] at ht
                                    rcases ok_bind_elim ht with ⟨_, _, ht⟩
                                    rcases ok_bind_elim ht with ⟨_, _, ht⟩
                                    rcases ok_bind_elim ht with ⟨⟨_, _⟩, _, ht⟩; simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at ht
                                    rcases ht with ⟨_, rfl, _⟩; exact Nat.le_trans (intern32_mono hi3) (intern32_mono hi4)
                                  have hmRa := read_abi_call_args_at_mono st _ n n.val 0#u32 a1 a2 _ (some v) (by simp) hra
                                  have ⟨hr0Sp, hm1⟩ := read_sym_reg_refines hWF hStWF (by omega) hr0
                                  cases a0s with
                                  | none =>
                                      rcases hr0Sp with ⟨hr0Eq, haEq⟩
                                      rw [hA0Val] at hr0Eq
                                      have hWF1 : Sym32ArenaWF (liftSym32Arena a1) := haEq ▸ hWF
                                      have hStWF1 : SymMachStateWF a1.nodes.val.length st := haEq ▸ hStWF
                                      have ⟨hraEq, hWF2, _⟩ := read_abi_call_args_at_refines st _ n (by omega)
                                        n.val 0#u32 a1 a2 _ v (by simp) hWF1 hStWF1 (by omega) hra
                                      have ⟨hFinEq, hWF4, hStWF', hmAll, hmEff⟩ := hFinish 0#u8 a2 v hWF2 (by omega) h
                                      change readSymReg (liftSym32Arena a) (liftSymMachState st) V2ValidatorSpec.regA0 = none at hr0Eq
                                      rw [hr0Eq]; dsimp only
                                      simp only [decide_eq_true hnLe8', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                      have hnil : u32sToNatList (alloc.vec.Vec.new Std.U32).val = [] := rfl
                                      rw [hA0Val, h0u32, hnil, haEq] at hraEq
                                      change readAbiCallArgsAux (liftSym32Arena a) (liftSymMachState st) V2ValidatorSpec.regA0 n.val 0 [] = _ at hraEq
                                      rw [hraEq]; dsimp only
                                      exact ⟨by
  cases h3 : arenaIntern32 (liftSym32Arena a2) (.effLo (liftSymMachState st).effects.length) with
  | mk n3 effLo =>
    cases h4 : arenaIntern32 n3 (.effHi (liftSymMachState st).effects.length) with
    | mk n4 effHi =>
      simpa [h3, h4] using congrArg some hFinEq.symm, hWF4, hStWF', hmAll, hmEff⟩
                                  | some a0id =>
                                      rcases hr0Sp with ⟨hr0Eq, hWF1, _⟩
                                      rw [hA0Val] at hr0Eq
                                      have ⟨hraEq, hWF2, _⟩ := read_abi_call_args_at_refines st _ n (by omega)
                                        n.val 0#u32 a1 a2 _ v (by simp) hWF1 (hStWF.mono hm1) (by omega) hra
                                      have ⟨hFinEq, hWF4, hStWF', hmAll, hmEff⟩ := hFinish 0#u8 a2 v hWF2 (by omega) h
                                      change readSymReg (liftSym32Arena a) (liftSymMachState st) V2ValidatorSpec.regA0 = _ at hr0Eq
                                      rw [hr0Eq]; dsimp only
                                      simp only [decide_eq_true hnLe8', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                      have hnil : u32sToNatList (alloc.vec.Vec.new Std.U32).val = [] := rfl
                                      rw [hA0Val, h0u32, hnil] at hraEq
                                      change readAbiCallArgsAux (liftSym32Arena a1) (liftSymMachState st) V2ValidatorSpec.regA0 n.val 0 [] = _ at hraEq
                                      rw [hraEq]; dsimp only
                                      exact ⟨by
  cases h3 : arenaIntern32 (liftSym32Arena a2) (.effLo (liftSymMachState st).effects.length) with
  | mk n3 effLo =>
    cases h4 : arenaIntern32 n3 (.effHi (liftSymMachState st).effects.length) with
    | mk n4 effHi =>
      simpa [h3, h4] using congrArg some hFinEq.symm, hWF4, hStWF', hmAll, hmEff⟩

private theorem sym_step_instr_mono {a a' : RSymArena} {m : magnetite_ir_v2.ModuleV2} {plan : RPlan}
    {fp : RFuncPlan} {progLen pcIdx : Std.Usize} {ins : RInstr} {allowEff allowS11 b : Bool} {st st' : RSymMach}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_instr
      a m plan fp progLen pcIdx ins allowEff allowS11 st = ok (b, a', st')) :
    a.nodes.val.length ≤ a'.nodes.val.length ∧ st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_instr at h
  cases ins with
  | Add _ _ _ | Sub _ _ _ | Sll _ _ _ | Slt _ _ _ | Sltu _ _ _ | Xor _ _ _ | Srl _ _ _ | Sra _ _ _ | Or _ _ _ | And _ _ _ =>
      exact sym_step_rr_mono h
  | Addi _ _ _ | Slti _ _ _ | Sltiu _ _ _ | Xori _ _ _ | Ori _ _ _ | Andi _ _ _ =>
      rcases ok_bind_elim h with ⟨_, _, h⟩; exact sym_step_ri_mono h
  | Slli _ _ _ | Srli _ _ _ | Srai _ _ _ =>
      simp only [lift, bind_ok] at h; exact sym_step_ri_mono h
  | Lb _ _ _ | Lh _ _ _ | Lbu _ _ _ | Lhu _ _ _ =>
      exact sym_step_mem_load_mono h
  | Lw _ _ _ => exact sym_step_lw_mono h
  | Sb _ _ _ | Sh _ _ _ => exact sym_step_mem_store_mono h
  | Sw _ _ _ => exact sym_step_sw_mono h
  | Jal _ _ => exact sym_step_call_mono h
  | Lui _ _ =>
      rcases ok_bind_elim h with ⟨bw, _, h⟩
      cases bw with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | true =>
          simp only [↓reduceIte, lift, bind_ok] at h
          rcases ok_bind_elim h with ⟨⟨_, a1⟩, hc, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨st1, hwr, h⟩
          simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
          have hEff : st1.effects = st.effects := by
            unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.write_sym_reg at hwr
            split at hwr
            · simp +zetaHave only [lift, bind_ok] at hwr
              split at hwr
              · rcases ok_bind_elim hwr with ⟨⟨_, _⟩, _, hwr⟩
                simp only [uncurry_apply_pair, ok.injEq] at hwr; subst hwr; rfl
              · simp only [ok.injEq] at hwr; subst hwr; rfl
            · simp only [ok.injEq] at hwr; subst hwr; rfl
          exact ⟨c32_mono hc, by rw [hEff]⟩
  | _ =>
      simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem sym_step_instr_refines {a a' : RSymArena} {m : magnetite_ir_v2.ModuleV2} {plan : RPlan}
    {fp : RFuncPlan} {progLen pcIdx : Std.Usize} {ins : RInstr} {allowEff allowS11 : Bool} {st st' : RSymMach}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hStWF : SymMachStateWF a.nodes.val.length st)
    (hFuncsB : plan.funcs.val.length < 4294967295)
    (hPcB : pcIdx.val < 2 ^ 32)
    (hBoundA : a'.nodes.val.length < 4294967295)
    (hBoundE : st'.effects.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_instr
      a m plan fp progLen pcIdx ins allowEff allowS11 st = ok (true, a', st')) :
    symStepInstr (liftSym32Arena a) (liftModuleV2 m) (liftRv32iPlan plan) (liftRv32iFuncPlan fp)
      progLen.val pcIdx.val (liftRv32iInstr ins) allowEff allowS11 (liftSymMachState st) =
        some (liftSym32Arena a', liftSymMachState st') ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    SymMachStateWF a'.nodes.val.length st' ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_instr at h
  unfold symStepInstr
  have hMemEq : decide (m.mem_size > 0#u32) = decide ((liftModuleV2 m).memSize > 0) := by
    simp [liftModuleV2]
  cases ins with
  | Add rd rs1 rs2 | Sub rd rs1 rs2 | Sll rd rs1 rs2 | Slt rd rs1 rs2 | Sltu rd rs1 rs2
  | Xor rd rs1 rs2 | Srl rd rs1 rs2 | Sra rd rs1 rs2 | Or rd rs1 rs2 | And rd rs1 rs2 =>
      have ⟨h1, h2, h3, h4, h5⟩ := sym_step_rr_refines hWF hStWF hBoundA h
      exact ⟨by simpa [liftRv32iInstr, liftRvAluOp, liftModuleV2] using h1, h2, h3, h4, by rw [h5]⟩
  | Addi rd rs1 imm | Slti rd rs1 imm | Sltiu rd rs1 imm | Xori rd rs1 imm | Ori rd rs1 imm | Andi rd rs1 imm =>
      dsimp only at h
      rcases sext12_spec imm with ⟨sx, hsx, hsxEq⟩
      rw [hsx, bind_ok] at h
      have ⟨h1, h2, h3, h4, h5⟩ := sym_step_ri_refines hWF hStWF hBoundA h
      rw [hsxEq] at h1
      exact ⟨by simpa [liftRv32iInstr, liftRvAluOp, liftModuleV2] using h1, h2, h3, h4, by rw [h5]⟩
  | Slli rd rs1 shamt | Srli rd rs1 shamt | Srai rd rs1 shamt =>
      simp only [lift, bind_ok] at h
      have ⟨h1, h2, h3, h4, h5⟩ := sym_step_ri_refines hWF hStWF hBoundA h
      have hSh : u32ToUInt32 (UScalar.cast .U32 shamt &&& 31#u32) = UInt32.ofNat shamt.val &&& 31 := by
        rw [u32ToUInt32_and, u8_cast_u32_ofNat]; rfl
      rw [hSh] at h1
      exact ⟨by simpa [liftRv32iInstr, liftRvAluOp, liftModuleV2] using h1, h2, h3, h4, by rw [h5]⟩
  | Lb rd rs1 imm | Lh rd rs1 imm | Lbu rd rs1 imm | Lhu rd rs1 imm =>
      have ⟨h1, h2, h3, h4, h5⟩ := sym_step_mem_load_refines hWF hStWF hBoundA hBoundE h
      exact ⟨by simpa [liftRv32iInstr, liftMemWidth, liftModuleV2] using h1, h2, h3, h4, h5⟩
  | Lw rd rs1 imm =>
      have ⟨h1, h2, h3, h4, h5⟩ := sym_step_lw_refines hWF hStWF hBoundA hBoundE h
      exact ⟨by simpa [liftRv32iInstr, liftModuleV2] using h1, h2, h3, h4, h5⟩
  | Sb rs1 rs2 imm | Sh rs1 rs2 imm =>
      have ⟨h1, h2, h3, h4, h5⟩ := sym_step_mem_store_refines hWF hStWF hBoundA h
      exact ⟨by simpa [liftRv32iInstr, liftMemWidth, liftModuleV2] using h1, h2, h3, h4, h5⟩
  | Sw rs1 rs2 imm =>
      have ⟨h1, h2, h3, h4, h5⟩ := sym_step_sw_refines hWF hStWF hBoundA h
      exact ⟨by simpa [liftRv32iInstr, liftModuleV2] using h1, h2, h3, h4, h5⟩
  | Jal rd imm21 =>
      exact sym_step_call_refines hWF hStWF hFuncsB hPcB hBoundA hBoundE h
  | Lui rd imm =>
      simp only [vec_deref_eq] at h
      rcases ok_bind_elim h with ⟨bw, hbw, h⟩
      have hbwEq := reg_writable_spec rd fp.saved_regs.slice (decide (m.mem_size > 0#u32)) allowS11 bw hbw
      simp only [vec_slice_val] at hbwEq
      cases bw with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte, lift, bind_ok] at h
          rcases ok_bind_elim h with ⟨⟨v, a1⟩, hc, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨st1, hwr, h⟩
          simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
          have ⟨hcEq, hWF1, hm1, hvLt⟩ := c32_wf_step hWF hBoundA hc
          have ⟨hwrEq, hStWF', hEff⟩ := write_sym_reg_refines (hStWF.mono hm1) hvLt hBoundA hwr
          have hWrT : regWritable rd.val (liftRv32iFuncPlan fp).savedRegs (decide ((liftModuleV2 m).memSize > 0)) allowS11 = true := by
            rw [← hMemEq]; exact hbwEq.symm
          have hImm : u32ToUInt32 (imm &&& 4294963200#u32) = u32ToUInt32 imm &&& 0xFFFFF000 := by
            rw [u32ToUInt32_and]; rfl
          rw [hImm] at hcEq
          refine ⟨?_, hWF1, hStWF', hm1, by rw [hEff]⟩
          simp only [liftRv32iInstr, hWrT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [← hcEq, ← hwrEq]
  | Jalr _ _ _ | Beq _ _ _ | Bne _ _ _ | Blt _ _ _ | Bge _ _ _ | Bltu _ _ _ | Bgeu _ _ _ | Auipc _ _ =>
      simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1

private theorem sym_exec_range_at_mono (m : magnetite_ir_v2.ModuleV2) (plan : RPlan)
    (fp : RFuncPlan) (prog : Slice RInstr) (endIdx : Std.Usize) (allowEff allowS11 : Bool) :
    ∀ (rem : Nat) (cur : Std.Usize) (a a' : RSymArena) (st st' : RSymMach) (b : Bool),
      endIdx.val - cur.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_exec_range_at
        a m plan fp prog cur endIdx allowEff allowS11 st = ok (b, a', st') →
      a.nodes.val.length ≤ a'.nodes.val.length ∧ st.effects.val.length ≤ st'.effects.val.length
  | 0, cur, a, a', st, st', b, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_exec_range_at] at h
      have hge : cur ≥ endIdx := by show endIdx.val ≤ cur.val; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | rem + 1, cur, a, a', st, st', b, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_exec_range_at] at h
      have hlt : ¬(cur ≥ endIdx) := by show ¬(endIdx.val ≤ cur.val); omega
      simp +zetaHave only [hlt, ↓reduceIte] at h
      split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · rcases ok_bind_elim h with ⟨ins, _, h⟩
        rcases ok_bind_elim h with ⟨⟨b1, a1, st1⟩, hstep, h⟩; simp only [uncurry_apply_pair] at h
        have ⟨hmA1, hmE1⟩ := sym_step_instr_mono hstep
        cases b1 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hmA1, hmE1⟩
        | true =>
            simp only [↓reduceIte] at h
            rcases ok_bind_elim h with ⟨i2, hi2, hrec⟩
            have hi2v : i2.val = cur.val + 1 := uscalar_add_ok hi2
            have ⟨hmA2, hmE2⟩ := sym_exec_range_at_mono m plan fp prog endIdx allowEff allowS11 rem i2 a1 a' st1 st' b (by omega) hrec
            exact ⟨Nat.le_trans hmA1 hmA2, Nat.le_trans hmE1 hmE2⟩

private theorem sym_exec_range_at_refines (m : magnetite_ir_v2.ModuleV2) (plan : RPlan)
    (fp : RFuncPlan) (prog : Slice RInstr) (endIdx : Std.Usize) (allowEff allowS11 : Bool)
    (hFuncsB : plan.funcs.val.length < 4294967295)
    (hProgB : prog.val.length < 2 ^ 32) :
    ∀ (rem : Nat) (cur : Std.Usize) (a a' : RSymArena) (st st' : RSymMach),
      endIdx.val - cur.val = rem →
      Sym32ArenaWF (liftSym32Arena a) →
      SymMachStateWF a.nodes.val.length st →
      a'.nodes.val.length < 4294967295 →
      st'.effects.val.length < 4294967295 →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_exec_range_at
        a m plan fp prog cur endIdx allowEff allowS11 st = ok (true, a', st') →
      symExecRangeAux (liftModuleV2 m) (liftRv32iPlan plan) (liftRv32iFuncPlan fp)
        (prog.val.map liftRv32iInstr) allowEff allowS11 (liftSym32Arena a) cur.val rem (liftSymMachState st) =
          some (liftSym32Arena a', liftSymMachState st') ∧
      Sym32ArenaWF (liftSym32Arena a') ∧
      SymMachStateWF a'.nodes.val.length st' ∧
      a.nodes.val.length ≤ a'.nodes.val.length ∧
      st.effects.val.length ≤ st'.effects.val.length
  | 0, cur, a, a', st, st', hrem, hWF, hStWF, _, _, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_exec_range_at] at h
      have hge : cur ≥ endIdx := by show endIdx.val ≤ cur.val; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      exact ⟨rfl, hWF, hStWF, Nat.le_refl _, Nat.le_refl _⟩
  | rem + 1, cur, a, a', st, st', hrem, hWF, hStWF, hBA, hBE, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_exec_range_at] at h
      have hlt : ¬(cur ≥ endIdx) := by show ¬(endIdx.val ≤ cur.val); omega
      simp +zetaHave only [hlt, ↓reduceIte] at h
      split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      · rcases ok_bind_elim h with ⟨ins, hins, h⟩
        have ⟨hltCur, hgins⟩ := slice_index_ok hins
        rcases ok_bind_elim h with ⟨⟨b1, a1, st1⟩, hstep, h⟩; simp only [uncurry_apply_pair] at h
        cases b1 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
        | true =>
            simp only [↓reduceIte] at h
            rcases ok_bind_elim h with ⟨i2, hi2, hrec⟩
            have hi2v : i2.val = cur.val + 1 := uscalar_add_ok hi2
            have ⟨hmA2, hmE2⟩ := sym_exec_range_at_mono m plan fp prog endIdx allowEff allowS11 rem i2 a1 a' st1 st' true (by omega) hrec
            have ⟨hStpEq, hWF1, hStWF1, hmA1, hmE1⟩ := sym_step_instr_refines hWF hStWF hFuncsB (by omega) (by omega) (by omega) hstep
            have ⟨hRecEq, hWF2, hStWF2, _, _⟩ := sym_exec_range_at_refines m plan fp prog endIdx allowEff allowS11
              hFuncsB hProgB rem i2 a1 a' st1 st' (by omega) hWF1 hStWF1 hBA hBE hrec
            unfold symExecRangeAux
            have hGetM : (prog.val.map liftRv32iInstr)[cur.val]? = some (liftRv32iInstr ins) := by
              simp [List.getElem?_map, hgins]
            rw [hGetM]; dsimp only
            have hLenM : (prog.val.map liftRv32iInstr).length = (Slice.len prog).val := by simp
            rw [hLenM, hStpEq]; dsimp only
            rw [hi2v] at hRecEq
            exact ⟨hRecEq, hWF2, hStWF2, Nat.le_trans hmA1 hmA2, Nat.le_trans hmE1 hmE2⟩

private theorem sym_step_instr_no_eff {a a' : RSymArena} {m : magnetite_ir_v2.ModuleV2}
    {plan : RPlan} {fp : RFuncPlan} {progLen pcIdx : Std.Usize} {ins : RInstr}
    {allowS11 : Bool} {st st' : RSymMach}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_instr
      a m plan fp progLen pcIdx ins false allowS11 st = ok (true, a', st')) :
    st'.effects = st.effects := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_instr at h
  cases ins with
  | Add _ _ _ | Sub _ _ _ | Sll _ _ _ | Slt _ _ _ | Sltu _ _ _
  | Xor _ _ _ | Srl _ _ _ | Sra _ _ _ | Or _ _ _ | And _ _ _ =>
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_rr at h
      rcases ok_bind_elim h with ⟨bw, _, h⟩
      cases bw with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨⟨o1, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
          cases o1 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
          | some _ =>
              rcases ok_bind_elim h with ⟨⟨o2, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
              cases o2 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
              | some _ =>
                  rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
                  rcases ok_bind_elim h with ⟨st1, hwr, h⟩
                  simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, rfl⟩
                  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.write_sym_reg at hwr
                  split at hwr
                  · simp only [lift, bind_ok] at hwr
                    split at hwr
                    · rcases ok_bind_elim hwr with ⟨⟨_, _⟩, _, hwr⟩
                      simp only [uncurry_apply_pair, ok.injEq] at hwr; subst hwr; rfl
                    · simp only [ok.injEq] at hwr; subst hwr; rfl
                  · simp only [ok.injEq] at hwr; subst hwr; rfl
  | Addi _ _ _ | Slti _ _ _ | Sltiu _ _ _ | Xori _ _ _ | Ori _ _ _ | Andi _ _ _ =>
      dsimp only at h
      rcases ok_bind_elim h with ⟨_, _, h⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_ri at h
      rcases ok_bind_elim h with ⟨bw, _, h⟩
      cases bw with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨⟨o1, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
          cases o1 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
          | some _ =>
              rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨st1, hwr, h⟩
              simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, rfl⟩
              unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.write_sym_reg at hwr
              split at hwr
              · simp only [lift, bind_ok] at hwr
                split at hwr
                · rcases ok_bind_elim hwr with ⟨⟨_, _⟩, _, hwr⟩
                  simp only [uncurry_apply_pair, ok.injEq] at hwr; subst hwr; rfl
                · simp only [ok.injEq] at hwr; subst hwr; rfl
              · simp only [ok.injEq] at hwr; subst hwr; rfl
  | Slli _ _ _ | Srli _ _ _ | Srai _ _ _ =>
      simp only [lift, bind_ok] at h
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_ri at h
      rcases ok_bind_elim h with ⟨bw, _, h⟩
      cases bw with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨⟨o1, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
          cases o1 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
          | some _ =>
              rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨st1, hwr, h⟩
              simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, rfl⟩
              unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.write_sym_reg at hwr
              split at hwr
              · simp only [lift, bind_ok] at hwr
                split at hwr
                · rcases ok_bind_elim hwr with ⟨⟨_, _⟩, _, hwr⟩
                  simp only [uncurry_apply_pair, ok.injEq] at hwr; subst hwr; rfl
                · simp only [ok.injEq] at hwr; subst hwr; rfl
              · simp only [ok.injEq] at hwr; subst hwr; rfl
  | Lb _ _ _ | Lh _ _ _ | Lbu _ _ _ | Lhu _ _ _ =>
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_mem_load at h
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  | Lw _ _ _ =>
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_lw at h
      rcases ok_bind_elim h with ⟨bw, _, h⟩
      cases bw with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          split at h
          · split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
            rcases ok_bind_elim h with ⟨_, _, h⟩
            split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
            rcases ok_bind_elim h with ⟨_, _, h⟩; simp only [lift, bind_ok] at h
            split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
            rcases ok_bind_elim h with ⟨_, _, h⟩
            split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
            rcases ok_bind_elim h with ⟨st1, hwr, h⟩
            simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, rfl⟩
            unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.write_sym_reg at hwr
            split at hwr
            · simp only [lift, bind_ok] at hwr
              split at hwr
              · rcases ok_bind_elim hwr with ⟨⟨_, _⟩, _, hwr⟩
                simp only [uncurry_apply_pair, ok.injEq] at hwr; subst hwr; rfl
              · simp only [ok.injEq] at hwr; subst hwr; rfl
            · simp only [ok.injEq] at hwr; subst hwr; rfl
          · unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_mem_load at h
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  | Sb _ _ _ | Sh _ _ _ =>
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_mem_store at h
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  | Sw _ _ _ =>
      dsimp only at h
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_sw at h
      split at h
      · rcases ok_bind_elim h with ⟨⟨o1, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
        cases o1 with
        | none => simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
        | some _ =>
            dsimp only at h
            split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
            rcases ok_bind_elim h with ⟨_, _, h⟩
            split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
            rcases ok_bind_elim h with ⟨_, _, h⟩; simp only [lift, bind_ok] at h
            split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
            rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, _, rfl⟩; rfl
      · unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_mem_store at h
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  | Jal _ _ =>
      unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_step_call at h
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  | Lui _ _ =>
      rcases ok_bind_elim h with ⟨bw, _, h⟩
      cases bw with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte, lift, bind_ok] at h
          rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨st1, hwr, h⟩
          simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, rfl⟩
          unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.write_sym_reg at hwr
          split at hwr
          · simp only [lift, bind_ok] at hwr
            split at hwr
            · rcases ok_bind_elim hwr with ⟨⟨_, _⟩, _, hwr⟩
              simp only [uncurry_apply_pair, ok.injEq] at hwr; subst hwr; rfl
            · simp only [ok.injEq] at hwr; subst hwr; rfl
          · simp only [ok.injEq] at hwr; subst hwr; rfl
  | Jalr _ _ _ | Beq _ _ _ | Bne _ _ _ | Blt _ _ _ | Bge _ _ _ | Bltu _ _ _ | Bgeu _ _ _ | Auipc _ _ =>
      simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1

private theorem sym_exec_range_at_no_eff (m : magnetite_ir_v2.ModuleV2) (plan : RPlan)
    (fp : RFuncPlan) (prog : Slice RInstr) (endIdx : Std.Usize) (allowS11 : Bool) :
    ∀ (rem : Nat) (cur : Std.Usize) (a a' : RSymArena) (st st' : RSymMach),
      endIdx.val - cur.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_exec_range_at
        a m plan fp prog cur endIdx false allowS11 st = ok (true, a', st') →
      st'.effects = st.effects
  | 0, cur, a, a', st, st', hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_exec_range_at] at h
      have hge : cur ≥ endIdx := by show endIdx.val ≤ cur.val; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, _, rfl⟩; rfl
  | rem + 1, cur, a, a', st, st', hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_exec_range_at] at h
      have hlt : ¬(cur ≥ endIdx) := by show ¬(endIdx.val ≤ cur.val); omega
      simp +zetaHave only [hlt, ↓reduceIte] at h
      split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      · rcases ok_bind_elim h with ⟨ins, _, h⟩
        rcases ok_bind_elim h with ⟨⟨b1, a1, st1⟩, hstep, h⟩; simp only [uncurry_apply_pair] at h
        cases b1 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
        | true =>
            simp only [↓reduceIte] at h
            rcases ok_bind_elim h with ⟨i2, hi2, hrec⟩
            have hi2v : i2.val = cur.val + 1 := uscalar_add_ok hi2
            have he1 := sym_step_instr_no_eff hstep
            have he2 := sym_exec_range_at_no_eff m plan fp prog endIdx allowS11 rem i2 a1 a' st1 st' (by omega) hrec
            rw [he2, he1]

/-! ## 5. Locations, Edges, Prologue/Epilogue, Blocks & Functions -/

private theorem check_loc_valid_spec (loc : RValLoc) (ty : magnetite_ir_v2.IntTy)
    (fp : RFuncPlan) (hasMem b : Bool)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_loc_valid loc ty fp hasMem = ok b) :
    b = checkLocValid (liftValLoc loc) (liftIntTy ty) (liftRv32iFuncPlan fp) hasMem := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_loc_valid at h
  rw [intTy_is_64_spec, bind_ok] at h
  unfold checkLocValid
  have hRZ : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO.val = V2ValidatorSpec.regZero := by
    unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO V2ValidatorSpec.regZero; rfl
  cases loc with
  | Reg32 r =>
      cases h64 : (liftIntTy ty).is64 with
      | true => simp only [h64, ↓reduceIte, ok.injEq] at h; subst h; rfl
      | false =>
          simp only [h64, Bool.false_eq_true, ↓reduceIte, vec_deref_eq] at h ⊢
          by_cases hz : r = magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO
          · have hzv : (r.val != V2ValidatorSpec.regZero) = false := by rw [hz, hRZ]; rfl
            simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
            simp [liftValLoc, hzv]
          · have hzb : (r != magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO) = true := bne_iff_ne.mpr hz
            have hzv : (r.val != V2ValidatorSpec.regZero) = true := bne_iff_ne.mpr (fun he => hz (UScalar.eq_of_val_eq (he.trans hRZ.symm)))
            simp only [hzb, ↓reduceIte] at h
            have hwr := reg_writable_spec r fp.saved_regs.slice hasMem false b h
            simp only [vec_slice_val] at hwr
            simp [liftValLoc, liftRv32iFuncPlan, hzv, hwr]
  | Spill32 s =>
      cases h64 : (liftIntTy ty).is64 with
      | true => simp only [h64, ↓reduceIte, ok.injEq] at h; subst h; rfl
      | false =>
          simp only [h64, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
          simp [liftValLoc, liftRv32iFuncPlan]; rfl
  | Reg64 rlo rhi =>
      cases h64 : (liftIntTy ty).is64 with
      | false => simp only [h64, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; rfl
      | true =>
          simp only [h64, ↓reduceIte, vec_deref_eq] at h ⊢
          by_cases hz1 : rlo = magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO
          · have hz1v : (rlo.val != V2ValidatorSpec.regZero) = false := by rw [hz1, hRZ]; rfl
            simp only [hz1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
            simp [liftValLoc, hz1v]
          · have hz1b : (rlo != magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO) = true := bne_iff_ne.mpr hz1
            have hz1v : (rlo.val != V2ValidatorSpec.regZero) = true := bne_iff_ne.mpr (fun he => hz1 (UScalar.eq_of_val_eq (he.trans hRZ.symm)))
            simp only [hz1b, ↓reduceIte] at h
            by_cases hz2 : rhi = magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO
            · have hz2v : (rhi.val != V2ValidatorSpec.regZero) = false := by rw [hz2, hRZ]; rfl
              simp only [hz2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
              simp [liftValLoc, hz1v, hz2v]
            · have hz2b : (rhi != magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO) = true := bne_iff_ne.mpr hz2
              have hz2v : (rhi.val != V2ValidatorSpec.regZero) = true := bne_iff_ne.mpr (fun he => hz2 (UScalar.eq_of_val_eq (he.trans hRZ.symm)))
              simp only [hz2b, ↓reduceIte] at h
              by_cases hne : rlo = rhi
              · have hnev : (rlo.val != rhi.val) = false := by rw [hne]; simp
                simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
                simp [liftValLoc, hz1v, hz2v, hnev]
              · have hneb : (rlo != rhi) = true := bne_iff_ne.mpr hne
                have hnev : (rlo.val != rhi.val) = true := bne_iff_ne.mpr (fun he => hne (UScalar.eq_of_val_eq he))
                simp only [hneb, ↓reduceIte] at h
                rcases ok_bind_elim h with ⟨b1, hb1, h⟩
                have hwr1 := reg_writable_spec rlo fp.saved_regs.slice hasMem false b1 hb1
                simp only [vec_slice_val] at hwr1
                cases b1 with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
                    simp [liftValLoc, liftRv32iFuncPlan, hz1v, hz2v, hnev, ← hwr1]
                | true =>
                    simp only [↓reduceIte] at h
                    have hwr2 := reg_writable_spec rhi fp.saved_regs.slice hasMem false b h
                    simp only [vec_slice_val] at hwr2
                    simp [liftValLoc, liftRv32iFuncPlan, hz1v, hz2v, hnev, ← hwr1, hwr2]
  | Spill64 s =>
      cases h64 : (liftIntTy ty).is64 with
      | false => simp only [h64, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; rfl
      | true =>
          simp only [h64, ↓reduceIte] at h
          rcases ok_bind_elim h with ⟨i1, hi1, h⟩
          have hi1v : i1.val = s.val + 1 := uscalar_add_ok hi1
          simp only [ok.injEq] at h; subst h
          simp only [liftValLoc, liftRv32iFuncPlan]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          show i1.val < fp.spill_slots.val ↔ decide (s.val + 1 < fp.spill_slots.val) = true
          rw [decide_eq_true_eq, hi1v]

private theorem init_param_locs_at_mono (f : magnetite_ir_v2.FunctionV2) (fp : RFuncPlan)
    (params : Slice Std.U32) (locs : Slice RValLoc) (hasMem : Bool) :
    ∀ (rem : Nat) (i : Std.Usize) (a a' : RSymArena) (st st' : RSymMach) (b : Bool),
      params.val.length - i.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.init_param_locs_at a f fp params locs hasMem i st =
        ok (b, a', st') →
      a.nodes.val.length ≤ a'.nodes.val.length ∧ st'.effects = st.effects
  | 0, i, a, a', st, st', b, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.init_param_locs_at] at h
      have hge : i ≥ Slice.len params := by show (Slice.len params).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      exact ⟨Nat.le_refl _, rfl⟩
  | rem + 1, i, a, a', st, st', b, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.init_param_locs_at] at h
      have hlt : ¬(i ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, rfl⟩
      · rcases ok_bind_elim h with ⟨i3, _, h⟩; simp only [lift, bind_ok] at h
        split at h
        · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, rfl⟩
        · rcases ok_bind_elim h with ⟨ty, _, h⟩
          rcases ok_bind_elim h with ⟨loc, _, h⟩
          rcases ok_bind_elim h with ⟨bv, _, h⟩
          cases bv with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, rfl⟩
          | true =>
              simp only [↓reduceIte] at h
              rcases ok_bind_elim h with ⟨⟨lo, a1⟩, hlo, h⟩; simp only [uncurry_apply_pair] at h
              have hm1 := intern32_mono hlo
              cases loc with
              | Reg32 r | Spill32 s =>
                  simp only at h
                  rcases ok_bind_elim h with ⟨i7, _, h⟩
                  split at h
                  · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, rfl⟩
                  · rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
                    rcases ok_bind_elim h with ⟨i9, hi9, hrec⟩
                    have hi9v : i9.val = i.val + 1 := uscalar_add_ok hi9
                    have ⟨hm2, he2⟩ := init_param_locs_at_mono f fp params locs hasMem rem i9 a1 a' _ st' b (by omega) hrec
                    exact ⟨Nat.le_trans hm1 hm2, he2⟩
              | Reg64 rlo rhi =>
                  simp only at h
                  rcases ok_bind_elim h with ⟨i7, _, h⟩
                  split at h
                  · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, rfl⟩
                  · rcases ok_bind_elim h with ⟨i9, _, h⟩
                    split at h
                    · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, rfl⟩
                    · rcases ok_bind_elim h with ⟨⟨hi, a2⟩, hhi, h⟩; simp only [uncurry_apply_pair] at h
                      rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
                      rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
                      rcases ok_bind_elim h with ⟨i13, hi13, hrec⟩
                      have hi13v : i13.val = i.val + 1 := uscalar_add_ok hi13
                      have ⟨hm2, he2⟩ := init_param_locs_at_mono f fp params locs hasMem rem i13 a2 a' _ st' b (by omega) hrec
                      exact ⟨Nat.le_trans hm1 (Nat.le_trans (intern32_mono hhi) hm2), he2⟩
              | Spill64 s =>
                  simp only at h
                  rcases ok_bind_elim h with ⟨i7, _, h⟩
                  split at h
                  · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, rfl⟩
                  · rcases ok_bind_elim h with ⟨i8, _, h⟩
                    rcases ok_bind_elim h with ⟨i10, _, h⟩
                    split at h
                    · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, rfl⟩
                    · rcases ok_bind_elim h with ⟨⟨hi, a2⟩, hhi, h⟩; simp only [uncurry_apply_pair] at h
                      rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
                      rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
                      rcases ok_bind_elim h with ⟨i14, hi14, hrec⟩
                      have hi14v : i14.val = i.val + 1 := uscalar_add_ok hi14
                      have ⟨hm2, he2⟩ := init_param_locs_at_mono f fp params locs hasMem rem i14 a2 a' _ st' b (by omega) hrec
                      exact ⟨Nat.le_trans hm1 (Nat.le_trans (intern32_mono hhi) hm2), he2⟩

private theorem init_param_locs_at_refines (f : magnetite_ir_v2.FunctionV2) (fp : RFuncPlan)
    (params : Slice Std.U32) (locs : Slice RValLoc) (hasMem : Bool)
    (hLenEq : locs.val.length = params.val.length)
    (hPLen : params.val.length < 4294967295) :
    ∀ (rem : Nat) (i : Std.Usize) (a a' : RSymArena) (st st' : RSymMach),
      params.val.length - i.val = rem →
      Sym32ArenaWF (liftSym32Arena a) →
      SymMachStateWF a.nodes.val.length st →
      a'.nodes.val.length < 4294967295 →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.init_param_locs_at a f fp params locs hasMem i st =
        ok (true, a', st') →
      initParamLocs (liftFunctionV2 f) (liftRv32iFuncPlan fp) hasMem (liftSym32Arena a)
        (u32sToNatList (params.val.drop i.val)) ((locs.val.drop i.val).map liftValLoc) i.val (liftSymMachState st) =
          some (liftSym32Arena a', liftSymMachState st') ∧
      Sym32ArenaWF (liftSym32Arena a') ∧
      SymMachStateWF a'.nodes.val.length st' ∧
      a.nodes.val.length ≤ a'.nodes.val.length ∧
      st'.effects = st.effects
  | 0, i, a, a', st, st', hrem, hWF, hStWF, _, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.init_param_locs_at] at h
      have hge : i ≥ Slice.len params := by show (Slice.len params).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
      exact ⟨rfl, hWF, hStWF, Nat.le_refl _, rfl⟩
  | rem + 1, i, a, a', st, st', hrem, hWF, hStWF, hBA, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.init_param_locs_at] at h
      have hlt : ¬(i ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      · rcases ok_bind_elim h with ⟨p32, hp32, h⟩; simp only [lift, bind_ok] at h
        have ⟨_, hgp32⟩ := slice_index_ok hp32
        have hpV : (UScalar.cast .Usize p32).val = p32.val := u32_cast_usize_val p32
        split at h
        · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
        · rcases ok_bind_elim h with ⟨ty, hty, h⟩
          rcases ok_bind_elim h with ⟨loc, hloc, h⟩
          rcases ok_bind_elim h with ⟨bv, hbv, h⟩
          have ⟨_, hgty⟩ := vec_index_ok hty; rw [hpV] at hgty
          have ⟨_, hgloc⟩ := slice_index_ok hloc
          have hbvEq := check_loc_valid_spec loc ty fp hasMem bv hbv
          cases bv with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
          | true =>
              simp only [↓reduceIte] at h
              rcases ok_bind_elim h with ⟨⟨lo, a1⟩, hlo, h⟩; simp only [uncurry_apply_pair] at h
              have hICast : (UScalar.cast .U32 i).val = i.val := usize_cast_u32_val (x := i) (by omega)
              have hVt : (liftFunctionV2 f).valueTypes[p32.val]? = some (liftIntTy ty) := by
                simp [liftFunctionV2, List.getElem?_map, hgty]
              have hDropP := list_drop_cons hgp32
              have hDropL := list_drop_cons hgloc
              cases loc with
              | Reg32 r =>
                  simp only at h
                  rcases ok_bind_elim h with ⟨i7, hi7, h⟩
                  have hrV : (UScalar.cast .Usize r).val = r.val := u8_cast_usize_val r
                  have ⟨_, hgi7⟩ := vec_index_ok hi7; rw [hrV] at hgi7
                  by_cases hne : (i7 != magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) = true
                  · simp only [hne, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
                  · simp only [hne] at h
                    have hi7N : i7 = magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM := by
                      cases hc : (i7 == magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM)
                      · exfalso; apply hne; simp [bne, hc]
                      · exact beq_iff_eq.mp hc
                    rcases ok_bind_elim h with ⟨⟨_, back⟩, hmut, h⟩; simp only [uncurry_apply_pair] at h
                    rcases ok_bind_elim h with ⟨i9, hi9, hrec⟩
                    have hi9v : i9.val = i.val + 1 := uscalar_add_ok hi9
                    have ⟨_, _, hback⟩ := vec_index_mut_ok hmut; rw [hrV] at hback
                    have ⟨hm2, _⟩ := init_param_locs_at_mono f fp params locs hasMem rem i9 a1 a' _ st' true (by omega) hrec
                    have ⟨hLoEq, hWF1, hm1, hLoLt⟩ := intern32_wf_step hWF (by omega) hlo
                    dsimp only [liftSym32] at hLoEq; rw [hICast] at hLoEq
                    have hSt1WF : SymMachStateWF a1.nodes.val.length { st with regs := back lo } :=
                      (hStWF.mono hm1).set_reg (hback lo) (fun _ => hLoLt)
                    have ⟨hRecEq, hWF2, hStWF2, _, hEff⟩ := init_param_locs_at_refines f fp params locs hasMem hLenEq hPLen
                      rem i9 a1 a' _ st' (by omega) hWF1 hSt1WF hBA hrec
                    rw [hDropP, hDropL]
                    dsimp only [liftValLoc] at hbvEq
                    simp only [u32sToNatList, List.map_cons, initParamLocs, hVt, liftValLoc, ← hbvEq, Bool.not_true,
                      Bool.false_eq_true, ↓reduceIte, ← hLoEq]
                    have hGetR : (liftSymMachState st).regs[r.val]? = some none := by
                      simp [liftSymMachState, List.getElem?_map, hgi7, hi7N, liftOptSymId_no_sym]
                    rw [hGetR]
                    have hSetR : liftSymMachState { st with regs := back lo } =
                        { liftSymMachState st with regs := (liftSymMachState st).regs.set r.val (some lo.val) } := by
                      simp [liftSymMachState, hback lo, List.map_set, liftOptSymId_of_lt (x := lo) (by omega)]
                    rw [hi9v, hSetR] at hRecEq
                    exact ⟨hRecEq, hWF2, hStWF2, Nat.le_trans hm1 hm2, hEff⟩
              | Spill32 s =>
                  simp only at h
                  rcases ok_bind_elim h with ⟨i7, hi7, h⟩
                  have hsV : (UScalar.cast .Usize s).val = s.val := u32_cast_usize_val s
                  have ⟨_, hgi7⟩ := vec_index_ok hi7; rw [hsV] at hgi7
                  by_cases hne : (i7 != magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) = true
                  · simp only [hne, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
                  · simp only [hne] at h
                    have hi7N : i7 = magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM := by
                      cases hc : (i7 == magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM)
                      · exfalso; apply hne; simp [bne, hc]
                      · exact beq_iff_eq.mp hc
                    rcases ok_bind_elim h with ⟨⟨_, back⟩, hmut, h⟩; simp only [uncurry_apply_pair] at h
                    rcases ok_bind_elim h with ⟨i9, hi9, hrec⟩
                    have hi9v : i9.val = i.val + 1 := uscalar_add_ok hi9
                    have ⟨_, _, hback⟩ := vec_index_mut_ok hmut; rw [hsV] at hback
                    have ⟨hm2, _⟩ := init_param_locs_at_mono f fp params locs hasMem rem i9 a1 a' _ st' true (by omega) hrec
                    have ⟨hLoEq, hWF1, hm1, hLoLt⟩ := intern32_wf_step hWF (by omega) hlo
                    dsimp only [liftSym32] at hLoEq; rw [hICast] at hLoEq
                    have hSt1WF : SymMachStateWF a1.nodes.val.length { st with spills := back lo } :=
                      (hStWF.mono hm1).set_spill (hback lo) (fun _ => hLoLt)
                    have ⟨hRecEq, hWF2, hStWF2, _, hEff⟩ := init_param_locs_at_refines f fp params locs hasMem hLenEq hPLen
                      rem i9 a1 a' _ st' (by omega) hWF1 hSt1WF hBA hrec
                    rw [hDropP, hDropL]
                    dsimp only [liftValLoc] at hbvEq
                    simp only [u32sToNatList, List.map_cons, initParamLocs, hVt, liftValLoc, ← hbvEq, Bool.not_true,
                      Bool.false_eq_true, ↓reduceIte, ← hLoEq]
                    have hGetS : (liftSymMachState st).spills[s.val]? = some none := by
                      simp [liftSymMachState, List.getElem?_map, hgi7, hi7N, liftOptSymId_no_sym]
                    rw [hGetS]
                    have hSetS : liftSymMachState { st with spills := back lo } =
                        { liftSymMachState st with spills := (liftSymMachState st).spills.set s.val (some lo.val) } := by
                      simp [liftSymMachState, hback lo, List.map_set, liftOptSymId_of_lt (x := lo) (by omega)]
                    rw [hi9v, hSetS] at hRecEq
                    exact ⟨hRecEq, hWF2, hStWF2, Nat.le_trans hm1 hm2, hEff⟩
              | Reg64 rlo rhi =>
                  simp only at h
                  rcases ok_bind_elim h with ⟨i7, hi7, h⟩
                  have hrloV : (UScalar.cast .Usize rlo).val = rlo.val := u8_cast_usize_val rlo
                  have hrhiV : (UScalar.cast .Usize rhi).val = rhi.val := u8_cast_usize_val rhi
                  have ⟨_, hgi7⟩ := vec_index_ok hi7; rw [hrloV] at hgi7
                  by_cases hne1 : (i7 != magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) = true
                  · simp only [hne1, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
                  · simp only [hne1] at h
                    have hi7N : i7 = magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM := by
                      cases hc : (i7 == magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM)
                      · exfalso; apply hne1; simp [bne, hc]
                      · exact beq_iff_eq.mp hc
                    rcases ok_bind_elim h with ⟨i9, hi9, h⟩
                    have ⟨_, hgi9⟩ := vec_index_ok hi9; rw [hrhiV] at hgi9
                    by_cases hne2 : (i9 != magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) = true
                    · simp only [hne2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
                    · simp only [hne2] at h
                      have hi9N : i9 = magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM := by
                        cases hc : (i9 == magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM)
                        · exfalso; apply hne2; simp [bne, hc]
                        · exact beq_iff_eq.mp hc
                      rcases ok_bind_elim h with ⟨⟨hi, a2⟩, hhi, h⟩; simp only [uncurry_apply_pair] at h
                      rcases ok_bind_elim h with ⟨⟨_, b1⟩, hm1', h⟩; simp only [uncurry_apply_pair] at h
                      rcases ok_bind_elim h with ⟨⟨_, b2⟩, hm2', h⟩; simp only [uncurry_apply_pair] at h
                      rcases ok_bind_elim h with ⟨i13, hi13, hrec⟩
                      have hi13v : i13.val = i.val + 1 := uscalar_add_ok hi13
                      have ⟨_, _, hb1⟩ := vec_index_mut_ok hm1'; rw [hrloV] at hb1
                      have ⟨_, _, hb2⟩ := vec_index_mut_ok hm2'; rw [hrhiV] at hb2
                      have hmHi := intern32_mono hhi
                      have ⟨hmRec, _⟩ := init_param_locs_at_mono f fp params locs hasMem rem i13 a2 a' _ st' true (by omega) hrec
                      have ⟨hLoEq, hWF1, hmLo, hLoLt⟩ := intern32_wf_step hWF (by omega) hlo
                      have ⟨hHiEq, hWF2, _, hHiLt⟩ := intern32_wf_step hWF1 (by omega) hhi
                      dsimp only [liftSym32] at hLoEq hHiEq; rw [hICast] at hLoEq hHiEq
                      have hSt1WF : SymMachStateWF a2.nodes.val.length { st with regs := b1 lo } :=
                        (hStWF.mono (Nat.le_trans hmLo hmHi)).set_reg (hb1 lo) (fun _ => by omega)
                      have hSt2WF : SymMachStateWF a2.nodes.val.length { st with regs := b2 hi } :=
                        hSt1WF.set_reg (hb2 hi) (fun _ => hHiLt)
                      have ⟨hRecEq, hWF3, hStWF3, _, hEff⟩ := init_param_locs_at_refines f fp params locs hasMem hLenEq hPLen
                        rem i13 a2 a' _ st' (by omega) hWF2 hSt2WF hBA hrec
                      rw [hDropP, hDropL]
                      dsimp only [liftValLoc] at hbvEq
                      simp only [u32sToNatList, List.map_cons, initParamLocs, hVt, liftValLoc, ← hbvEq, Bool.not_true,
                        Bool.false_eq_true, ↓reduceIte, ← hLoEq]
                      have hGet1 : (liftSymMachState st).regs[rlo.val]? = some none := by
                        simp [liftSymMachState, List.getElem?_map, hgi7, hi7N, liftOptSymId_no_sym]
                      have hGet2 : (liftSymMachState st).regs[rhi.val]? = some none := by
                        simp [liftSymMachState, List.getElem?_map, hgi9, hi9N, liftOptSymId_no_sym]
                      rw [hGet1, hGet2]; simp only [← hHiEq]
                      have hSetR : liftSymMachState { st with regs := b2 hi } =
                          { liftSymMachState st with
                            regs := ((liftSymMachState st).regs.set rlo.val (some lo.val)).set rhi.val (some hi.val) } := by
                        simp [liftSymMachState, hb2 hi, hb1 lo, List.map_set,
                          liftOptSymId_of_lt (x := lo) (by omega), liftOptSymId_of_lt (x := hi) (by omega)]
                      rw [hi13v, hSetR] at hRecEq
                      exact ⟨hRecEq, hWF3, hStWF3, Nat.le_trans hmLo (Nat.le_trans hmHi hmRec), hEff⟩
              | Spill64 s =>
                  simp only at h
                  rcases ok_bind_elim h with ⟨i7, hi7, h⟩
                  have hsV : (UScalar.cast .Usize s).val = s.val := u32_cast_usize_val s
                  have ⟨_, hgi7⟩ := vec_index_ok hi7; rw [hsV] at hgi7
                  by_cases hne1 : (i7 != magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) = true
                  · simp only [hne1, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
                  · simp only [hne1] at h
                    have hi7N : i7 = magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM := by
                      cases hc : (i7 == magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM)
                      · exfalso; apply hne1; simp [bne, hc]
                      · exact beq_iff_eq.mp hc
                    rcases ok_bind_elim h with ⟨i8, hi8, h⟩
                    have hi8v : i8.val = s.val + 1 := uscalar_add_ok hi8
                    have hi8U : (UScalar.cast .Usize i8).val = s.val + 1 := by rw [u32_cast_usize_val, hi8v]
                    rcases ok_bind_elim h with ⟨i10, hi10, h⟩
                    have ⟨_, hgi10⟩ := vec_index_ok hi10; rw [hi8U] at hgi10
                    by_cases hne2 : (i10 != magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) = true
                    · simp only [hne2, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
                    · simp only [hne2] at h
                      have hi10N : i10 = magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM := by
                        cases hc : (i10 == magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM)
                        · exfalso; apply hne2; simp [bne, hc]
                        · exact beq_iff_eq.mp hc
                      rcases ok_bind_elim h with ⟨⟨hi, a2⟩, hhi, h⟩; simp only [uncurry_apply_pair] at h
                      rcases ok_bind_elim h with ⟨⟨_, b1⟩, hm1', h⟩; simp only [uncurry_apply_pair] at h
                      rcases ok_bind_elim h with ⟨⟨_, b2⟩, hm2', h⟩; simp only [uncurry_apply_pair] at h
                      rcases ok_bind_elim h with ⟨i14, hi14, hrec⟩
                      have hi14v : i14.val = i.val + 1 := uscalar_add_ok hi14
                      have ⟨_, _, hb1⟩ := vec_index_mut_ok hm1'; rw [hsV] at hb1
                      have ⟨_, _, hb2⟩ := vec_index_mut_ok hm2'; rw [hi8U] at hb2
                      have hmHi := intern32_mono hhi
                      have ⟨hmRec, _⟩ := init_param_locs_at_mono f fp params locs hasMem rem i14 a2 a' _ st' true (by omega) hrec
                      have ⟨hLoEq, hWF1, hmLo, hLoLt⟩ := intern32_wf_step hWF (by omega) hlo
                      have ⟨hHiEq, hWF2, _, hHiLt⟩ := intern32_wf_step hWF1 (by omega) hhi
                      dsimp only [liftSym32] at hLoEq hHiEq; rw [hICast] at hLoEq hHiEq
                      have hSt1WF : SymMachStateWF a2.nodes.val.length { st with spills := b1 lo } :=
                        (hStWF.mono (Nat.le_trans hmLo hmHi)).set_spill (hb1 lo) (fun _ => by omega)
                      have hSt2WF : SymMachStateWF a2.nodes.val.length { st with spills := b2 hi } :=
                        hSt1WF.set_spill (hb2 hi) (fun _ => hHiLt)
                      have ⟨hRecEq, hWF3, hStWF3, _, hEff⟩ := init_param_locs_at_refines f fp params locs hasMem hLenEq hPLen
                        rem i14 a2 a' _ st' (by omega) hWF2 hSt2WF hBA hrec
                      rw [hDropP, hDropL]
                      dsimp only [liftValLoc] at hbvEq
                      simp only [u32sToNatList, List.map_cons, initParamLocs, hVt, liftValLoc, ← hbvEq, Bool.not_true,
                        Bool.false_eq_true, ↓reduceIte, ← hLoEq]
                      have hGet1 : (liftSymMachState st).spills[s.val]? = some none := by
                        simp [liftSymMachState, List.getElem?_map, hgi7, hi7N, liftOptSymId_no_sym]
                      have hGet2 : (liftSymMachState st).spills[s.val + 1]? = some none := by
                        simp [liftSymMachState, List.getElem?_map, hgi10, hi10N, liftOptSymId_no_sym]
                      rw [hGet1, hGet2]; simp only [← hHiEq]
                      have hSetS : liftSymMachState { st with spills := b2 hi } =
                          { liftSymMachState st with
                            spills := ((liftSymMachState st).spills.set s.val (some lo.val)).set (s.val + 1) (some hi.val) } := by
                        simp [liftSymMachState, hb2 hi, hb1 lo, List.map_set,
                          liftOptSymId_of_lt (x := lo) (by omega), liftOptSymId_of_lt (x := hi) (by omega)]
                      rw [hi14v, hSetS] at hRecEq
                      exact ⟨hRecEq, hWF3, hStWF3, Nat.le_trans hmLo (Nat.le_trans hmHi hmRec), hEff⟩

private theorem check_locs_match_pairs_at_spec (st : RSymMach) (locs : Slice RValLoc)
    (pairs : Slice (Std.U32 × Std.U32)) :
    ∀ (rem : Nat) (i : Std.Usize),
      locs.val.length - i.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_locs_match_pairs_at st locs pairs i = ok true →
      checkLocsMatchPairs (liftSymMachState st)
        ((locs.val.drop i.val).map liftValLoc) (u32PairsToNat (pairs.val.drop i.val)) = true
  | 0, i, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_locs_match_pairs_at] at h
      have hge : i ≥ Slice.len locs := by show (Slice.len locs).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, decide_eq_true_eq] at h
      have hiLen : i.val = pairs.val.length := by have := congrArg UScalar.val h; rwa [slice_len_val] at this
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]; rfl
  | rem + 1, i, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_locs_match_pairs_at] at h
      have hlt : ¬(i ≥ Slice.len locs) := by show ¬((Slice.len locs).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      split at h
      · simp only [ok.injEq] at h; cases h
      · rcases ok_bind_elim h with ⟨⟨elo, ehi⟩, hp, h⟩
        rcases ok_bind_elim h with ⟨loc, hloc, h⟩
        rcases ok_bind_elim h with ⟨ok1, hok1, h⟩
        have ⟨_, hgp⟩ := slice_index_ok hp
        have ⟨_, hgloc⟩ := slice_index_ok hloc
        cases ok1 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
        | true =>
            simp only [↓reduceIte] at h
            rcases ok_bind_elim h with ⟨i3, hi3, hrec⟩
            have hi3v : i3.val = i.val + 1 := uscalar_add_ok hi3
            have hih := check_locs_match_pairs_at_spec st locs pairs rem i3 (by omega) hrec
            rw [hi3v] at hih
            rw [list_drop_cons hgloc, list_drop_cons hgp]
            simp only [List.map_cons, u32PairsToNat, checkLocsMatchPairs]
            simp only [u32PairsToNat] at hih
            rw [hih, Bool.and_true]
            cases loc with
            | Reg32 r =>
                simp only [lift, bind_ok] at hok1
                split at hok1
                · rcases ok_bind_elim hok1 with ⟨i6, hi6, hok2⟩
                  have hrV : (UScalar.cast .Usize r).val = r.val := u8_cast_usize_val r
                  have ⟨_, hgi6⟩ := vec_index_ok hi6; rw [hrV] at hgi6
                  by_cases hne : (i6 != magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) = true
                  · simp only [hne, ↓reduceIte] at hok2
                    rcases ok_bind_elim hok2 with ⟨i8, hi8, hok3⟩
                    have ⟨_, hgi8⟩ := vec_index_ok hi8; rw [hrV, hgi6, Option.some.injEq] at hgi8; subst hgi8
                    simp only [ok.injEq, decide_eq_true_eq] at hok3; subst hok3
                    simp [liftValLoc, liftSymMachState, List.getElem?_map, hgi6, liftOptSymId_of_ne (bne_iff_ne.mp hne)]
                  · simp only [hne, ↓reduceIte, ok.injEq, Bool.false_eq_true] at hok2
                · simp only [ok.injEq, Bool.false_eq_true] at hok1
            | Spill32 s =>
                simp only [lift, bind_ok] at hok1
                split at hok1
                · rcases ok_bind_elim hok1 with ⟨i6, hi6, hok2⟩
                  have hsV : (UScalar.cast .Usize s).val = s.val := u32_cast_usize_val s
                  have ⟨_, hgi6⟩ := vec_index_ok hi6; rw [hsV] at hgi6
                  by_cases hne : (i6 != magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) = true
                  · simp only [hne, ↓reduceIte] at hok2
                    rcases ok_bind_elim hok2 with ⟨i8, hi8, hok3⟩
                    have ⟨_, hgi8⟩ := vec_index_ok hi8; rw [hsV, hgi6, Option.some.injEq] at hgi8; subst hgi8
                    simp only [ok.injEq, decide_eq_true_eq] at hok3; subst hok3
                    simp [liftValLoc, liftSymMachState, List.getElem?_map, hgi6, liftOptSymId_of_ne (bne_iff_ne.mp hne)]
                  · simp only [hne, ↓reduceIte, ok.injEq, Bool.false_eq_true] at hok2
                · simp only [ok.injEq, Bool.false_eq_true] at hok1
            | Reg64 rlo rhi =>
                simp only [lift, bind_ok] at hok1
                split at hok1
                · split at hok1
                  · rcases ok_bind_elim hok1 with ⟨i8, hi8, hok2⟩
                    have hrloV : (UScalar.cast .Usize rlo).val = rlo.val := u8_cast_usize_val rlo
                    have hrhiV : (UScalar.cast .Usize rhi).val = rhi.val := u8_cast_usize_val rhi
                    have ⟨_, hgi8⟩ := vec_index_ok hi8; rw [hrloV] at hgi8
                    by_cases hne1 : (i8 != magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) = true
                    · simp only [hne1, ↓reduceIte] at hok2
                      rcases ok_bind_elim hok2 with ⟨i10, hi10, hok3⟩
                      have ⟨_, hgi10⟩ := vec_index_ok hi10; rw [hrhiV] at hgi10
                      by_cases hne2 : (i10 != magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) = true
                      · simp only [hne2, ↓reduceIte] at hok3
                        rcases ok_bind_elim hok3 with ⟨i12, hi12, hok4⟩
                        have ⟨_, hgi12⟩ := vec_index_ok hi12; rw [hrloV, hgi8, Option.some.injEq] at hgi12; subst hgi12
                        split at hok4
                        · rename_i heq1
                          rcases ok_bind_elim hok4 with ⟨i14, hi14, hok5⟩
                          have ⟨_, hgi14⟩ := vec_index_ok hi14; rw [hrhiV, hgi10, Option.some.injEq] at hgi14; subst hgi14
                          simp only [ok.injEq, decide_eq_true_eq] at hok5
                          rw [heq1] at hne1; rw [hok5] at hne2
                          simp [liftValLoc, liftSymMachState, List.getElem?_map, hgi8, hgi10, heq1, hok5,
                            liftOptSymId_of_ne (bne_iff_ne.mp hne1), liftOptSymId_of_ne (bne_iff_ne.mp hne2)]
                        · simp only [ok.injEq, Bool.false_eq_true] at hok4
                      · simp only [hne2, ↓reduceIte, ok.injEq, Bool.false_eq_true] at hok3
                    · simp only [hne1, ↓reduceIte, ok.injEq, Bool.false_eq_true] at hok2
                  · simp only [ok.injEq, Bool.false_eq_true] at hok1
                · simp only [ok.injEq, Bool.false_eq_true] at hok1
            | Spill64 s =>
                rcases ok_bind_elim hok1 with ⟨i3', hi3', hok2⟩; simp only [lift, bind_ok] at hok2
                have hi3'v : i3'.val = s.val + 1 := uscalar_add_ok hi3'
                have hsV : (UScalar.cast .Usize s).val = s.val := u32_cast_usize_val s
                have hi3'U : (UScalar.cast .Usize i3').val = s.val + 1 := by rw [u32_cast_usize_val, hi3'v]
                split at hok2
                · rcases ok_bind_elim hok2 with ⟨i7, hi7, hok3⟩
                  have ⟨_, hgi7⟩ := vec_index_ok hi7; rw [hsV] at hgi7
                  by_cases hne1 : (i7 != magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) = true
                  · simp only [hne1, ↓reduceIte] at hok3
                    rcases ok_bind_elim hok3 with ⟨i9, hi9, hok4⟩
                    have ⟨_, hgi9⟩ := vec_index_ok hi9; rw [hi3'U] at hgi9
                    by_cases hne2 : (i9 != magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) = true
                    · simp only [hne2, ↓reduceIte] at hok4
                      rcases ok_bind_elim hok4 with ⟨i11, hi11, hok5⟩
                      have ⟨_, hgi11⟩ := vec_index_ok hi11; rw [hsV, hgi7, Option.some.injEq] at hgi11; subst hgi11
                      split at hok5
                      · rename_i heq1
                        rcases ok_bind_elim hok5 with ⟨i13, hi13, hok6⟩
                        have ⟨_, hgi13⟩ := vec_index_ok hi13; rw [hi3'U, hgi9, Option.some.injEq] at hgi13; subst hgi13
                        simp only [ok.injEq, decide_eq_true_eq] at hok6
                        rw [heq1] at hne1; rw [hok6] at hne2
                        simp [liftValLoc, liftSymMachState, List.getElem?_map, hgi7, hgi9, heq1, hok6,
                          liftOptSymId_of_ne (bne_iff_ne.mp hne1), liftOptSymId_of_ne (bne_iff_ne.mp hne2)]
                      · simp only [ok.injEq, Bool.false_eq_true] at hok5
                    · simp only [hne2, ↓reduceIte, ok.injEq, Bool.false_eq_true] at hok4
                  · simp only [hne1, ↓reduceIte, ok.injEq, Bool.false_eq_true] at hok3
                · simp only [ok.injEq, Bool.false_eq_true] at hok2

private theorem validate_edge_slice_mono {a a' : RSymArena} {m : magnetite_ir_v2.ModuleV2}
    {plan : RPlan} {fp : RFuncPlan} {prog : Slice RInstr} {sliceStart sliceEnd : Std.Usize}
    {target : Std.U32} {expectedPairs : Slice (Std.U32 × Std.U32)} {st : RSymMach} {b : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_edge_slice
      a m plan fp prog sliceStart sliceEnd target expectedPairs st = ok (b, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_edge_slice at h
  simp only [lift, bind_ok] at h
  split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
  split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
  split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
  rcases ok_bind_elim h with ⟨ribp, _, h⟩
  rcases ok_bind_elim h with ⟨⟨moveEnd, jumpOk⟩, _, h⟩; simp only [uncurry_apply_pair] at h
  cases jumpOk with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
  | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨⟨b1, a1, st1⟩, hse, h⟩; simp only [uncurry_apply_pair] at h
      have ⟨hm1, _⟩ := sym_exec_range_at_mono m plan fp prog moveEnd false false (moveEnd.val - sliceStart.val)
        sliceStart a a1 st st1 b1 rfl hse
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hm1
      | true =>
          simp only [↓reduceIte] at h
          split at h
          · rcases ok_bind_elim h with ⟨_, _, h⟩
            simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hm1
          · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact hm1

private theorem validate_edge_slice_bound {a a' : RSymArena} {m : magnetite_ir_v2.ModuleV2}
    {plan : RPlan} {fp : RFuncPlan} {prog : Slice RInstr} {sliceStart sliceEnd : Std.Usize}
    {target : Std.U32} {expectedPairs : Slice (Std.U32 × Std.U32)} {st : RSymMach}
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_edge_slice
      a m plan fp prog sliceStart sliceEnd target expectedPairs st = ok (true, a')) :
    a'.nodes.val.length < 4294967295 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_edge_slice at h
  simp only [lift, bind_ok] at h
  split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
  split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
  split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
  rcases ok_bind_elim h with ⟨_, _, h⟩
  rcases ok_bind_elim h with ⟨⟨_, jok⟩, _, h⟩; simp only [uncurry_apply_pair] at h
  cases jok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨⟨b1, a1, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          split at h
          · rename_i hb'
            rcases ok_bind_elim h with ⟨_, _, h⟩
            simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, hEq⟩
            have : (alloc.vec.Vec.len a1.nodes).val <
              (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM).val := hb'
            rw [vec_len_val, u32_cast_usize_val, no_sym_val] at this; rwa [← hEq]
          · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1

private theorem validate_edge_slice_refines {a a' : RSymArena} {m : magnetite_ir_v2.ModuleV2}
    {plan : RPlan} {fp : RFuncPlan} {prog : Slice RInstr} {sliceStart sliceEnd : Std.Usize}
    {target : Std.U32} {expectedPairs : Slice (Std.U32 × Std.U32)} {st : RSymMach}
    (hWF : Sym32ArenaWF (liftSym32Arena a))
    (hStWF : SymMachStateWF a.nodes.val.length st)
    (hFuncsB : plan.funcs.val.length < 4294967295)
    (hProgB : prog.val.length < 2 ^ 32)
    (hEffB : st.effects.val.length < 4294967295)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_edge_slice
      a m plan fp prog sliceStart sliceEnd target expectedPairs st = ok (true, a')) :
    validateEdgeSlice (liftSym32Arena a) (liftModuleV2 m) (liftRv32iPlan plan) (liftRv32iFuncPlan fp)
      (prog.val.map liftRv32iInstr) sliceStart.val sliceEnd.val target.val
      (u32PairsToNat expectedPairs.val) (liftSymMachState st) = some (liftSym32Arena a') ∧
    Sym32ArenaWF (liftSym32Arena a') ∧
    a.nodes.val.length ≤ a'.nodes.val.length ∧
    a'.nodes.val.length < 4294967295 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_edge_slice at h
  simp only [lift, bind_ok] at h
  have htV : (UScalar.cast .Usize target).val = target.val := u32_cast_usize_val target
  split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
  split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
  rename_i hleSS
  split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
  rename_i hleSP
  have hSS : sliceStart.val ≤ sliceEnd.val := by
    have : ¬(sliceEnd.val < sliceStart.val) := hleSS; omega
  have hSP : sliceEnd.val ≤ prog.val.length := by
    have : ¬((Slice.len prog).val < sliceEnd.val) := hleSP; rw [slice_len_val] at this; omega
  rcases ok_bind_elim h with ⟨ribp, hribp, h⟩
  have ⟨_, hgr⟩ := vec_index_ok hribp; rw [htV] at hgr
  rcases ok_bind_elim h with ⟨⟨moveEnd, jumpOk⟩, hcj, h⟩; simp only [uncurry_apply_pair] at h
  have htsV : (UScalar.cast .Usize ribp.start_idx).val = ribp.start_idx.val := u32_cast_usize_val ribp.start_idx
  have hcjEq := check_edge_jump_spec (by omega) (by rw [htsV]; exact ribp.start_idx.hBounds) hcj
  rw [htsV] at hcjEq
  cases jumpOk with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
  | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨⟨b1, a1, st1⟩, hse, h⟩; simp only [uncurry_apply_pair] at h
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [↓reduceIte] at h
          split at h
          · rename_i hBA'
            simp only [vec_deref_eq] at h
            rcases ok_bind_elim h with ⟨b2, hb2, h⟩
            simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            have hBA : a1.nodes.val.length < 4294967295 := by
              have : (alloc.vec.Vec.len a1.nodes).val <
                (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM).val := hBA'
              rw [vec_len_val, u32_cast_usize_val, no_sym_val] at this; exact this
            have hNoEff := sym_exec_range_at_no_eff m plan fp prog moveEnd false (moveEnd.val - sliceStart.val)
              sliceStart a a1 st st1 rfl hse
            have ⟨hSeEq, hWF1, _, hm1, _⟩ := sym_exec_range_at_refines m plan fp prog moveEnd false false
              hFuncsB hProgB (moveEnd.val - sliceStart.val) sliceStart a a1 st st1 rfl hWF hStWF hBA
              (by rw [hNoEff]; exact hEffB) hse
            have hMatch := check_locs_match_pairs_at_spec st1 ribp.param_locs.slice expectedPairs
              ribp.param_locs.val.length 0#usize (by simp) hb2
            have h0u : (0#usize).val = 0 := rfl
            simp only [vec_slice_val, h0u, List.drop_zero] at hMatch
            refine ⟨?_, hWF1, hm1, hBA⟩
            unfold validateEdgeSlice
            have hGetB : (liftRv32iFuncPlan fp).blocks[target.val]? = some (liftRv32iBlockPlan ribp) := by
              simp [liftRv32iFuncPlan, List.getElem?_map, hgr]
            have hCondF : (decide (sliceStart.val > sliceEnd.val) ||
                decide (sliceEnd.val > (prog.val.map liftRv32iInstr).length)) = false := by
              simp; omega
            rw [hGetB]; dsimp only
            rw [hCondF]; simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [liftRv32iBlockPlan, ← hcjEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            change (match symExecRangeAux (liftModuleV2 m) (liftRv32iPlan plan) (liftRv32iFuncPlan fp)
                (prog.val.map liftRv32iInstr) false false (liftSym32Arena a) sliceStart.val (moveEnd.val - sliceStart.val)
                (liftSymMachState st) with
                | none => none
                | some (n1, st1) =>
                    if checkLocsMatchPairs st1 (liftRv32iBlockPlan ribp).paramLocs (u32PairsToNat expectedPairs.val) then some n1 else none) =
              some (liftSym32Arena a1)
            rw [hSeEq]; dsimp only [liftRv32iBlockPlan]
            simp only [hMatch, ↓reduceIte]
          · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1

private theorem check_prologue_saves_at_spec (prog : Slice RInstr) (savedRegs : Slice Std.U8)
    (frameBytes : Std.U32) (baseIdx : Std.Usize) (hLen : savedRegs.val.length < 2 ^ 32) :
    ∀ (rem : Nat) (k : Std.Usize),
      savedRegs.val.length - k.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_prologue_saves_at prog savedRegs frameBytes baseIdx k = ok true →
      checkPrologueSaves (prog.val.map liftRv32iInstr) frameBytes.val baseIdx.val
        ((savedRegs.val.drop k.val).map (fun r => r.val)) k.val = true
  | 0, k, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_prologue_saves_at] at h
      have hge : k ≥ Slice.len savedRegs := by show (Slice.len savedRegs).val ≤ k.val; rw [slice_len_val]; omega
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | rem + 1, k, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_prologue_saves_at] at h
      have hlt : ¬(k ≥ Slice.len savedRegs) := by show ¬((Slice.len savedRegs).val ≤ k.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i1, hi1, h⟩
      have hi1v : i1.val = baseIdx.val + k.val := uscalar_add_ok hi1
      split at h; · simp only [ok.injEq] at h; cases h
      rcases ok_bind_elim h with ⟨i3, hi3, h⟩; simp only [lift, bind_ok] at h
      rcases ok_bind_elim h with ⟨i5, hi5, h⟩
      rcases ok_bind_elim h with ⟨off, hoff, h⟩
      rcases ok_bind_elim h with ⟨rii, hrii, h⟩
      rcases ok_bind_elim h with ⟨i6, hi6, h⟩
      rcases ok_bind_elim h with ⟨r, hr, h⟩
      rcases ok_bind_elim h with ⟨i8, hi8, h⟩
      have ⟨_, hgrii⟩ := slice_index_ok hrii; rw [hi1v] at hgrii
      have ⟨_, hgr⟩ := slice_index_ok hr
      have hi3v := (uscalar_sub_ok hi3).2
      have hkU : (UScalar.cast .U32 k).val = k.val := usize_cast_u32_val (x := k) (by omega)
      have hi5v := uscalar_mul_ok hi5; rw [hkU] at hi5v
      have hoffv := (uscalar_sub_ok hoff).2
      have hoffNat : off.val = frameBytes.val - 8 - k.val * 4 := by
        have h4v : (4#u32).val = 4 := rfl; have h8v : (8#u32).val = 8 := rfl
        rw [hoffv, hi3v, hi5v, h4v, h8v]
      have hOffU32 : u32ToUInt32 off = UInt32.ofNat (frameBytes.val - 8 - k.val * 4) :=
        u32ToUInt32_ofNat_eq hoffNat
      have he6 := encode_instr_spec rii hi6
      have he8 := encode_instr_spec _ hi8
      by_cases hne : (i6 != i8) = true
      · simp only [hne, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
      · simp only [hne] at h
        have hiEq : i6 = i8 := UScalar.eq_of_val_eq (uscalar_bne_false hne)
        rcases ok_bind_elim h with ⟨i9, hi9, hrec⟩
        have hi9v : i9.val = k.val + 1 := uscalar_add_ok hi9
        have hih := check_prologue_saves_at_spec prog savedRegs frameBytes baseIdx hLen rem i9 (by omega) hrec
        rw [hi9v] at hih
        rw [list_drop_cons hgr]
        simp only [List.map_cons, checkPrologueSaves]
        have hGetP : (prog.val.map liftRv32iInstr)[baseIdx.val + k.val]? = some (liftRv32iInstr rii) := by
          simp [List.getElem?_map, hgrii]
        rw [hGetP]; dsimp only
        rw [hih, Bool.and_true]
        have hEncEq : encodeInstr (liftRv32iInstr rii) =
            encodeInstr (.sw V2ValidatorSpec.regSp r.val (UInt32.ofNat (frameBytes.val - 8 - k.val * 4))) := by
          have h1 : u32ToUInt32 i6 = u32ToUInt32 i8 := congrArg u32ToUInt32 hiEq
          rw [he6, he8] at h1
          have hSp : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP.val = V2ValidatorSpec.regSp := by
            unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP V2ValidatorSpec.regSp; rfl
          simpa [liftRv32iInstr, hSp, hOffU32] using h1
        rw [hEncEq]; simp

private theorem check_epilogue_restores_at_spec (prog : Slice RInstr) (savedRegs : Slice Std.U8)
    (frameBytes : Std.U32) (baseIdx : Std.Usize) (hLen : savedRegs.val.length < 2 ^ 32) :
    ∀ (rem : Nat) (k : Std.Usize),
      savedRegs.val.length - k.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_epilogue_restores_at prog savedRegs frameBytes baseIdx k = ok true →
      checkEpilogueRestores (prog.val.map liftRv32iInstr) frameBytes.val baseIdx.val
        ((savedRegs.val.drop k.val).map (fun r => r.val)) k.val = true
  | 0, k, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_epilogue_restores_at] at h
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | rem + 1, k, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_epilogue_restores_at] at h
      have hlt : ¬(k ≥ Slice.len savedRegs) := by show ¬((Slice.len savedRegs).val ≤ k.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i1, hi1, h⟩
      have hi1v : i1.val = baseIdx.val + k.val := uscalar_add_ok hi1
      split at h; · simp only [ok.injEq] at h; cases h
      rcases ok_bind_elim h with ⟨i3, hi3, h⟩; simp only [lift, bind_ok] at h
      rcases ok_bind_elim h with ⟨i5, hi5, h⟩
      rcases ok_bind_elim h with ⟨off, hoff, h⟩
      rcases ok_bind_elim h with ⟨rii, hrii, h⟩
      rcases ok_bind_elim h with ⟨i6, hi6, h⟩
      rcases ok_bind_elim h with ⟨r, hr, h⟩
      rcases ok_bind_elim h with ⟨i8, hi8, h⟩
      have ⟨_, hgrii⟩ := slice_index_ok hrii; rw [hi1v] at hgrii
      have ⟨_, hgr⟩ := slice_index_ok hr
      have hi3v := (uscalar_sub_ok hi3).2
      have hkU : (UScalar.cast .U32 k).val = k.val := usize_cast_u32_val (x := k) (by omega)
      have hi5v := uscalar_mul_ok hi5; rw [hkU] at hi5v
      have hoffv := (uscalar_sub_ok hoff).2
      have hoffNat : off.val = frameBytes.val - 8 - k.val * 4 := by
        have h4v : (4#u32).val = 4 := rfl; have h8v : (8#u32).val = 8 := rfl
        rw [hoffv, hi3v, hi5v, h4v, h8v]
      have hOffU32 : u32ToUInt32 off = UInt32.ofNat (frameBytes.val - 8 - k.val * 4) :=
        u32ToUInt32_ofNat_eq hoffNat
      have he6 := encode_instr_spec rii hi6
      have he8 := encode_instr_spec _ hi8
      by_cases hne : (i6 != i8) = true
      · simp only [hne, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
      · simp only [hne] at h
        have hiEq : i6 = i8 := UScalar.eq_of_val_eq (uscalar_bne_false hne)
        rcases ok_bind_elim h with ⟨i9, hi9, hrec⟩
        have hi9v : i9.val = k.val + 1 := uscalar_add_ok hi9
        have hih := check_epilogue_restores_at_spec prog savedRegs frameBytes baseIdx hLen rem i9 (by omega) hrec
        rw [hi9v] at hih
        rw [list_drop_cons hgr]
        simp only [List.map_cons, checkEpilogueRestores]
        have hGetP : (prog.val.map liftRv32iInstr)[baseIdx.val + k.val]? = some (liftRv32iInstr rii) := by
          simp [List.getElem?_map, hgrii]
        rw [hGetP]; dsimp only
        rw [hih, Bool.and_true]
        have hEncEq : encodeInstr (liftRv32iInstr rii) =
            encodeInstr (.lw r.val V2ValidatorSpec.regSp (UInt32.ofNat (frameBytes.val - 8 - k.val * 4))) := by
          have h1 : u32ToUInt32 i6 = u32ToUInt32 i8 := congrArg u32ToUInt32 hiEq
          rw [he6, he8] at h1
          have hSp : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP.val = V2ValidatorSpec.regSp := by
            unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP V2ValidatorSpec.regSp; rfl
          simpa [liftRv32iInstr, hSp, hOffU32] using h1
        rw [hEncEq]; simp

private theorem init_abi_entry_params_at_mono (f : magnetite_ir_v2.FunctionV2) (params : Slice Std.U32) :
    ∀ (rem : Nat) (i : Std.Usize) (curReg : Std.U8) (a a' : RSymArena) (st st' : RSymMach) (b : Bool),
      params.val.length - i.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.init_abi_entry_params_at a f params i curReg st =
        ok (b, a', st') →
      a.nodes.val.length ≤ a'.nodes.val.length ∧ st'.effects = st.effects
  | 0, i, curReg, a, a', st, st', b, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.init_abi_entry_params_at] at h
      have hge : i ≥ Slice.len params := by show (Slice.len params).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      exact ⟨Nat.le_refl _, rfl⟩
  | rem + 1, i, curReg, a, a', st, st', b, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.init_abi_entry_params_at] at h
      have hlt : ¬(i ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i2, _, h⟩; simp only [lift, bind_ok] at h
      split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, rfl⟩
      · rcases ok_bind_elim h with ⟨⟨lo, a1⟩, hlo, h⟩; simp only [uncurry_apply_pair] at h
        have hm1 := intern32_mono hlo
        rcases ok_bind_elim h with ⟨it, _, h⟩
        rw [intTy_is_64_spec, bind_ok] at h
        cases h64 : (liftIntTy it).is64 with
        | true =>
            simp only [h64, ↓reduceIte] at h
            split at h
            · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, rfl⟩
            · rcases ok_bind_elim h with ⟨⟨hi, a2⟩, hhi, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨_, _, h⟩
              rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨i9, hi9, h⟩
              rcases ok_bind_elim h with ⟨i10, _, hrec⟩
              have hi9v : i9.val = i.val + 1 := uscalar_add_ok hi9
              have ⟨hm2, he2⟩ := init_abi_entry_params_at_mono f params rem i9 i10 a2 a' _ st' b (by omega) hrec
              exact ⟨Nat.le_trans hm1 (Nat.le_trans (intern32_mono hhi) hm2), he2⟩
        | false =>
            simp only [h64, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨hm1, rfl⟩
            · rcases ok_bind_elim h with ⟨⟨_, _⟩, _, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨i6, hi6, h⟩
              rcases ok_bind_elim h with ⟨i7, _, hrec⟩
              have hi6v : i6.val = i.val + 1 := uscalar_add_ok hi6
              have ⟨hm2, he2⟩ := init_abi_entry_params_at_mono f params rem i6 i7 a1 a' _ st' b (by omega) hrec
              exact ⟨Nat.le_trans hm1 hm2, he2⟩

private theorem init_abi_entry_params_at_refines (f : magnetite_ir_v2.FunctionV2)
    (params : Slice Std.U32) (hPLen : params.val.length < 4294967295) :
    ∀ (rem : Nat) (i : Std.Usize) (curReg : Std.U8) (a a' : RSymArena) (st st' : RSymMach),
      params.val.length - i.val = rem →
      Sym32ArenaWF (liftSym32Arena a) →
      SymMachStateWF a.nodes.val.length st →
      a'.nodes.val.length < 4294967295 →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.init_abi_entry_params_at a f params i curReg st =
        ok (true, a', st') →
      initAbiEntryParams (liftFunctionV2 f) (liftSym32Arena a)
        (u32sToNatList (params.val.drop i.val)) i.val curReg.val (liftSymMachState st) =
          some (liftSym32Arena a', liftSymMachState st') ∧
      Sym32ArenaWF (liftSym32Arena a') ∧
      SymMachStateWF a'.nodes.val.length st' ∧
      a.nodes.val.length ≤ a'.nodes.val.length ∧
      st'.effects = st.effects
  | 0, i, curReg, a, a', st, st', hrem, hWF, hStWF, _, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.init_abi_entry_params_at] at h
      have hge : i ≥ Slice.len params := by show (Slice.len params).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      rw [List.drop_eq_nil_of_le (by omega)]; exact ⟨rfl, hWF, hStWF, Nat.le_refl _, rfl⟩
  | rem + 1, i, curReg, a, a', st, st', hrem, hWF, hStWF, hBA, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.init_abi_entry_params_at] at h
      have hlt : ¬(i ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨p32, hp32, h⟩; simp only [lift, bind_ok] at h
      have ⟨_, hgp32⟩ := slice_index_ok hp32
      have hpV : (UScalar.cast .Usize p32).val = p32.val := u32_cast_usize_val p32
      split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      · rcases ok_bind_elim h with ⟨⟨lo, a1⟩, hlo, h⟩; simp only [uncurry_apply_pair] at h
        rcases ok_bind_elim h with ⟨it, hit, h⟩
        have ⟨_, hgit⟩ := vec_index_ok hit; rw [hpV] at hgit
        rw [intTy_is_64_spec, bind_ok] at h
        have hICast : (UScalar.cast .U32 i).val = i.val := usize_cast_u32_val (x := i) (by omega)
        have hVt : (liftFunctionV2 f).valueTypes[p32.val]? = some (liftIntTy it) := by
          simp [liftFunctionV2, List.getElem?_map, hgit]
        have hDrop := list_drop_cons hgp32
        cases h64 : (liftIntTy it).is64 with
        | true =>
            simp only [h64, ↓reduceIte] at h
            split at h
            · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
            · rename_i hle16
              have hle16' : ¬(curReg.val > 16) := by have : ¬(16 < curReg.val) := hle16; omega
              rcases ok_bind_elim h with ⟨⟨hi, a2⟩, hhi, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨⟨_, b1⟩, hm1', h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨r1, hr1, h⟩
              rcases ok_bind_elim h with ⟨⟨_, b2⟩, hm2', h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨i9, hi9, h⟩
              rcases ok_bind_elim h with ⟨i10, hi10, hrec⟩
              have hi9v : i9.val = i.val + 1 := uscalar_add_ok hi9
              have hr1v : r1.val = curReg.val + 1 := uscalar_add_ok hr1
              have hi10v : i10.val = curReg.val + 2 := uscalar_add_ok hi10
              have hcrU : (UScalar.cast .Usize curReg).val = curReg.val := u8_cast_usize_val curReg
              have hr1U : (UScalar.cast .Usize r1).val = curReg.val + 1 := by rw [u8_cast_usize_val, hr1v]
              have ⟨_, _, hb1⟩ := vec_index_mut_ok hm1'; rw [hcrU] at hb1
              have ⟨_, _, hb2⟩ := vec_index_mut_ok hm2'; rw [hr1U] at hb2
              have hmHi := intern32_mono hhi
              have ⟨hmRec, _⟩ := init_abi_entry_params_at_mono f params rem i9 i10 a2 a' _ st' true (by omega) hrec
              have ⟨hLoEq, hWF1, hmLo, hLoLt⟩ := intern32_wf_step hWF (by omega) hlo
              have ⟨hHiEq, hWF2, _, hHiLt⟩ := intern32_wf_step hWF1 (by omega) hhi
              dsimp only [liftSym32] at hLoEq hHiEq; rw [hICast] at hLoEq hHiEq
              have hSt1WF : SymMachStateWF a2.nodes.val.length { st with regs := b1 lo } :=
                (hStWF.mono (Nat.le_trans hmLo hmHi)).set_reg (hb1 lo) (fun _ => by omega)
              have hSt2WF : SymMachStateWF a2.nodes.val.length { st with regs := b2 hi } :=
                hSt1WF.set_reg (hb2 hi) (fun _ => hHiLt)
              have ⟨hRecEq, hWF3, hStWF3, _, hEff⟩ := init_abi_entry_params_at_refines f params hPLen
                rem i9 i10 a2 a' _ st' (by omega) hWF2 hSt2WF hBA hrec
              rw [hDrop]
              simp only [u32sToNatList, List.map_cons, initAbiEntryParams, hVt, h64, ↓reduceIte,
                hle16', ← hLoEq, ← hHiEq]
              have hSetR : liftSymMachState { st with regs := b2 hi } =
                  { liftSymMachState st with
                    regs := ((liftSymMachState st).regs.set curReg.val (some lo.val)).set (curReg.val + 1) (some hi.val) } := by
                simp [liftSymMachState, hb2 hi, hb1 lo, List.map_set,
                  liftOptSymId_of_lt (x := lo) (by omega), liftOptSymId_of_lt (x := hi) (by omega)]
              rw [hi9v, hi10v, hSetR] at hRecEq
              exact ⟨hRecEq, hWF3, hStWF3, Nat.le_trans hmLo (Nat.le_trans hmHi hmRec), hEff⟩
        | false =>
            simp only [h64, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
            · rename_i hle17
              have hle17' : ¬(curReg.val > 17) := by have : ¬(17 < curReg.val) := hle17; omega
              rcases ok_bind_elim h with ⟨⟨_, b1⟩, hm1', h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨i6, hi6, h⟩
              rcases ok_bind_elim h with ⟨i7, hi7, hrec⟩
              have hi6v : i6.val = i.val + 1 := uscalar_add_ok hi6
              have hi7v : i7.val = curReg.val + 1 := uscalar_add_ok hi7
              have hcrU : (UScalar.cast .Usize curReg).val = curReg.val := u8_cast_usize_val curReg
              have ⟨_, _, hb1⟩ := vec_index_mut_ok hm1'; rw [hcrU] at hb1
              have ⟨hmRec, _⟩ := init_abi_entry_params_at_mono f params rem i6 i7 a1 a' _ st' true (by omega) hrec
              have ⟨hLoEq, hWF1, hmLo, hLoLt⟩ := intern32_wf_step hWF (by omega) hlo
              dsimp only [liftSym32] at hLoEq; rw [hICast] at hLoEq
              have hSt1WF : SymMachStateWF a1.nodes.val.length { st with regs := b1 lo } :=
                (hStWF.mono hmLo).set_reg (hb1 lo) (fun _ => hLoLt)
              have ⟨hRecEq, hWF2, hStWF2, _, hEff⟩ := init_abi_entry_params_at_refines f params hPLen
                rem i6 i7 a1 a' _ st' (by omega) hWF1 hSt1WF hBA hrec
              rw [hDrop]
              simp only [u32sToNatList, List.map_cons, initAbiEntryParams, hVt, h64, Bool.false_eq_true, ↓reduceIte,
                hle17', ← hLoEq]
              have hSetR : liftSymMachState { st with regs := b1 lo } =
                  { liftSymMachState st with regs := (liftSymMachState st).regs.set curReg.val (some lo.val) } := by
                simp [liftSymMachState, hb1 lo, List.map_set, liftOptSymId_of_lt (x := lo) (by omega)]
              rw [hi6v, hi7v, hSetR] at hRecEq
              exact ⟨hRecEq, hWF2, hStWF2, Nat.le_trans hmLo hmRec, hEff⟩

private theorem gather_entry_param_pairs_at_mono (f : magnetite_ir_v2.FunctionV2) (params : Slice Std.U32) :
    ∀ (rem : Nat) (i : Std.Usize) (a a' : RSymArena) (out : alloc.vec.Vec (Std.U32 × Std.U32))
      (res : Option (alloc.vec.Vec (Std.U32 × Std.U32))),
      params.val.length - i.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.gather_entry_param_pairs_at a f params i out = ok (res, a') →
      a.nodes.val.length ≤ a'.nodes.val.length
  | 0, i, a, a', out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.gather_entry_param_pairs_at] at h
      have hge : i ≥ Slice.len params := by show (Slice.len params).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
  | rem + 1, i, a, a', out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.gather_entry_param_pairs_at] at h
      have hlt : ¬(i ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i2, _, h⟩; simp only [lift, bind_ok] at h
      split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
      · rcases ok_bind_elim h with ⟨⟨lo, a1⟩, hlo, h⟩; simp only [uncurry_apply_pair] at h
        have hm1 := intern32_mono hlo
        rcases ok_bind_elim h with ⟨it, _, h⟩
        rw [intTy_is_64_spec, bind_ok] at h
        rcases ok_bind_elim h with ⟨⟨a2, hi⟩, hhi, h⟩; simp only [uncurry_apply_pair] at h
        have hm2 : a1.nodes.val.length ≤ a2.nodes.val.length := by
          cases h64 : (liftIntTy it).is64
          · simp only [h64, Bool.false_eq_true, ↓reduceIte] at hhi
            rcases ok_bind_elim hhi with ⟨⟨_, _⟩, hc, hok⟩
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩
            exact c32_mono hc
          · simp only [h64, ↓reduceIte] at hhi
            rcases ok_bind_elim hhi with ⟨⟨_, _⟩, hi', hok⟩
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩
            exact intern32_mono hi'
        rcases ok_bind_elim h with ⟨out1, _, h⟩
        rcases ok_bind_elim h with ⟨i5, hi5, hrec⟩
        have hi5v : i5.val = i.val + 1 := uscalar_add_ok hi5
        have hm3 := gather_entry_param_pairs_at_mono f params rem i5 a2 a' out1 res (by omega) hrec
        exact Nat.le_trans hm1 (Nat.le_trans hm2 hm3)

private theorem gather_entry_param_pairs_at_refines (f : magnetite_ir_v2.FunctionV2)
    (params : Slice Std.U32) (hPLen : params.val.length < 4294967295) :
    ∀ (rem : Nat) (i : Std.Usize) (a a' : RSymArena) (out res : alloc.vec.Vec (Std.U32 × Std.U32)),
      params.val.length - i.val = rem →
      Sym32ArenaWF (liftSym32Arena a) →
      a'.nodes.val.length < 4294967295 →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.gather_entry_param_pairs_at a f params i out =
        ok (some res, a') →
      ∃ tail,
        gatherEntryParamPairs (liftFunctionV2 f) (liftSym32Arena a)
          (u32sToNatList (params.val.drop i.val)) i.val = some (liftSym32Arena a', tail) ∧
        u32PairsToNat res.val = u32PairsToNat out.val ++ tail ∧
        Sym32ArenaWF (liftSym32Arena a') ∧
        a.nodes.val.length ≤ a'.nodes.val.length
  | 0, i, a, a', out, res, hrem, hWF, _, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.gather_entry_param_pairs_at] at h
      have hge : i ≥ Slice.len params := by show (Slice.len params).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨[], rfl, by simp, hWF, Nat.le_refl _⟩
  | rem + 1, i, a, a', out, res, hrem, hWF, hBA, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.gather_entry_param_pairs_at] at h
      have hlt : ¬(i ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨p32, hp32, h⟩; simp only [lift, bind_ok] at h
      have ⟨_, hgp32⟩ := slice_index_ok hp32
      have hpV : (UScalar.cast .Usize p32).val = p32.val := u32_cast_usize_val p32
      split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      · rcases ok_bind_elim h with ⟨⟨lo, a1⟩, hlo, h⟩; simp only [uncurry_apply_pair] at h
        rcases ok_bind_elim h with ⟨it, hit, h⟩
        have ⟨_, hgit⟩ := vec_index_ok hit; rw [hpV] at hgit
        rw [intTy_is_64_spec, bind_ok] at h
        rcases ok_bind_elim h with ⟨⟨a2, hi⟩, hhi, h⟩; simp only [uncurry_apply_pair] at h
        rcases ok_bind_elim h with ⟨out1, hout1, h⟩
        rcases ok_bind_elim h with ⟨i5, hi5, hrec⟩
        have hi5v : i5.val = i.val + 1 := uscalar_add_ok hi5
        have hout1v := vec_push_ok hout1
        have hmRec := gather_entry_param_pairs_at_mono f params rem i5 a2 a' out1 (some res) (by omega) hrec
        have hICast : (UScalar.cast .U32 i).val = i.val := usize_cast_u32_val (x := i) (by omega)
        have hmHi : a1.nodes.val.length ≤ a2.nodes.val.length := by
          cases h64 : (liftIntTy it).is64
          · simp only [h64, Bool.false_eq_true, ↓reduceIte] at hhi
            rcases ok_bind_elim hhi with ⟨⟨_, _⟩, hc, hok⟩
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩
            exact c32_mono hc
          · simp only [h64, ↓reduceIte] at hhi
            rcases ok_bind_elim hhi with ⟨⟨_, _⟩, hi', hok⟩
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩
            exact intern32_mono hi'
        have ⟨hLoEq, hWF1, hmLo, _⟩ := intern32_wf_step hWF (by omega) hlo
        dsimp only [liftSym32] at hLoEq; rw [hICast] at hLoEq
        have hHiInfo :
            (liftSym32Arena a2, hi.val) =
              (if (liftIntTy it).is64 then arenaIntern32 (liftSym32Arena a1) (.paramHi i.val)
               else c32 (liftSym32Arena a1) 0) ∧
            Sym32ArenaWF (liftSym32Arena a2) := by
          cases h64 : (liftIntTy it).is64 with
          | true =>
              simp only [h64, ↓reduceIte] at hhi ⊢
              rcases ok_bind_elim hhi with ⟨⟨hi1, a3⟩, ha3, hok⟩
              simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
              have ⟨hHiEq, hWF2, _, _⟩ := intern32_wf_step hWF1 (by omega) ha3
              dsimp only [liftSym32] at hHiEq; rw [hICast] at hHiEq
              exact ⟨hHiEq, hWF2⟩
          | false =>
              simp only [h64, Bool.false_eq_true, ↓reduceIte] at hhi ⊢
              rcases ok_bind_elim hhi with ⟨⟨hi1, a3⟩, ha3, hok⟩
              simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, rfl⟩
              have ⟨hHiEq, hWF2, _, _⟩ := c32_wf_step hWF1 (by omega) ha3
              have h0 : u32ToUInt32 0#u32 = 0 := rfl; rw [h0] at hHiEq
              exact ⟨hHiEq, hWF2⟩
        rcases hHiInfo with ⟨hHiEq, hWF2⟩
        rcases gather_entry_param_pairs_at_refines f params hPLen rem i5 a2 a' out1 res
          (by omega) hWF2 hBA hrec with ⟨tail, hRecEq, hResEq, hWF3, _⟩
        rw [hi5v] at hRecEq
        have hVt : (liftFunctionV2 f).valueTypes[p32.val]? = some (liftIntTy it) := by
          simp [liftFunctionV2, List.getElem?_map, hgit]
        refine ⟨(lo.val, hi.val) :: tail, ?_, ?_, hWF3, Nat.le_trans hmLo (Nat.le_trans hmHi hmRec)⟩
        · rw [list_drop_cons hgp32]
          simp only [u32sToNatList, List.map_cons, gatherEntryParamPairs, hVt, ← hLoEq, ← hHiEq]
          simp only [u32sToNatList] at hRecEq; rw [hRecEq]
        · rw [hResEq, hout1v]; simp [u32PairsToNat, List.append_assoc]

private theorem validate_func_prologue_body {m : magnetite_ir_v2.ModuleV2} {plan : RPlan}
    {f : magnetite_ir_v2.FunctionV2} {fp : RFuncPlan} {prog : Slice RInstr}
    (hFuncsB : plan.funcs.val.length < 4294967295)
    (hProgB : prog.val.length < 2 ^ 32)
    (hFrameGe : ¬(fp.frame_bytes.val < 16))
    (hFrameLe : ¬(fp.frame_bytes.val > 1024))
    (hFrameMod : fp.frame_bytes.val % 16 = 0)
    (hSaved : checkSavedRegsValid (liftRv32iFuncPlan fp).savedRegs = true)
    (hMemS11 : (decide ((liftModuleV2 m).memSize > 0) && !(liftRv32iFuncPlan fp).savedRegs.contains regS11) = false)
    (h : (do
        let i1 := alloc.vec.Vec.len fp.saved_regs
        let i2 ← lift (UScalar.cast .U32 i1)
        let i3 ← fp.spill_slots + i2
        let i4 ← i3 + 1#u32
        let min_frame ← i4 * 4#u32
        if min_frame > fp.frame_bytes then ok false
        else
          let i5 := alloc.vec.Vec.len fp.blocks
          let i6 := alloc.vec.Vec.len f.blocks
          if i5 != i6 then ok false
          else
            let b1 ← alloc.vec.Vec.is_empty fp.blocks
            if b1 then ok false
            else
              let bv ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice magnetite_ir_v2.BlockV2) f.blocks 0#usize
              let i7 := alloc.vec.Vec.len bv.params
              let i8 ← lift (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM)
              if i7 >= i8 then ok false
              else
                let entry ← lift (UScalar.cast .Usize fp.entry_idx)
                let ribp ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice RBlockPlan) fp.blocks 0#usize
                let b0_start ← lift (UScalar.cast .Usize ribp.start_idx)
                let i9 := alloc.vec.Vec.len fp.saved_regs
                let fixed_pro_len ← 2#usize + i9
                let i10 ← entry + fixed_pro_len
                if i10 > b0_start then ok false
                else
                  let i11 := Slice.len prog
                  if b0_start > i11 then ok false
                  else
                    let i12 ← lift (core.num.U32.wrapping_sub 0#u32 fp.frame_bytes)
                    let neg_frame_imm12 ← lift (i12 &&& 4095#u32)
                    let rii ← Slice.index_usize prog entry
                    let i13 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_instr rii
                    let i14 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_instr
                      (magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.Rv32iInstr.Addi
                        magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP
                        magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP neg_frame_imm12)
                    if i13 != i14 then ok false
                    else
                      let i15 ← entry + 1#usize
                      let rii1 ← Slice.index_usize prog i15
                      let i16 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_instr rii1
                      let i17 ← fp.frame_bytes - 4#u32
                      let i18 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_instr
                        (magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.Rv32iInstr.Sw
                          magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP
                          magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_RA i17)
                      if i16 != i18 then ok false
                      else
                        let s2 := alloc.vec.Vec.deref fp.saved_regs
                        let i19 ← entry + 2#usize
                        let b3 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_prologue_saves_at
                          prog s2 fp.frame_bytes i19 0#usize
                        if b3 then
                          let (mb_id, arena) ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.intern32
                            { nodes := alloc.vec.Vec.new RSym32 }
                            magnetite_ir_v2.magnetite_v2_validator.rv32i_val.Sym32.MemBase
                          let v ← alloc.vec.from_elem_global core.clone.CloneU32
                            magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM 32#usize
                          let i20 ← lift (UScalar.cast .Usize fp.spill_slots)
                          let v1 ← alloc.vec.from_elem_global core.clone.CloneU32
                            magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM i20
                          let i21 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.choose_u32
                            (m.mem_size > 0#u32) mb_id magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM
                          let i22 ← lift (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0)
                          let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v i22
                          let (v2, start_reg) ←
                            if m.mem_size > 0#u32 then
                              let v3 := index_mut_back i21
                              ok (v3, magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A1)
                            else
                              let v3 := index_mut_back i21
                              ok (v3, magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0)
                          let s3 := alloc.vec.Vec.deref bv.params
                          let (b4, arena1, st) ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.init_abi_entry_params_at
                            arena f s3 0#usize start_reg { regs := v2, spills := v1, effects := alloc.vec.Vec.new RMachEff }
                          if b4 then
                            let (b5, arena2, st1) ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.sym_exec_range_at
                              arena1 m plan fp prog i10 b0_start false true st
                            if b5 then
                              if m.mem_size > 0#u32 then
                                let i23 ← lift (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_S11)
                                let i24 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) st1.regs i23
                                if i24 != mb_id then ok false
                                else
                                  let s4 := alloc.vec.Vec.deref bv.params
                                  let (o, arena3) ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.gather_entry_param_pairs_at
                                    arena2 f s4 0#usize (alloc.vec.Vec.new (Std.U32 × Std.U32))
                                  match o with
                                  | none => ok false
                                  | some p =>
                                    let i25 := alloc.vec.Vec.len arena3.nodes
                                    let i26 ← lift (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM)
                                    if i25 < i26 then
                                      let s5 := alloc.vec.Vec.deref ribp.param_locs
                                      let s6 := alloc.vec.Vec.deref p
                                      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_locs_match_pairs_at st1 s5 s6 0#usize
                                    else ok false
                              else
                                let s4 := alloc.vec.Vec.deref bv.params
                                let (o, arena3) ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.gather_entry_param_pairs_at
                                  arena2 f s4 0#usize (alloc.vec.Vec.new (Std.U32 × Std.U32))
                                match o with
                                | none => ok false
                                | some p =>
                                  let i25 := alloc.vec.Vec.len arena3.nodes
                                  let i26 ← lift (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM)
                                  if i25 < i26 then
                                    let s5 := alloc.vec.Vec.deref ribp.param_locs
                                    let s6 := alloc.vec.Vec.deref p
                                    magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_locs_match_pairs_at st1 s5 s6 0#usize
                                  else ok false
                            else ok false
                          else ok false
                        else ok false) = ok true) :
    validateFuncPrologue (liftModuleV2 m) (liftRv32iPlan plan) (liftFunctionV2 f) (liftRv32iFuncPlan fp)
      (prog.val.map liftRv32iInstr) = true := by
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨i3, hi3, h⟩
  rcases ok_bind_elim h with ⟨i4, hi4, h⟩
  rcases ok_bind_elim h with ⟨minF, hminF, h⟩
  by_cases hMinLe : minF > fp.frame_bytes
  · simp only [hMinLe, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
  simp only [hMinLe, ↓reduceIte] at h
  by_cases hBlkLen : (alloc.vec.Vec.len fp.blocks != alloc.vec.Vec.len f.blocks) = true
  · simp only [hBlkLen, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
  simp only [hBlkLen] at h
  rcases ok_bind_elim h with ⟨bEmpty, hbEmpty, h⟩
  cases bEmpty with
  | true => simp only [↓reduceIte, ok.injEq, Bool.false_eq_true] at h
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨bv, hbv, h⟩
      have ⟨_, hgbv⟩ := vec_index_ok hbv
      by_cases hPLen' : alloc.vec.Vec.len bv.params ≥ UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM
      · simp only [hPLen', ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
      simp only [hPLen', ↓reduceIte] at h
      have hPLen : bv.params.val.length < 4294967295 := by
        have : ¬((UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM).val ≤
          (alloc.vec.Vec.len bv.params).val) := hPLen'
        rw [vec_len_val, u32_cast_usize_val, no_sym_val] at this; omega
      rcases ok_bind_elim h with ⟨ribp, hribp, h⟩
      have ⟨_, hgr⟩ := vec_index_ok hribp
      rcases ok_bind_elim h with ⟨fixedPro, hfixedPro, h⟩
      rcases ok_bind_elim h with ⟨i10, hi10, h⟩
      by_cases hProLe : i10 > UScalar.cast .Usize ribp.start_idx
      · simp only [hProLe, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
      simp only [hProLe, ↓reduceIte] at h
      by_cases hB0Le : UScalar.cast .Usize ribp.start_idx > Slice.len prog
      · simp only [hB0Le, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
      simp only [hB0Le, ↓reduceIte] at h
      have hEntryV : (UScalar.cast .Usize fp.entry_idx).val = fp.entry_idx.val := u32_cast_usize_val fp.entry_idx
      have hB0V : (UScalar.cast .Usize ribp.start_idx).val = ribp.start_idx.val := u32_cast_usize_val ribp.start_idx
      have hFixedV : fixedPro.val = 2 + fp.saved_regs.val.length := by
        have := uscalar_add_ok hfixedPro; rw [vec_len_val] at this; exact this
      have hi10V : i10.val = fp.entry_idx.val + (2 + fp.saved_regs.val.length) := by
        have := uscalar_add_ok hi10; rw [hEntryV, hFixedV] at this; exact this
      have hProLeN : fp.entry_idx.val + (2 + fp.saved_regs.val.length) ≤ ribp.start_idx.val := by
        have : ¬(ribp.start_idx.val < i10.val) := by simpa [hB0V] using hProLe
        omega
      have hB0LeN : ribp.start_idx.val ≤ prog.val.length := by
        have : ¬((Slice.len prog).val < (UScalar.cast .Usize ribp.start_idx).val) := hB0Le
        rw [slice_len_val, hB0V] at this; omega
      have hSavedLenB : fp.saved_regs.val.length < 2 ^ 32 := by omega
      have hMinOk : (fp.spill_slots.val + fp.saved_regs.val.length + 1) * 4 ≤ fp.frame_bytes.val := by
        have hi2V : (UScalar.cast .U32 (alloc.vec.Vec.len fp.saved_regs)).val = fp.saved_regs.val.length :=
          usize_cast_u32_val (x := alloc.vec.Vec.len fp.saved_regs) (by rw [vec_len_val]; exact hSavedLenB)
        have hi3V : i3.val = fp.spill_slots.val + fp.saved_regs.val.length := by
          have := uscalar_add_ok hi3; rw [hi2V] at this; exact this
        have hi4V : i4.val = fp.spill_slots.val + fp.saved_regs.val.length + 1 := by
          have := uscalar_add_ok hi4; rw [hi3V] at this; exact this
        have hmV : minF.val = (fp.spill_slots.val + fp.saved_regs.val.length + 1) * 4 := by
          have := uscalar_mul_ok hminF; rw [hi4V] at this; exact this
        have : ¬(fp.frame_bytes.val < minF.val) := hMinLe; omega
      have hBlkLenEq : fp.blocks.val.length = f.blocks.val.length := by
        have := uscalar_bne_false hBlkLen; simpa [vec_len_val] using this
      rcases ok_bind_elim h with ⟨rii, hrii, h⟩
      rcases ok_bind_elim h with ⟨i13, hi13, h⟩
      rcases ok_bind_elim h with ⟨i14, hi14, h⟩
      have ⟨_, hgrii⟩ := slice_index_ok hrii; rw [hEntryV] at hgrii
      by_cases hne0 : (i13 != i14) = true
      · simp only [hne0, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
      · simp only [hne0] at h
        have hi13Eq : i13 = i14 := UScalar.eq_of_val_eq (uscalar_bne_false hne0)
        rcases ok_bind_elim h with ⟨i15, hi15, h⟩
        rcases ok_bind_elim h with ⟨rii1, hrii1, h⟩
        rcases ok_bind_elim h with ⟨i16, hi16, h⟩
        rcases ok_bind_elim h with ⟨i17, hi17, h⟩
        rcases ok_bind_elim h with ⟨i18, hi18, h⟩
        have hi15V : i15.val = fp.entry_idx.val + 1 := by have := uscalar_add_ok hi15; rwa [hEntryV] at this
        have ⟨_, hgrii1⟩ := slice_index_ok hrii1; rw [hi15V] at hgrii1
        by_cases hne1 : (i16 != i18) = true
        · simp only [hne1, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
        · simp only [hne1, vec_deref_eq] at h
          have hi16Eq : i16 = i18 := UScalar.eq_of_val_eq (uscalar_bne_false hne1)
          rcases ok_bind_elim h with ⟨i19, hi19, h⟩
          have hi19V : i19.val = fp.entry_idx.val + 2 := by have := uscalar_add_ok hi19; rwa [hEntryV] at this
          rcases ok_bind_elim h with ⟨b3, hb3, h⟩
          cases b3 with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
          | true =>
              simp only [↓reduceIte] at h
              have hProSaves := check_prologue_saves_at_spec prog fp.saved_regs.slice fp.frame_bytes i19
                (by simpa using hSavedLenB) fp.saved_regs.val.length 0#usize (by simp) hb3
              have h0u : (0#usize).val = 0 := rfl
              simp only [vec_slice_val, h0u, List.drop_zero, hi19V] at hProSaves
              rcases ok_bind_elim h with ⟨⟨mbId, arena0⟩, hmb, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨v0, hv0, h⟩
              rcases ok_bind_elim h with ⟨v1, hv1, h⟩
              rw [choose_u32_spec, bind_ok] at h
              rcases ok_bind_elim h with ⟨⟨_, backA0⟩, hmutA0, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨⟨v2, startReg⟩, hstReg, h⟩; simp only [uncurry_apply_pair] at h
              rcases ok_bind_elim h with ⟨⟨b4, arena1, st⟩, hinit, h⟩; simp only [uncurry_apply_pair] at h
              cases b4 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
              | true =>
                  simp only [↓reduceIte] at h
                  rcases ok_bind_elim h with ⟨⟨b5, arena2, st1⟩, hse, h⟩; simp only [uncurry_apply_pair] at h
                  cases b5 with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                  | true =>
                      simp only [↓reduceIte] at h
                      -- Factor the two branches of `if m.mem_size > 0#u32` (with or without `s11 == mb_id`)
                      have hTail : ∃ p arena3,
                          (m.mem_size > 0#u32 →
                            (liftSymMachState st1).regs[regS11]? = some (some mbId.val)) ∧
                          magnetite_ir_v2.magnetite_v2_validator.rv32i_val.gather_entry_param_pairs_at
                            arena2 f bv.params.slice 0#usize (alloc.vec.Vec.new (Std.U32 × Std.U32)) = ok (some p, arena3) ∧
                          arena3.nodes.val.length < 4294967295 ∧
                          magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_locs_match_pairs_at
                            st1 ribp.param_locs.slice p.slice 0#usize = ok true := by
                        by_cases hm : m.mem_size > 0#u32
                        · simp only [hm, ↓reduceIte] at h
                          rcases ok_bind_elim h with ⟨i24, hi24, h⟩
                          have hs11V : (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_S11).val = regS11 := by
                            rw [u8_cast_usize_val]; unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_S11 regS11; rfl
                          have ⟨_, hgi24⟩ := vec_index_ok hi24; rw [hs11V] at hgi24
                          by_cases hneS : (i24 != mbId) = true
                          · simp only [hneS, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
                          · simp only [hneS] at h
                            have hi24Eq : i24 = mbId := UScalar.eq_of_val_eq (uscalar_bne_false hneS)
                            rcases ok_bind_elim h with ⟨⟨o, arena3⟩, hgath, h⟩; simp only [uncurry_apply_pair] at h
                            cases o with
                            | none => simp only [ok.injEq, Bool.false_eq_true] at h
                            | some p =>
                                dsimp only at h
                                split at h
                                · rename_i hBA3'
                                  have hBA3 : arena3.nodes.val.length < 4294967295 := by
                                    have : (alloc.vec.Vec.len arena3.nodes).val <
                                      (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM).val := hBA3'
                                    rw [vec_len_val, u32_cast_usize_val, no_sym_val] at this; exact this
                                  have hmA1 := (init_abi_entry_params_at_mono f bv.params.slice bv.params.val.length 0#usize
                                    startReg arena0 arena1 _ st true (by simp) hinit).1
                                  have hmA2 := (sym_exec_range_at_mono m plan fp prog (UScalar.cast .Usize ribp.start_idx)
                                    false true _ i10 arena1 arena2 st st1 true rfl hse).1
                                  have hmA3 := gather_entry_param_pairs_at_mono f bv.params.slice bv.params.val.length
                                    0#usize arena2 arena3 _ (some p) (by simp) hgath
                                  have hMbLt : mbId.val < arena0.nodes.val.length := (intern32_spec (by omega) hmb).2.2
                                  refine ⟨p, arena3, fun _ => ?_, hgath, hBA3, ?_⟩
                                  · simp [liftSymMachState, List.getElem?_map, hgi24, hi24Eq, liftOptSymId_of_lt (x := mbId) (by omega)]
                                  · simpa [vec_deref_eq] using h
                                · simp only [ok.injEq, Bool.false_eq_true] at h
                        · simp only [hm, ↓reduceIte] at h
                          rcases ok_bind_elim h with ⟨⟨o, arena3⟩, hgath, h⟩; simp only [uncurry_apply_pair] at h
                          cases o with
                          | none => simp only [ok.injEq, Bool.false_eq_true] at h
                          | some p =>
                              dsimp only at h
                              split at h
                              · rename_i hBA3'
                                have hBA3 : arena3.nodes.val.length < 4294967295 := by
                                  have : (alloc.vec.Vec.len arena3.nodes).val <
                                    (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM).val := hBA3'
                                  rw [vec_len_val, u32_cast_usize_val, no_sym_val] at this; exact this
                                refine ⟨p, arena3, fun hmc => absurd hmc hm, hgath, hBA3, ?_⟩
                                simpa [vec_deref_eq] using h
                              · simp only [ok.injEq, Bool.false_eq_true] at h
                      rcases hTail with ⟨p, arena3, hS11Ok, hgath, hBA3, hMatch⟩
                      -- Now prove all arena/state steps forward using `hBA3`
                      have hmA3 := gather_entry_param_pairs_at_mono f bv.params.slice bv.params.val.length
                        0#usize arena2 arena3 _ (some p) (by simp) hgath
                      have ⟨hmA2, _⟩ := sym_exec_range_at_mono m plan fp prog (UScalar.cast .Usize ribp.start_idx)
                        false true _ i10 arena1 arena2 st st1 true rfl hse
                      have ⟨hmA1, hEffInit⟩ := init_abi_entry_params_at_mono f bv.params.slice bv.params.val.length
                        0#usize startReg arena0 arena1 _ st true (by simp) hinit
                      have hWFInit : Sym32ArenaWF (liftSym32Arena { nodes := alloc.vec.Vec.new RSym32 }) := by
                        intro i op l r hg; simp [liftSym32Arena, alloc.vec.Vec.new] at hg
                      have ⟨hMbEq, hWF0, _, hMbLt⟩ := intern32_wf_step hWFInit (by omega) hmb
                      have hv0Eq : v0.val = List.replicate 32 magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM :=
                        vec_from_elem_ok (cl := core.clone.CloneU32) rfl hv0
                      have hv1Eq : v1.val = List.replicate fp.spill_slots.val magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM := by
                        have := vec_from_elem_ok (cl := core.clone.CloneU32) rfl hv1
                        rwa [u32_cast_usize_val] at this
                      have ha0V : (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0).val = V2ValidatorSpec.regA0 := by
                        rw [u8_cast_usize_val]; unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0 V2ValidatorSpec.regA0; rfl
                      have ha1V : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A1.val = V2ValidatorSpec.regA1 := by
                        unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A1 V2ValidatorSpec.regA1; rfl
                      have ⟨_, _, hbackA0⟩ := vec_index_mut_ok hmutA0; rw [ha0V] at hbackA0
                      have hMemEq : decide (m.mem_size > 0#u32) = decide ((liftModuleV2 m).memSize > 0) := rfl
                      have hV2Start : v2 = backA0 (if decide (m.mem_size > 0#u32) = true then mbId else magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) ∧
                          startReg.val = if (liftModuleV2 m).memSize > 0 then V2ValidatorSpec.regA1 else V2ValidatorSpec.regA0 := by
                        by_cases hm : m.mem_size > 0#u32
                        · simp only [hm, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hstReg
                          rcases hstReg with ⟨rfl, rfl⟩
                          have hm' : (liftModuleV2 m).memSize > 0 := hm
                          refine ⟨by simp [hm], by simp [hm', ha1V]⟩
                        · simp only [hm, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hstReg
                          rcases hstReg with ⟨rfl, rfl⟩
                          have hm' : ¬((liftModuleV2 m).memSize > 0) := hm
                          have ha0V' : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0.val = V2ValidatorSpec.regA0 := by
                            unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0 V2ValidatorSpec.regA0; rfl
                          refine ⟨by simp [hm], by simp [hm', ha0V']⟩
                      rcases hV2Start with ⟨hv2Eq, hStartRegV⟩
                      have hSt0WF : SymMachStateWF arena0.nodes.val.length
                          { regs := v2, spills := v1, effects := alloc.vec.Vec.new RMachEff } := by
                        have hBaseWF : SymMachStateWF arena0.nodes.val.length
                            { regs := v0, spills := v1, effects := alloc.vec.Vec.new RMachEff } := by
                          refine ⟨by rw [hv0Eq]; simp, ?_, ?_⟩
                          · intro r x hr hne; rw [hv0Eq] at hr
                            have := List.mem_of_getElem? hr; rw [List.mem_replicate] at this; exact absurd this.2 hne
                          · intro s x hs hne; rw [hv1Eq] at hs
                            have := List.mem_of_getElem? hs; rw [List.mem_replicate] at this; exact absurd this.2 hne
                        rw [hv2Eq]
                        exact hBaseWF.set_reg (hbackA0 _) (fun hne => by
                          by_cases hm : m.mem_size > 0#u32
                          · simp [hm, hMbLt]
                          · simp [hm] at hne)
                      have ⟨hInitEq, hWF1, hSt1WF, _, _⟩ := init_abi_entry_params_at_refines f bv.params.slice
                        (by simpa using hPLen) bv.params.val.length 0#usize startReg arena0 arena1 _ st
                        (by simp) hWF0 hSt0WF (by omega) hinit
                      have hNoEff := sym_exec_range_at_no_eff m plan fp prog (UScalar.cast .Usize ribp.start_idx)
                        true _ i10 arena1 arena2 st st1 rfl hse
                      have hEff0 : st1.effects.val.length < 4294967295 := by
                        rw [hNoEff, hEffInit]; simp [alloc.vec.Vec.new]
                      have ⟨hSeEq, hWF2, _, _, _⟩ := sym_exec_range_at_refines m plan fp prog
                        (UScalar.cast .Usize ribp.start_idx) false true hFuncsB hProgB _ i10 arena1 arena2 st st1
                        rfl hWF1 hSt1WF (by omega) hEff0 hse
                      rcases gather_entry_param_pairs_at_refines f bv.params.slice (by simpa using hPLen)
                        bv.params.val.length 0#usize arena2 arena3 _ p (by simp) hWF2 hBA3 hgath with
                        ⟨tail, hGathEq, hPairsEq, _, _⟩
                      have hMatchSpec := check_locs_match_pairs_at_spec st1 ribp.param_locs.slice p.slice
                        ribp.param_locs.val.length 0#usize (by simp) hMatch
                      -- Assemble `validateFuncPrologue`
                      unfold validateFuncPrologue
                      dsimp only
                      have hFrCond : (decide ((liftRv32iFuncPlan fp).frameBytes < 16) ||
                          decide ((liftRv32iFuncPlan fp).frameBytes > 1024) ||
                          ((liftRv32iFuncPlan fp).frameBytes % 16 != 0)) = false := by
                        simp [liftRv32iFuncPlan, hFrameGe, hFrameLe, hFrameMod]
                      have hMinCond : ¬(((liftRv32iFuncPlan fp).spillSlots + (liftRv32iFuncPlan fp).savedRegs.length + 1) * 4 >
                          (liftRv32iFuncPlan fp).frameBytes) := by
                        simp [liftRv32iFuncPlan, u8sToNatList]; omega
                      have hBlkCond : ((liftRv32iFuncPlan fp).blocks.length != (liftFunctionV2 f).blocks.length) = false := by
                        simp [liftRv32iFuncPlan, liftFunctionV2, hBlkLenEq]
                      rw [hFrCond, hSaved, hMemS11, hBlkCond]
                      simp only [hMinCond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      rw [h0u] at hgr hgbv
                      have hGetBp0 : (liftRv32iFuncPlan fp).blocks[0]? = some (liftRv32iBlockPlan ribp) := by
                        simp [liftRv32iFuncPlan, List.getElem?_map, hgr]
                      have hGetB0 : (liftFunctionV2 f).blocks[0]? = some (liftBlockV2 bv) := by
                        simp [liftFunctionV2, List.getElem?_map, hgbv]
                      rw [hGetBp0, hGetB0]; dsimp only
                      have hRangeCond : (decide ((liftRv32iFuncPlan fp).entryIdx + (2 + (liftRv32iFuncPlan fp).savedRegs.length) >
                          (liftRv32iBlockPlan ribp).startIdx) ||
                          decide ((liftRv32iBlockPlan ribp).startIdx > (prog.val.map liftRv32iInstr).length)) = false := by
                        simp [liftRv32iFuncPlan, liftRv32iBlockPlan, u8sToNatList]; omega
                      rw [hRangeCond]; simp only [Bool.false_eq_true, ↓reduceIte]
                      have hGetP0 : (prog.val.map liftRv32iInstr)[(liftRv32iFuncPlan fp).entryIdx]? = some (liftRv32iInstr rii) := by
                        simp [liftRv32iFuncPlan, List.getElem?_map, hgrii]
                      have hGetP1 : (prog.val.map liftRv32iInstr)[(liftRv32iFuncPlan fp).entryIdx + 1]? = some (liftRv32iInstr rii1) := by
                        simp [liftRv32iFuncPlan, List.getElem?_map, hgrii1]
                      rw [hGetP0, hGetP1]; dsimp only
                      have hEnc0 : encodeInstr (liftRv32iInstr rii) =
                          encodeInstr (.addi V2ValidatorSpec.regSp V2ValidatorSpec.regSp ((0 - UInt32.ofNat (liftRv32iFuncPlan fp).frameBytes) &&& 0xFFF)) := by
                        have h1 := congrArg u32ToUInt32 hi13Eq
                        rw [encode_instr_spec _ hi13, encode_instr_spec _ hi14] at h1
                        have hSp : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP.val = V2ValidatorSpec.regSp := by
                          unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP V2ValidatorSpec.regSp; rfl
                        have hNeg : u32ToUInt32 (core.num.U32.wrapping_sub 0#u32 fp.frame_bytes &&& 4095#u32) =
                            (0 - UInt32.ofNat fp.frame_bytes.val) &&& 0xFFF := by
                          rw [u32ToUInt32_and, u32ToUInt32_wrapping_sub, u32ToUInt32_ofNat_eq (x := fp.frame_bytes) rfl]; rfl
                        simpa [liftRv32iInstr, liftRv32iFuncPlan, hSp, hNeg] using h1
                      have hEnc1 : encodeInstr (liftRv32iInstr rii1) =
                          encodeInstr (.sw V2ValidatorSpec.regSp V2ValidatorSpec.regRa (UInt32.ofNat ((liftRv32iFuncPlan fp).frameBytes - 4))) := by
                        have h1 := congrArg u32ToUInt32 hi16Eq
                        rw [encode_instr_spec _ hi16, encode_instr_spec _ hi18] at h1
                        have hSp : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP.val = V2ValidatorSpec.regSp := by
                          unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP V2ValidatorSpec.regSp; rfl
                        have hRa : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_RA.val = V2ValidatorSpec.regRa := by
                          unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_RA V2ValidatorSpec.regRa; rfl
                        have hi17V : i17.val = fp.frame_bytes.val - 4 := (uscalar_sub_ok hi17).2
                        have hOff : u32ToUInt32 i17 = UInt32.ofNat (fp.frame_bytes.val - 4) := u32ToUInt32_ofNat_eq hi17V
                        simpa [liftRv32iInstr, liftRv32iFuncPlan, hSp, hRa, hOff] using h1
                      simp only [hEnc0, hEnc1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                      have hProSaves' : checkPrologueSaves (prog.val.map liftRv32iInstr) (liftRv32iFuncPlan fp).frameBytes
                          ((liftRv32iFuncPlan fp).entryIdx + 2) (liftRv32iFuncPlan fp).savedRegs 0 = true := by
                        simpa [liftRv32iFuncPlan, u8sToNatList] using hProSaves
                      rw [hProSaves']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      have hMbEq' : (liftSym32Arena arena0, mbId.val) = arenaIntern32 [] .memBase := by
                        simpa [liftSym32Arena, alloc.vec.Vec.new, liftSym32] using hMbEq
                      rw [← hMbEq']; dsimp only
                      have hSt0Lift : liftSymMachState { regs := v2, spills := v1, effects := alloc.vec.Vec.new RMachEff } =
                          { regs := (List.replicate 32 none).set V2ValidatorSpec.regA0 (if (liftModuleV2 m).memSize > 0 then some mbId.val else none),
                            spills := List.replicate (liftRv32iFuncPlan fp).spillSlots none,
                            effects := [] } := by
                        have hChoose : liftOptSymId (if decide (m.mem_size > 0#u32) = true then mbId else magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) =
                            if (liftModuleV2 m).memSize > 0 then some mbId.val else none := by
                          by_cases hm : m.mem_size > 0#u32
                          · have hm' : (liftModuleV2 m).memSize > 0 := hm
                            simp [hm, hm', liftOptSymId_of_lt (x := mbId) (by omega)]
                          · have hm' : ¬((liftModuleV2 m).memSize > 0) := hm
                            simp [hm, hm', liftOptSymId_no_sym]
                        simp only [liftSymMachState, liftRv32iFuncPlan, hv2Eq, hbackA0, hv0Eq, hv1Eq,
                          List.map_set, List.map_replicate, liftOptSymId_no_sym, hChoose, alloc.vec.Vec.new]; rfl
                      simp only [vec_slice_val, h0u, List.drop_zero, hSt0Lift, hStartRegV] at hInitEq
                      have hInitEq' : initAbiEntryParams (liftFunctionV2 f) (liftSym32Arena arena0)
                          (liftBlockV2 bv).params 0 (if (liftModuleV2 m).memSize > 0 then V2ValidatorSpec.regA1 else V2ValidatorSpec.regA0)
                          { regs := (List.replicate 32 none).set V2ValidatorSpec.regA0 (if (liftModuleV2 m).memSize > 0 then some mbId.val else none),
                            spills := List.replicate (liftRv32iFuncPlan fp).spillSlots none, effects := [] } =
                          some (liftSym32Arena arena1, liftSymMachState st) := by
                        simpa [liftBlockV2] using hInitEq
                      rw [hInitEq']; dsimp only
                      have hSeEq' : symExecRange (liftSym32Arena arena1) (liftModuleV2 m) (liftRv32iPlan plan)
                          (liftRv32iFuncPlan fp) (prog.val.map liftRv32iInstr)
                          ((liftRv32iFuncPlan fp).entryIdx + (2 + (liftRv32iFuncPlan fp).savedRegs.length))
                          (liftRv32iBlockPlan ribp).startIdx false true (liftSymMachState st) =
                          some (liftSym32Arena arena2, liftSymMachState st1) := by
                        unfold symExecRange
                        simpa [liftRv32iFuncPlan, liftRv32iBlockPlan, u8sToNatList, hi10V, hB0V] using hSeEq
                      rw [hSeEq']; dsimp only
                      have hS11Cond : (decide ((liftModuleV2 m).memSize > 0) &&
                          ((liftSymMachState st1).regs[regS11]? != some (some mbId.val))) = false := by
                        by_cases hm : m.mem_size > 0#u32
                        · have hm' : (liftModuleV2 m).memSize > 0 := hm
                          simp [hm', hS11Ok hm]
                        · have hm' : ¬((liftModuleV2 m).memSize > 0) := hm
                          simp [hm']
                      rw [hS11Cond]; simp only [Bool.false_eq_true, ↓reduceIte]
                      simp [vec_slice_val, h0u, alloc.vec.Vec.new, u32PairsToNat] at hGathEq hPairsEq hMatchSpec
                      have hGathEq' : gatherEntryParamPairs (liftFunctionV2 f) (liftSym32Arena arena2)
                          (liftBlockV2 bv).params 0 = some (liftSym32Arena arena3, tail) := by
                        simpa [liftBlockV2] using hGathEq
                      rw [hGathEq']; dsimp only
                      simpa [liftRv32iBlockPlan, u32PairsToNat, ← hPairsEq] using hMatchSpec

private theorem validate_func_prologue_spec {m : magnetite_ir_v2.ModuleV2} {plan : RPlan}
    {f : magnetite_ir_v2.FunctionV2} {fp : RFuncPlan} {prog : Slice RInstr}
    (hFuncsB : plan.funcs.val.length < 4294967295)
    (hProgB : prog.val.length < 2 ^ 32)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_func_prologue m plan f fp prog = ok true) :
    validateFuncPrologue (liftModuleV2 m) (liftRv32iPlan plan) (liftFunctionV2 f) (liftRv32iFuncPlan fp)
      (prog.val.map liftRv32iInstr) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_func_prologue at h
  by_cases hFrameGe : fp.frame_bytes < 16#u32
  · simp only [hFrameGe, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
  simp only [hFrameGe, ↓reduceIte] at h
  by_cases hFrameLe : fp.frame_bytes > 1024#u32
  · simp only [hFrameLe, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
  simp only [hFrameLe, ↓reduceIte] at h
  rcases ok_bind_elim h with ⟨iRem, hiRem, h⟩
  have hRemV : iRem.val = fp.frame_bytes.val % 16 := (uscalar_rem_ok hiRem).2
  by_cases hne0 : (iRem != 0#u32) = true
  · simp only [hne0, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
  · conv at h => lhs; rw [ite_eq_right hne0]
    have hFrameMod : fp.frame_bytes.val % 16 = 0 := by
      have := uscalar_bne_false hne0; rw [hRemV] at this; exact this
    rcases ok_bind_elim h with ⟨bSav, hbSav, h⟩
    cases bSav with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
    | true =>
        conv at h => lhs; rw [ite_eq_left rfl]
        have hSaved := check_saved_regs_valid_at_spec fp.saved_regs.slice fp.saved_regs.val.length 0#usize (by simp)
          (by simpa [vec_deref_eq] using hbSav)
        have h0u : (0#usize).val = 0 := rfl
        simp only [vec_slice_val, h0u, List.drop_zero] at hSaved
        have hSaved' : checkSavedRegsValid (liftRv32iFuncPlan fp).savedRegs = true := by
          simpa [liftRv32iFuncPlan] using hSaved
        by_cases hm : m.mem_size > 0#u32
        · conv at h => lhs; rw [ite_eq_left hm]
          rcases ok_bind_elim h with ⟨b1, hb1, h⟩
          cases b1 with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
          | true =>
              conv at h => lhs; rw [ite_eq_left rfl]
              have hS11 := reg_in_list_at_spec fp.saved_regs.slice magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_S11
                fp.saved_regs.val.length 0#usize true (by simp) (by simpa [vec_deref_eq] using hb1)
              simp only [vec_slice_val, h0u, List.drop_zero] at hS11
              have hS11v : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_S11.val = regS11 := by
                unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_S11 regS11; rfl
              have hS11In : (liftRv32iFuncPlan fp).savedRegs.contains regS11 = true := by
                rw [← hS11v]; simpa [liftRv32iFuncPlan] using hS11.symm
              exact validate_func_prologue_body hFuncsB hProgB hFrameGe hFrameLe hFrameMod hSaved'
                (by simp only [hS11In, Bool.not_true, Bool.and_false]) h
        · conv at h => lhs; rw [ite_eq_right hm]
          have hm' : ¬((liftModuleV2 m).memSize > 0) := hm
          exact validate_func_prologue_body hFuncsB hProgB hFrameGe hFrameLe hFrameMod hSaved'
            (by simp [hm']) h

private theorem check_return_epilogue_tail {prog : Slice RInstr} {fp : RFuncPlan}
    {epStart : Std.Usize} {aEnd : RSymArena}
    (hSavedB : fp.saved_regs.val.length < 2 ^ 32)
    (h : (do
        let b6 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_val.check_epilogue_restores_at
          prog fp.saved_regs.slice fp.frame_bytes epStart 0#usize
        if b6 then
          let ra_idx ← epStart + alloc.vec.Vec.len fp.saved_regs
          let rii ← Slice.index_usize prog ra_idx
          let i13 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_instr rii
          let i14 ← fp.frame_bytes - 4#u32
          let i15 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_instr
            (magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.Rv32iInstr.Lw
              magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_RA
              magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP i14)
          if i13 != i15 then ok false
          else
            let i16 ← ra_idx + 1#usize
            let rii1 ← Slice.index_usize prog i16
            let i17 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_instr rii1
            let i18 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_instr
              (magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.Rv32iInstr.Addi
                magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP
                magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP fp.frame_bytes)
            if i17 != i18 then ok false
            else
              if alloc.vec.Vec.len aEnd.nodes < UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM then
                let i21 ← ra_idx + 2#usize
                let rii2 ← Slice.index_usize prog i21
                let i22 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_instr rii2
                let i23 ← magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.encode_instr
                  (magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.Rv32iInstr.Jalr
                    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO
                    magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_RA 0#u32)
                ok (i22 = i23)
              else ok false
        else ok false) = ok true) :
    aEnd.nodes.val.length < 4294967295 ∧
    checkEpilogueRestores (prog.val.map liftRv32iInstr) (liftRv32iFuncPlan fp).frameBytes epStart.val
      (liftRv32iFuncPlan fp).savedRegs 0 = true ∧
    (match (prog.val.map liftRv32iInstr)[epStart.val + (liftRv32iFuncPlan fp).savedRegs.length]?,
           (prog.val.map liftRv32iInstr)[epStart.val + (liftRv32iFuncPlan fp).savedRegs.length + 1]?,
           (prog.val.map liftRv32iInstr)[epStart.val + (liftRv32iFuncPlan fp).savedRegs.length + 2]? with
     | some iRa, some iSp, some iRet =>
         (encodeInstr iRa == encodeInstr (.lw V2ValidatorSpec.regRa V2ValidatorSpec.regSp (UInt32.ofNat ((liftRv32iFuncPlan fp).frameBytes - 4)))) &&
         (encodeInstr iSp == encodeInstr (.addi V2ValidatorSpec.regSp V2ValidatorSpec.regSp (UInt32.ofNat (liftRv32iFuncPlan fp).frameBytes))) &&
         (encodeInstr iRet == encodeInstr (.jalr V2ValidatorSpec.regZero V2ValidatorSpec.regRa 0))
     | _, _, _ => false) = true := by
  rcases ok_bind_elim h with ⟨b6, hb6, h⟩
  cases b6 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
  | true =>
      simp only [↓reduceIte] at h
      have hRest := check_epilogue_restores_at_spec prog fp.saved_regs.slice fp.frame_bytes epStart
        (by simpa using hSavedB) fp.saved_regs.val.length 0#usize (by simp) hb6
      have h0u : (0#usize).val = 0 := rfl
      simp only [vec_slice_val, h0u, List.drop_zero] at hRest
      rcases ok_bind_elim h with ⟨raIdx, hraIdx, h⟩
      rcases ok_bind_elim h with ⟨rii, hrii, h⟩
      rcases ok_bind_elim h with ⟨i13, hi13, h⟩
      rcases ok_bind_elim h with ⟨i14, hi14, h⟩
      rcases ok_bind_elim h with ⟨i15, hi15, h⟩
      have hraV : raIdx.val = epStart.val + fp.saved_regs.val.length := by
        have := uscalar_add_ok hraIdx; rwa [vec_len_val] at this
      have ⟨_, hgrii⟩ := slice_index_ok hrii; rw [hraV] at hgrii
      by_cases hne0 : (i13 != i15) = true
      · simp only [hne0, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
      · simp only [hne0] at h
        have hi13Eq : i13 = i15 := UScalar.eq_of_val_eq (uscalar_bne_false hne0)
        rcases ok_bind_elim h with ⟨i16, hi16, h⟩
        rcases ok_bind_elim h with ⟨rii1, hrii1, h⟩
        rcases ok_bind_elim h with ⟨i17, hi17, h⟩
        rcases ok_bind_elim h with ⟨i18, hi18, h⟩
        have hi16V : i16.val = epStart.val + fp.saved_regs.val.length + 1 := by
          have := uscalar_add_ok hi16; rwa [hraV] at this
        have ⟨_, hgrii1⟩ := slice_index_ok hrii1; rw [hi16V] at hgrii1
        by_cases hne1 : (i17 != i18) = true
        · simp only [hne1, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
        · simp only [hne1] at h
          have hi17Eq : i17 = i18 := UScalar.eq_of_val_eq (uscalar_bne_false hne1)
          by_cases hBA' : alloc.vec.Vec.len aEnd.nodes < UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM
          · simp only [hBA', ↓reduceIte] at h
            have hBA : aEnd.nodes.val.length < 4294967295 := by
              have : (alloc.vec.Vec.len aEnd.nodes).val <
                (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM).val := hBA'
              rw [vec_len_val, u32_cast_usize_val, no_sym_val] at this; exact this
            rcases ok_bind_elim h with ⟨i21, hi21, h⟩
            rcases ok_bind_elim h with ⟨rii2, hrii2, h⟩
            rcases ok_bind_elim h with ⟨i22, hi22, h⟩
            rcases ok_bind_elim h with ⟨i23, hi23, h⟩
            simp only [ok.injEq, decide_eq_true_eq] at h; subst h
            have hi21V : i21.val = epStart.val + fp.saved_regs.val.length + 2 := by
              have := uscalar_add_ok hi21; rwa [hraV] at this
            have ⟨_, hgrii2⟩ := slice_index_ok hrii2; rw [hi21V] at hgrii2
            have hSp : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP.val = V2ValidatorSpec.regSp := by
              unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_SP V2ValidatorSpec.regSp; rfl
            have hRa : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_RA.val = V2ValidatorSpec.regRa := by
              unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_RA V2ValidatorSpec.regRa; rfl
            have hZero : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO.val = V2ValidatorSpec.regZero := by
              unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO V2ValidatorSpec.regZero; rfl
            have hEnc0 : encodeInstr (liftRv32iInstr rii) =
                encodeInstr (.lw V2ValidatorSpec.regRa V2ValidatorSpec.regSp (UInt32.ofNat (fp.frame_bytes.val - 4))) := by
              have h1 := congrArg u32ToUInt32 hi13Eq
              rw [encode_instr_spec _ hi13, encode_instr_spec _ hi15] at h1
              have hi14V : i14.val = fp.frame_bytes.val - 4 := (uscalar_sub_ok hi14).2
              simpa [liftRv32iInstr, hSp, hRa, u32ToUInt32_ofNat_eq hi14V] using h1
            have hEnc1 : encodeInstr (liftRv32iInstr rii1) =
                encodeInstr (.addi V2ValidatorSpec.regSp V2ValidatorSpec.regSp (UInt32.ofNat fp.frame_bytes.val)) := by
              have h1 := congrArg u32ToUInt32 hi17Eq
              rw [encode_instr_spec _ hi17, encode_instr_spec _ hi18] at h1
              simpa [liftRv32iInstr, hSp, u32ToUInt32_ofNat_eq (x := fp.frame_bytes) rfl] using h1
            have hEnc2 : encodeInstr (liftRv32iInstr rii2) = encodeInstr (.jalr V2ValidatorSpec.regZero V2ValidatorSpec.regRa 0) := by
              have h1 := encode_instr_spec _ hi22
              have h2 := encode_instr_spec _ hi23
              rw [h1] at h2
              have h0 : u32ToUInt32 0#u32 = 0 := rfl
              simpa [liftRv32iInstr, hZero, hRa, h0] using h2
            refine ⟨hBA, by simpa [liftRv32iFuncPlan, u8sToNatList] using hRest, ?_⟩
            have hGet0 : (prog.val.map liftRv32iInstr)[epStart.val + (liftRv32iFuncPlan fp).savedRegs.length]? =
                some (liftRv32iInstr rii) := by simp [liftRv32iFuncPlan, u8sToNatList, List.getElem?_map, hgrii]
            have hGet1 : (prog.val.map liftRv32iInstr)[epStart.val + (liftRv32iFuncPlan fp).savedRegs.length + 1]? =
                some (liftRv32iInstr rii1) := by simp [liftRv32iFuncPlan, u8sToNatList, List.getElem?_map, hgrii1]
            have hGet2 : (prog.val.map liftRv32iInstr)[epStart.val + (liftRv32iFuncPlan fp).savedRegs.length + 2]? =
                some (liftRv32iInstr rii2) := by simp [liftRv32iFuncPlan, u8sToNatList, List.getElem?_map, hgrii2]
            rw [hGet0, hGet1, hGet2]; dsimp only
            simp [liftRv32iFuncPlan, hEnc0, hEnc1, hEnc2]
          · simp only [hBA', ↓reduceIte, ok.injEq, Bool.false_eq_true] at h

private theorem validate_single_rv32i_block_spec {m : magnetite_ir_v2.ModuleV2} {plan : RPlan}
    {f : magnetite_ir_v2.FunctionV2} {fp : RFuncPlan} {prog : Slice RInstr} {bi : Std.Usize}
    (hFuncsB : plan.funcs.val.length < 4294967295)
    (hProgB : prog.val.length < 2 ^ 32)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_single_rv32i_block m plan f fp prog bi = ok true) :
    validateSingleRv32iBlock (liftModuleV2 m) (liftRv32iPlan plan) (liftFunctionV2 f) (liftRv32iFuncPlan fp)
      (prog.val.map liftRv32iInstr) bi.val = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_single_rv32i_block at h
  rcases ok_bind_elim h with ⟨block, hblock, h⟩
  rcases ok_bind_elim h with ⟨bplan, hbplan, h⟩
  simp only [lift, bind_ok] at h
  have ⟨_, hgblock⟩ := vec_index_ok hblock
  have ⟨_, hgbplan⟩ := vec_index_ok hbplan
  have hStartV : (UScalar.cast .Usize bplan.start_idx).val = bplan.start_idx.val := u32_cast_usize_val bplan.start_idx
  have hEndV : (UScalar.cast .Usize bplan.end_idx).val = bplan.end_idx.val := u32_cast_usize_val bplan.end_idx
  by_cases hleSE : UScalar.cast .Usize bplan.start_idx > UScalar.cast .Usize bplan.end_idx
  · simp only [hleSE, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
  simp only [hleSE, ↓reduceIte] at h
  by_cases hleEP : UScalar.cast .Usize bplan.end_idx > Slice.len prog
  · simp only [hleEP, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
  simp only [hleEP, ↓reduceIte] at h
  by_cases hLocEq' : (alloc.vec.Vec.len bplan.param_locs != alloc.vec.Vec.len block.params) = true
  · simp only [hLocEq', ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
  simp only [hLocEq'] at h
  by_cases hPLen' : alloc.vec.Vec.len block.params ≥ UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM
  · simp only [hPLen', ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
  simp only [hPLen', ↓reduceIte] at h
  have hSE : bplan.start_idx.val ≤ bplan.end_idx.val := by
    have : ¬((UScalar.cast .Usize bplan.end_idx).val < (UScalar.cast .Usize bplan.start_idx).val) := hleSE
    rw [hStartV, hEndV] at this; omega
  have hEP : bplan.end_idx.val ≤ prog.val.length := by
    have : ¬((Slice.len prog).val < (UScalar.cast .Usize bplan.end_idx).val) := hleEP
    rw [slice_len_val, hEndV] at this; omega
  have hLocEq : bplan.param_locs.val.length = block.params.val.length := by
    have := uscalar_bne_false hLocEq'; simpa [vec_len_val] using this
  have hPLen : block.params.val.length < 4294967295 := by
    have : ¬((UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM).val ≤
      (alloc.vec.Vec.len block.params).val) := hPLen'
    rw [vec_len_val, u32_cast_usize_val, no_sym_val] at this; omega
  rcases ok_bind_elim h with ⟨⟨o, arena0⟩, hlow, h⟩; simp only [uncurry_apply_pair] at h
  cases o with
  | none => simp only [ok.injEq, Bool.false_eq_true] at h
  | some s =>
      simp only at h
      by_cases hEffLen' : alloc.vec.Vec.len s.effects ≥ UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM
      · simp only [hEffLen', ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
      simp only [hEffLen', ↓reduceIte] at h
      have hSEffB : s.effects.val.length < 4294967295 := by
        have : ¬((UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM).val ≤
          (alloc.vec.Vec.len s.effects).val) := hEffLen'
        rw [vec_len_val, u32_cast_usize_val, no_sym_val] at this; omega
      rcases ok_bind_elim h with ⟨⟨mbId, arena1⟩, hmb, h⟩; simp only [uncurry_apply_pair] at h
      rcases ok_bind_elim h with ⟨v0, hv0, h⟩
      rcases ok_bind_elim h with ⟨v1, hv1, h⟩
      rw [choose_u32_spec, bind_ok] at h
      rcases ok_bind_elim h with ⟨⟨_, backS11⟩, hmutS11, h⟩; simp only [uncurry_apply_pair, vec_deref_eq] at h
      rcases ok_bind_elim h with ⟨⟨bInit, arena2, st⟩, hinit, h⟩; simp only [uncurry_apply_pair] at h
      cases bInit with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      | true =>
          simp only [↓reduceIte] at h
          have hv0Eq : v0.val = List.replicate 32 magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM :=
            vec_from_elem_ok (cl := core.clone.CloneU32) rfl hv0
          have hv1Eq : v1.val = List.replicate fp.spill_slots.val magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM := by
            have := vec_from_elem_ok (cl := core.clone.CloneU32) rfl hv1
            rwa [u32_cast_usize_val] at this
          have hs11V : (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_S11).val = regS11 := by
            rw [u8_cast_usize_val]; unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_S11 regS11; rfl
          have ⟨_, _, hbackS11⟩ := vec_index_mut_ok hmutS11; rw [hs11V] at hbackS11
          have hmLow := lower_ir_block_sym_mono hlow
          have hmMb := intern32_mono hmb
          have ⟨hmInit, _⟩ := init_param_locs_at_mono f fp block.params.slice bplan.param_locs.slice
            (decide (m.mem_size > 0#u32)) block.params.val.length 0#usize arena1 arena2 _ st true (by simp) hinit
          -- Common setup lemma once we have `arena2.nodes.val.length < 4294967295`
          have hSetup : arena2.nodes.val.length < 4294967295 →
              lowerIrBlockSym [] (liftModuleV2 m) (liftFunctionV2 f) (liftBlockV2 block) =
                some (liftSym32Arena arena0, liftIrBlockSym s) ∧
              (liftSym32Arena arena1, mbId.val) = arenaIntern32 (liftSym32Arena arena0) .memBase ∧
              initParamLocs (liftFunctionV2 f) (liftRv32iFuncPlan fp) (decide ((liftModuleV2 m).memSize > 0))
                (liftSym32Arena arena1) (liftBlockV2 block).params (liftRv32iBlockPlan bplan).paramLocs 0
                { regs := (List.replicate 32 none).set regS11 (if (liftModuleV2 m).memSize > 0 then some mbId.val else none),
                  spills := List.replicate (liftRv32iFuncPlan fp).spillSlots none, effects := [] } =
                some (liftSym32Arena arena2, liftSymMachState st) ∧
              Sym32ArenaWF (liftSym32Arena arena2) ∧
              SymMachStateWF arena2.nodes.val.length st := by
            intro hBA2
            have hWFEmpty : Sym32ArenaWF (liftSym32Arena { nodes := alloc.vec.Vec.new RSym32 }) := by
              intro i op l r hg; simp [liftSym32Arena, alloc.vec.Vec.new] at hg
            have ⟨hLowEq, hWF0, _⟩ := lower_ir_block_sym_refines hWFEmpty hPLen (by omega) hSEffB hlow
            have ⟨hMbEq, hWF1, _, hMbLt⟩ := intern32_wf_step hWF0 (by omega) hmb
            have hSt0WF : SymMachStateWF arena1.nodes.val.length
                { regs := backS11 (if decide (m.mem_size > 0#u32) = true then mbId else magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM),
                  spills := v1, effects := alloc.vec.Vec.new RMachEff } := by
              have hBaseWF : SymMachStateWF arena1.nodes.val.length
                  { regs := v0, spills := v1, effects := alloc.vec.Vec.new RMachEff } := by
                refine ⟨by rw [hv0Eq]; simp, ?_, ?_⟩
                · intro r x hr hne; rw [hv0Eq] at hr
                  have := List.mem_of_getElem? hr; rw [List.mem_replicate] at this; exact absurd this.2 hne
                · intro sp x hs hne; rw [hv1Eq] at hs
                  have := List.mem_of_getElem? hs; rw [List.mem_replicate] at this; exact absurd this.2 hne
              exact hBaseWF.set_reg (hbackS11 _) (fun hne => by
                by_cases hm : m.mem_size > 0#u32
                · simp [hm, hMbLt]
                · simp [hm] at hne)
            have ⟨hInitEq, hWF2, hSt2WF, _, _⟩ := init_param_locs_at_refines f fp block.params.slice
              bplan.param_locs.slice (decide (m.mem_size > 0#u32)) (by simpa using hLocEq) (by simpa using hPLen)
              block.params.val.length 0#usize arena1 arena2 _ st (by simp) hWF1 hSt0WF hBA2 hinit
            have hSt0Lift : liftSymMachState
                { regs := backS11 (if decide (m.mem_size > 0#u32) = true then mbId else magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM),
                  spills := v1, effects := alloc.vec.Vec.new RMachEff } =
                { regs := (List.replicate 32 none).set regS11 (if (liftModuleV2 m).memSize > 0 then some mbId.val else none),
                  spills := List.replicate (liftRv32iFuncPlan fp).spillSlots none, effects := [] } := by
              have hChoose : liftOptSymId (if decide (m.mem_size > 0#u32) = true then mbId else magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM) =
                  if (liftModuleV2 m).memSize > 0 then some mbId.val else none := by
                by_cases hm : m.mem_size > 0#u32
                · have hm' : (liftModuleV2 m).memSize > 0 := hm
                  simp [hm, hm', liftOptSymId_of_lt (x := mbId) (by omega)]
                · have hm' : ¬((liftModuleV2 m).memSize > 0) := hm
                  simp [hm, hm', liftOptSymId_no_sym]
              simp only [liftSymMachState, liftRv32iFuncPlan, hbackS11, hv0Eq, hv1Eq,
                List.map_set, List.map_replicate, liftOptSymId_no_sym, hChoose, alloc.vec.Vec.new]; rfl
            have h0u : (0#usize).val = 0 := rfl
            simp only [vec_slice_val, h0u, List.drop_zero, hSt0Lift] at hInitEq
            refine ⟨by simpa [liftSym32Arena, alloc.vec.Vec.new] using hLowEq,
              by simpa [liftSym32] using hMbEq,
              by simpa [liftBlockV2, liftRv32iBlockPlan, liftModuleV2] using hInitEq, hWF2, hSt2WF⟩
          -- Unfold `validateSingleRv32iBlock` header
          unfold validateSingleRv32iBlock
          have hGetBlk : (liftFunctionV2 f).blocks[bi.val]? = some (liftBlockV2 block) := by
            simp [liftFunctionV2, List.getElem?_map, hgblock]
          have hGetBP : (liftRv32iFuncPlan fp).blocks[bi.val]? = some (liftRv32iBlockPlan bplan) := by
            simp [liftRv32iFuncPlan, List.getElem?_map, hgbplan]
          rw [hGetBlk, hGetBP]; dsimp only
          have hHdrCond : (decide ((liftRv32iBlockPlan bplan).startIdx > (liftRv32iBlockPlan bplan).endIdx) ||
              decide ((liftRv32iBlockPlan bplan).endIdx > (prog.val.map liftRv32iInstr).length) ||
              ((liftRv32iBlockPlan bplan).paramLocs.length != (liftBlockV2 block).params.length)) = false := by
            simp [liftRv32iBlockPlan, liftBlockV2, u32sToNatList, hLocEq]; omega
          rw [hHdrCond]; simp only [Bool.false_eq_true, ↓reduceIte]
          cases htm : block.term with
          | Jump target args =>
              rw [htm] at h; dsimp only at h
              have htV : (UScalar.cast .Usize target).val = target.val := u32_cast_usize_val target
              by_cases htGe : UScalar.cast .Usize target ≥ alloc.vec.Vec.len fp.blocks
              · simp only [htGe, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
              simp only [htGe, ↓reduceIte] at h
              rcases ok_bind_elim h with ⟨ribp, hribp, h⟩
              have ⟨_, hgr⟩ := vec_index_ok hribp; rw [htV] at hgr
              rcases ok_bind_elim h with ⟨⟨bodyEnd, jumpOk⟩, hcj, h⟩; simp only [uncurry_apply_pair] at h
              have htsV : (UScalar.cast .Usize ribp.start_idx).val = ribp.start_idx.val := u32_cast_usize_val ribp.start_idx
              have hcjEq := check_edge_jump_spec (by rw [hEndV]; omega) (by rw [htsV]; exact ribp.start_idx.hBounds) hcj
              rw [hStartV, hEndV, htsV] at hcjEq
              cases jumpOk with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
              | true =>
                  simp only [↓reduceIte] at h
                  rcases ok_bind_elim h with ⟨⟨b1, arena3, st1⟩, hse, h⟩; simp only [uncurry_apply_pair] at h
                  cases b1 with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                  | true =>
                      simp only [↓reduceIte] at h
                      rcases ok_bind_elim h with ⟨b2, hb2, h⟩
                      cases b2 with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                      | true =>
                          simp only [↓reduceIte] at h
                          split at h
                          · rename_i hBA3'
                            have hBA3 : arena3.nodes.val.length < 4294967295 := by
                              have : (alloc.vec.Vec.len arena3.nodes).val <
                                (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM).val := hBA3'
                              rw [vec_len_val, u32_cast_usize_val, no_sym_val] at this; exact this
                            have ⟨hmA3, _⟩ := sym_exec_range_at_mono m plan fp prog bodyEnd true false _
                              (UScalar.cast .Usize bplan.start_idx) arena2 arena3 st st1 true rfl hse
                            have hEffEq := mach_effects_eq_spec st1.effects.slice s.effects.slice true hb2
                            simp only [vec_slice_val] at hEffEq
                            have hEffEqL : st1.effects.val.map liftMachEffect = s.effects.val.map liftMachEffect :=
                              beq_iff_eq.mp hEffEq.symm
                            have hSt1EffB : st1.effects.val.length < 4294967295 := by
                              have := congrArg List.length hEffEqL; simp at this; omega
                            have ⟨hLowEq, hMbEq, hInitEq, hWF2, hSt2WF⟩ := hSetup (by omega)
                            have ⟨hSeEq, _, _, _, _⟩ := sym_exec_range_at_refines m plan fp prog bodyEnd true false
                              hFuncsB hProgB _ (UScalar.cast .Usize bplan.start_idx) arena2 arena3 st st1
                              rfl hWF2 hSt2WF hBA3 hSt1EffB hse
                            have hMatch := check_locs_match_pairs_at_spec st1 ribp.param_locs.slice s.edge1_pairs.slice
                              ribp.param_locs.val.length 0#usize (by simp) (by simpa [vec_deref_eq] using h)
                            have h0u : (0#usize).val = 0 := rfl
                            simp only [vec_slice_val, h0u, List.drop_zero] at hMatch
                            rw [hLowEq]; dsimp only; rw [← hMbEq]; dsimp only; rw [hInitEq]; dsimp only
                            simp only [liftBlockV2, htm, liftTermV2]
                            have hGetT : (liftRv32iFuncPlan fp).blocks[target.val]? = some (liftRv32iBlockPlan ribp) := by
                              simp [liftRv32iFuncPlan, List.getElem?_map, hgr]
                            rw [hGetT]
                            simp only [liftRv32iBlockPlan, ← hcjEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            have hSeEq' : symExecRange (liftSym32Arena arena2) (liftModuleV2 m) (liftRv32iPlan plan)
                                (liftRv32iFuncPlan fp) (prog.val.map liftRv32iInstr) bplan.start_idx.val bodyEnd.val
                                true false (liftSymMachState st) = some (liftSym32Arena arena3, liftSymMachState st1) := by
                              unfold symExecRange; simpa [hStartV] using hSeEq
                            rw [hSeEq']; dsimp only
                            have hEffBeq : ((liftSymMachState st1).effects == (liftIrBlockSym s).effects) = true := by
                              simp [liftSymMachState, liftIrBlockSym, hEffEqL]
                            rw [hEffBeq, Bool.true_and]
                            simpa [liftIrBlockSym] using hMatch
                          · simp only [ok.injEq, Bool.false_eq_true] at h
          | BrIf cond thenTarget thenArgs elseTarget elseArgs =>
              rw [htm] at h; dsimp only at h
              have hBrV : (UScalar.cast .Usize bplan.br_idx).val = bplan.br_idx.val := u32_cast_usize_val bplan.br_idx
              have hSt2V : (UScalar.cast .Usize bplan.else_stub_idx).val = bplan.else_stub_idx.val := u32_cast_usize_val bplan.else_stub_idx
              by_cases hBrGe : UScalar.cast .Usize bplan.br_idx < UScalar.cast .Usize bplan.start_idx
              · simp only [hBrGe, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
              simp only [hBrGe, ↓reduceIte] at h
              rcases ok_bind_elim h with ⟨i10, hi10, h⟩
              have hi10V : i10.val = bplan.br_idx.val + 1 := by have := uscalar_add_ok hi10; rwa [hBrV] at this
              by_cases hI10Le : i10 > UScalar.cast .Usize bplan.else_stub_idx
              · simp only [hI10Le, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
              simp only [hI10Le, ↓reduceIte] at h
              by_cases hSt2Le : UScalar.cast .Usize bplan.else_stub_idx > UScalar.cast .Usize bplan.end_idx
              · simp only [hSt2Le, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
              simp only [hSt2Le, ↓reduceIte] at h
              have hBrGeN : ¬(bplan.br_idx.val < bplan.start_idx.val) := by
                have : ¬((UScalar.cast .Usize bplan.br_idx).val < (UScalar.cast .Usize bplan.start_idx).val) := hBrGe
                rw [hBrV, hStartV] at this; exact this
              have hI10LeN : ¬(bplan.br_idx.val + 1 > bplan.else_stub_idx.val) := by
                have : ¬((UScalar.cast .Usize bplan.else_stub_idx).val < i10.val) := hI10Le
                rw [hSt2V, hi10V] at this; omega
              have hSt2LeN : ¬(bplan.else_stub_idx.val > bplan.end_idx.val) := by
                have : ¬((UScalar.cast .Usize bplan.end_idx).val < (UScalar.cast .Usize bplan.else_stub_idx).val) := hSt2Le
                rw [hEndV, hSt2V] at this; omega
              rcases ok_bind_elim h with ⟨⟨b1, arena3, st1⟩, hse, h⟩; simp only [uncurry_apply_pair] at h
              cases b1 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
              | true =>
                  simp only [↓reduceIte] at h
                  rcases ok_bind_elim h with ⟨b2, hb2, h⟩
                  cases b2 with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                  | true =>
                      simp only [↓reduceIte] at h
                      rcases ok_bind_elim h with ⟨rii, hrii, h⟩
                      have ⟨_, hgrii⟩ := slice_index_ok hrii; rw [hBrV] at hgrii
                      rcases as_branch_zero_spec rii with ⟨o1, ho1, ho1Eq⟩
                      rw [ho1, bind_ok] at h
                      cases o1 with
                      | none => simp only [ok.injEq, Bool.false_eq_true] at h
                      | some brInfo =>
                          rcases brInfo with ⟨isBne, condReg, imm13⟩
                          rcases ok_bind_elim h with ⟨⟨o2, arena4⟩, hrd, h⟩; simp only [uncurry_apply_pair] at h
                          rw [opt_u32_eq_spec, bind_ok] at h
                          cases hcEq : (o2.map u32ToUInt32 == some (u32ToUInt32 s.cond_sym)) with
                          | false => simp only [hcEq, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                          | true =>
                              simp only [hcEq, ↓reduceIte] at h
                              rcases ok_bind_elim h with ⟨s13, hs13, h⟩
                              have ⟨r13, hr13, hs13Eq⟩ := sext13_spec imm13
                              rw [hr13, ok.injEq] at hs13
                              rw [hs13] at hs13Eq
                              by_cases hnePc : (core.num.U32.wrapping_add
                                  (core.num.U32.wrapping_mul (UScalar.cast .U32 (UScalar.cast .Usize bplan.br_idx)) 4#u32) s13 !=
                                  core.num.U32.wrapping_mul (UScalar.cast .U32 (UScalar.cast .Usize bplan.else_stub_idx)) 4#u32) = true
                              · simp only [hnePc, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
                              · simp only [hnePc] at h
                                have hPcEq : core.num.U32.wrapping_add
                                    (core.num.U32.wrapping_mul (UScalar.cast .U32 (UScalar.cast .Usize bplan.br_idx)) 4#u32) s13 =
                                    core.num.U32.wrapping_mul (UScalar.cast .U32 (UScalar.cast .Usize bplan.else_stub_idx)) 4#u32 :=
                                  UScalar.eq_of_val_eq (uscalar_bne_false hnePc)
                                rcases ok_bind_elim h with ⟨stSec, hcl, h⟩
                                have hClEq := clone_sym_mach_state_no_effects_spec st1 stSec hcl
                                have hEffEq := mach_effects_eq_spec st1.effects.slice s.effects.slice true hb2
                                simp only [vec_slice_val] at hEffEq
                                have hEffEqL : st1.effects.val.map liftMachEffect = s.effects.val.map liftMachEffect :=
                                  beq_iff_eq.mp hEffEq.symm
                                have hSt1EffB : st1.effects.val.length < 4294967295 := by
                                  have := congrArg List.length hEffEqL; simp at this; omega
                                have hCondSym : ∃ cSym, o2 = some cSym ∧ cSym.val = s.cond_sym.val := by
                                  cases o2 with
                                  | none => simp at hcEq
                                  | some c =>
                                      simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at hcEq
                                      exact ⟨c, rfl, by rw [u32ToUInt32_inj.mp hcEq]⟩
                                rcases hCondSym with ⟨cSym, rfl, hcSymV⟩
                                have hBrPcU : u32ToUInt32 (core.num.U32.wrapping_mul
                                    (UScalar.cast .U32 (UScalar.cast .Usize bplan.br_idx)) 4#u32) =
                                    UInt32.ofNat bplan.br_idx.val * 4 := by
                                  rw [u32ToUInt32_wrapping_mul, u32ToUInt32_ofNat_eq (usize_cast_u32_val (x := UScalar.cast .Usize bplan.br_idx) (by rw [hBrV]; omega))]; rw [hBrV]; rfl
                                have hSt2PcU : u32ToUInt32 (core.num.U32.wrapping_mul
                                    (UScalar.cast .U32 (UScalar.cast .Usize bplan.else_stub_idx)) 4#u32) =
                                    UInt32.ofNat bplan.else_stub_idx.val * 4 := by
                                  rw [u32ToUInt32_wrapping_mul, u32ToUInt32_ofNat_eq (usize_cast_u32_val (x := UScalar.cast .Usize bplan.else_stub_idx) (by rw [hSt2V]; omega))]; rw [hSt2V]; rfl
                                have hPcEqU : UInt32.ofNat bplan.br_idx.val * 4 + sext13 (u32ToUInt32 imm13) =
                                    UInt32.ofNat bplan.else_stub_idx.val * 4 := by
                                  have h1 := congrArg u32ToUInt32 hPcEq
                                  rw [u32ToUInt32_wrapping_add, hBrPcU, hs13Eq, hSt2PcU] at h1; exact h1
                                have ⟨hmA3, _⟩ := sym_exec_range_at_mono m plan fp prog (UScalar.cast .Usize bplan.br_idx)
                                  true false _ (UScalar.cast .Usize bplan.start_idx) arena2 arena3 st st1 true rfl hse
                                have hmA4 := read_sym_reg_mono hrd
                                -- Both `isBne = true` and `isBne = false` follow the exact same 2-edge pattern
                                cases isBne with
                                | true =>
                                    simp only [↓reduceIte] at h
                                    rcases ok_bind_elim h with ⟨⟨b4, arena5⟩, hv1, h⟩; simp only [uncurry_apply_pair] at h
                                    cases b4 with
                                    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                                    | true =>
                                        simp only [↓reduceIte] at h
                                        rcases ok_bind_elim h with ⟨⟨b5, arena6⟩, hv2, h⟩
                                        simp only [uncurry_apply_pair, ok.injEq] at h; subst h
                                        have hm5 := validate_edge_slice_mono hv1
                                        have hm6 := validate_edge_slice_mono hv2
                                        have hBA5 : arena5.nodes.val.length < 4294967295 := validate_edge_slice_bound hv1
                                        have ⟨hLowEq, hMbEq, hInitEq, hWF2, hSt2WF⟩ := hSetup (by omega)
                                        have ⟨hSeEq, hWF3, hSt3WF, _, _⟩ := sym_exec_range_at_refines m plan fp prog
                                          (UScalar.cast .Usize bplan.br_idx) true false hFuncsB hProgB _
                                          (UScalar.cast .Usize bplan.start_idx) arena2 arena3 st st1
                                          rfl hWF2 hSt2WF (by omega) hSt1EffB hse
                                        have ⟨⟨hRdEq, hWF4, _⟩, _⟩ := read_sym_reg_refines hWF3 hSt3WF (by omega) hrd
                                        have hSt4WF := hSt3WF.mono hmA4
                                        have ⟨hV1Eq, hWF5, hm5', _⟩ := validate_edge_slice_refines hWF4 hSt4WF
                                          hFuncsB hProgB hSt1EffB hv1
                                        have hStSecWF : SymMachStateWF arena5.nodes.val.length stSec := by
                                          rcases hClEq with ⟨hr, hs, _⟩
                                          have := hSt4WF.mono hm5'
                                          exact ⟨by rw [hr, this.1], fun r x h1 h2 => this.2.1 r x (by rwa [← hr]) h2,
                                            fun sp x h1 h2 => this.2.2 sp x (by rwa [← hs]) h2⟩
                                        have hStSecEffB : stSec.effects.val.length < 4294967295 := by
                                          rw [hClEq.2.2]; simp
                                        have ⟨hV2Eq, _, _, _⟩ := validate_edge_slice_refines hWF5 hStSecWF
                                          hFuncsB hProgB hStSecEffB hv2
                                        rw [hLowEq]; dsimp only; rw [← hMbEq]; dsimp only; rw [hInitEq]; dsimp only
                                        simp only [liftBlockV2, htm, liftTermV2, liftRv32iBlockPlan,
                                          hBrGeN, hI10LeN, hSt2LeN, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                                        have hSeEq' : symExecRange (liftSym32Arena arena2) (liftModuleV2 m) (liftRv32iPlan plan)
                                            (liftRv32iFuncPlan fp) (prog.val.map liftRv32iInstr) bplan.start_idx.val bplan.br_idx.val
                                            true false (liftSymMachState st) = some (liftSym32Arena arena3, liftSymMachState st1) := by
                                          unfold symExecRange; simpa [hStartV, hBrV] using hSeEq
                                        rw [hSeEq']; dsimp only
                                        have hEffBne : ((liftSymMachState st1).effects != (liftIrBlockSym s).effects) = false := by
                                          simp [liftSymMachState, liftIrBlockSym, hEffEqL]
                                        rw [hEffBne]; simp only [Bool.false_eq_true, ↓reduceIte]
                                        have hGetBr : (prog.val.map liftRv32iInstr)[bplan.br_idx.val]? = some (liftRv32iInstr rii) := by
                                          simp [List.getElem?_map, hgrii]
                                        rw [hGetBr]; dsimp only
                                        rw [← ho1Eq]; dsimp only [Option.map_some]
                                        rw [hRdEq]; dsimp only
                                        have hCond2 : ((cSym.val != (liftIrBlockSym s).condSym) ||
                                            (UInt32.ofNat bplan.br_idx.val * 4 + sext13 (u32ToUInt32 imm13) !=
                                             UInt32.ofNat bplan.else_stub_idx.val * 4)) = false := by
                                          simp [liftIrBlockSym, hcSymV, hPcEqU]
                                        simp only [hCond2, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
                                        have hV1Eq' : validateEdgeSlice (liftSym32Arena arena4) (liftModuleV2 m)
                                            (liftRv32iPlan plan) (liftRv32iFuncPlan fp) (prog.val.map liftRv32iInstr)
                                            (bplan.br_idx.val + 1) bplan.else_stub_idx.val elseTarget.val
                                            (liftIrBlockSym s).edge2Pairs (liftSymMachState st1) = some (liftSym32Arena arena5) := by
                                          simpa [hi10V, hSt2V, vec_slice_val, liftIrBlockSym] using hV1Eq
                                        rw [hV1Eq']; dsimp only
                                        have hStSecLift : liftSymMachState stSec =
                                            { regs := (liftSymMachState st1).regs, spills := (liftSymMachState st1).spills, effects := [] } := by
                                          rcases hClEq with ⟨hr, hs, he⟩; simp [liftSymMachState, hr, hs, he]
                                        have hV2Eq' : validateEdgeSlice (liftSym32Arena arena5) (liftModuleV2 m)
                                            (liftRv32iPlan plan) (liftRv32iFuncPlan fp) (prog.val.map liftRv32iInstr)
                                            bplan.else_stub_idx.val bplan.end_idx.val thenTarget.val
                                            (liftIrBlockSym s).edge1Pairs
                                            { regs := (liftSymMachState st1).regs, spills := (liftSymMachState st1).spills, effects := [] } =
                                            some (liftSym32Arena arena6) := by
                                          simpa [hSt2V, hEndV, vec_slice_val, liftIrBlockSym, hStSecLift] using hV2Eq
                                        rw [hV2Eq']; rfl
                                | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte] at h
                                    rcases ok_bind_elim h with ⟨⟨b4, arena5⟩, hv1, h⟩; simp only [uncurry_apply_pair] at h
                                    cases b4 with
                                    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                                    | true =>
                                        simp only [↓reduceIte] at h
                                        rcases ok_bind_elim h with ⟨⟨b5, arena6⟩, hv2, h⟩
                                        simp only [uncurry_apply_pair, ok.injEq] at h; subst h
                                        have hm5 := validate_edge_slice_mono hv1
                                        have hBA5 : arena5.nodes.val.length < 4294967295 := validate_edge_slice_bound hv1
                                        have ⟨hLowEq, hMbEq, hInitEq, hWF2, hSt2WF⟩ := hSetup (by omega)
                                        have ⟨hSeEq, hWF3, hSt3WF, _, _⟩ := sym_exec_range_at_refines m plan fp prog
                                          (UScalar.cast .Usize bplan.br_idx) true false hFuncsB hProgB _
                                          (UScalar.cast .Usize bplan.start_idx) arena2 arena3 st st1
                                          rfl hWF2 hSt2WF (by omega) hSt1EffB hse
                                        have ⟨⟨hRdEq, hWF4, _⟩, _⟩ := read_sym_reg_refines hWF3 hSt3WF (by omega) hrd
                                        have hSt4WF := hSt3WF.mono hmA4
                                        have ⟨hV1Eq, hWF5, hm5', _⟩ := validate_edge_slice_refines hWF4 hSt4WF
                                          hFuncsB hProgB hSt1EffB hv1
                                        have hStSecWF : SymMachStateWF arena5.nodes.val.length stSec := by
                                          rcases hClEq with ⟨hr, hs, _⟩
                                          have := hSt4WF.mono hm5'
                                          exact ⟨by rw [hr, this.1], fun r x h1 h2 => this.2.1 r x (by rwa [← hr]) h2,
                                            fun sp x h1 h2 => this.2.2 sp x (by rwa [← hs]) h2⟩
                                        have hStSecEffB : stSec.effects.val.length < 4294967295 := by
                                          rw [hClEq.2.2]; simp
                                        have ⟨hV2Eq, _, _, _⟩ := validate_edge_slice_refines hWF5 hStSecWF
                                          hFuncsB hProgB hStSecEffB hv2
                                        rw [hLowEq]; dsimp only; rw [← hMbEq]; dsimp only; rw [hInitEq]; dsimp only
                                        simp only [liftBlockV2, htm, liftTermV2, liftRv32iBlockPlan,
                                          hBrGeN, hI10LeN, hSt2LeN, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                                        have hSeEq' : symExecRange (liftSym32Arena arena2) (liftModuleV2 m) (liftRv32iPlan plan)
                                            (liftRv32iFuncPlan fp) (prog.val.map liftRv32iInstr) bplan.start_idx.val bplan.br_idx.val
                                            true false (liftSymMachState st) = some (liftSym32Arena arena3, liftSymMachState st1) := by
                                          unfold symExecRange; simpa [hStartV, hBrV] using hSeEq
                                        rw [hSeEq']; dsimp only
                                        have hEffBne : ((liftSymMachState st1).effects != (liftIrBlockSym s).effects) = false := by
                                          simp [liftSymMachState, liftIrBlockSym, hEffEqL]
                                        rw [hEffBne]; simp only [Bool.false_eq_true, ↓reduceIte]
                                        have hGetBr : (prog.val.map liftRv32iInstr)[bplan.br_idx.val]? = some (liftRv32iInstr rii) := by
                                          simp [List.getElem?_map, hgrii]
                                        rw [hGetBr]; dsimp only
                                        rw [← ho1Eq]; dsimp only [Option.map_some]
                                        rw [hRdEq]; dsimp only
                                        have hCond2 : ((cSym.val != (liftIrBlockSym s).condSym) ||
                                            (UInt32.ofNat bplan.br_idx.val * 4 + sext13 (u32ToUInt32 imm13) !=
                                             UInt32.ofNat bplan.else_stub_idx.val * 4)) = false := by
                                          simp [liftIrBlockSym, hcSymV, hPcEqU]
                                        simp only [hCond2, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
                                        have hV1Eq' : validateEdgeSlice (liftSym32Arena arena4) (liftModuleV2 m)
                                            (liftRv32iPlan plan) (liftRv32iFuncPlan fp) (prog.val.map liftRv32iInstr)
                                            (bplan.br_idx.val + 1) bplan.else_stub_idx.val thenTarget.val
                                            (liftIrBlockSym s).edge1Pairs (liftSymMachState st1) = some (liftSym32Arena arena5) := by
                                          simpa [hi10V, hSt2V, vec_slice_val, liftIrBlockSym] using hV1Eq
                                        rw [hV1Eq']; dsimp only
                                        have hStSecLift : liftSymMachState stSec =
                                            { regs := (liftSymMachState st1).regs, spills := (liftSymMachState st1).spills, effects := [] } := by
                                          rcases hClEq with ⟨hr, hs, he⟩; simp [liftSymMachState, hr, hs, he]
                                        have hV2Eq' : validateEdgeSlice (liftSym32Arena arena5) (liftModuleV2 m)
                                            (liftRv32iPlan plan) (liftRv32iFuncPlan fp) (prog.val.map liftRv32iInstr)
                                            bplan.else_stub_idx.val bplan.end_idx.val elseTarget.val
                                            (liftIrBlockSym s).edge2Pairs
                                            { regs := (liftSymMachState st1).regs, spills := (liftSymMachState st1).spills, effects := [] } =
                                            some (liftSym32Arena arena6) := by
                                          simpa [hSt2V, hEndV, vec_slice_val, liftIrBlockSym, hStSecLift] using hV2Eq
                                        rw [hV2Eq']; rfl
          | Return val =>
              rw [htm] at h; dsimp only at h
              rcases ok_bind_elim h with ⟨epLen, hepLen, h⟩
              rcases ok_bind_elim h with ⟨i11, hi11, h⟩
              have hepLenV : epLen.val = fp.saved_regs.val.length + 3 := by
                have := uscalar_add_ok hepLen; rwa [vec_len_val] at this
              have hi11V : i11.val = bplan.start_idx.val + (fp.saved_regs.val.length + 3) := by
                have := uscalar_add_ok hi11; rwa [hStartV, hepLenV] at this
              by_cases hEndGe : UScalar.cast .Usize bplan.end_idx < i11
              · simp only [hEndGe, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
              simp only [hEndGe, ↓reduceIte] at h
              have hEndGeN : ¬(bplan.end_idx.val < bplan.start_idx.val + (fp.saved_regs.val.length + 3)) := by
                have : ¬((UScalar.cast .Usize bplan.end_idx).val < i11.val) := hEndGe
                rw [hEndV, hi11V] at this; exact this
              have hSavedB : fp.saved_regs.val.length < 2 ^ 32 := by omega
              rcases ok_bind_elim h with ⟨epStart, hepStart, h⟩
              have hepStartV : epStart.val = bplan.end_idx.val - (fp.saved_regs.val.length + 3) := by
                have := (uscalar_sub_ok hepStart).2; rwa [hEndV, hepLenV] at this
              rcases ok_bind_elim h with ⟨⟨b1, arena3, st1⟩, hse, h⟩; simp only [uncurry_apply_pair] at h
              cases b1 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
              | true =>
                  simp only [↓reduceIte] at h
                  rcases ok_bind_elim h with ⟨b2, hb2, h⟩
                  cases b2 with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                  | true =>
                      simp only [↓reduceIte] at h
                      rcases ok_bind_elim h with ⟨⟨o1, arena4⟩, hrd1, h⟩; simp only [uncurry_apply_pair] at h
                      rw [opt_u32_eq_spec, bind_ok] at h
                      cases ha0Eq : (o1.map u32ToUInt32 == some (u32ToUInt32 s.ret_pair.1)) with
                      | false => simp only [ha0Eq, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                      | true =>
                          simp only [ha0Eq, ↓reduceIte] at h
                          rw [intTy_is_64_spec, bind_ok] at h
                          have hA0Sym : ∃ a0s, o1 = some a0s ∧ a0s.val = s.ret_pair.1.val := by
                            cases o1 with
                            | none => simp at ha0Eq
                            | some c =>
                                simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at ha0Eq
                                exact ⟨c, rfl, by rw [u32ToUInt32_inj.mp ha0Eq]⟩
                          rcases hA0Sym with ⟨a0s, rfl, ha0V⟩
                          have hEffEq := mach_effects_eq_spec st1.effects.slice s.effects.slice true hb2
                          simp only [vec_slice_val] at hEffEq
                          have hEffEqL : st1.effects.val.map liftMachEffect = s.effects.val.map liftMachEffect :=
                            beq_iff_eq.mp hEffEq.symm
                          have hSt1EffB : st1.effects.val.length < 4294967295 := by
                            have := congrArg List.length hEffEqL; simp at this; omega
                          have ⟨hmA3, _⟩ := sym_exec_range_at_mono m plan fp prog epStart true false _
                            (UScalar.cast .Usize bplan.start_idx) arena2 arena3 st st1 true rfl hse
                          have hmA4 := read_sym_reg_mono hrd1
                          have hRa0 : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0.val = V2ValidatorSpec.regA0 := by
                            unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A0 V2ValidatorSpec.regA0; rfl
                          have hRa1 : magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A1.val = V2ValidatorSpec.regA1 := by
                            unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_A1 V2ValidatorSpec.regA1; rfl
                          cases h64 : (liftIntTy f.ret_ty).is64 with
                          | true =>
                              simp only [h64, ↓reduceIte] at h
                              rcases ok_bind_elim h with ⟨⟨o2, arena5⟩, hrd2, h⟩; simp only [uncurry_apply_pair] at h
                              rw [opt_u32_eq_spec, bind_ok] at h
                              cases ha1Eq : (o2.map u32ToUInt32 == some (u32ToUInt32 s.ret_pair.2)) with
                              | false => simp only [ha1Eq, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                              | true =>
                                  simp only [ha1Eq, ↓reduceIte] at h
                                  have hA1Sym : ∃ a1s, o2 = some a1s ∧ a1s.val = s.ret_pair.2.val := by
                                    cases o2 with
                                    | none => simp at ha1Eq
                                    | some c =>
                                        simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at ha1Eq
                                        exact ⟨c, rfl, by rw [u32ToUInt32_inj.mp ha1Eq]⟩
                                  rcases hA1Sym with ⟨a1s, rfl, ha1V⟩
                                  have hmA5 := read_sym_reg_mono hrd2
                                  have ⟨hBA5, hRest, hTailMatch⟩ := check_return_epilogue_tail hSavedB h
                                  have ⟨hLowEq, hMbEq, hInitEq, hWF2, hSt2WF⟩ := hSetup (by omega)
                                  have ⟨hSeEq, hWF3, hSt3WF, _, _⟩ := sym_exec_range_at_refines m plan fp prog epStart
                                    true false hFuncsB hProgB _ (UScalar.cast .Usize bplan.start_idx) arena2 arena3
                                    st st1 rfl hWF2 hSt2WF (by omega) hSt1EffB hse
                                  have ⟨⟨hRd1Eq, hWF4, _⟩, _⟩ := read_sym_reg_refines hWF3 hSt3WF (by omega) hrd1
                                  have ⟨⟨hRd2Eq, _, _⟩, _⟩ := read_sym_reg_refines hWF4 (hSt3WF.mono hmA4) hBA5 hrd2
                                  rw [hLowEq]; dsimp only; rw [← hMbEq]; dsimp only; rw [hInitEq]; dsimp only
                                  have hEndGeN' : ¬((liftRv32iBlockPlan bplan).endIdx <
                                      (liftRv32iBlockPlan bplan).startIdx + ((liftRv32iFuncPlan fp).savedRegs.length + 3)) := by
                                    simp [liftRv32iBlockPlan, liftRv32iFuncPlan, u8sToNatList]; omega
                                  have hepStartV' : epStart.val =
                                      (liftRv32iBlockPlan bplan).endIdx - ((liftRv32iFuncPlan fp).savedRegs.length + 3) := by
                                    simp [liftRv32iBlockPlan, liftRv32iFuncPlan, u8sToNatList, hepStartV]
                                  simp only [liftBlockV2, htm, liftTermV2, hEndGeN', ↓reduceIte]
                                  have hSeEq' : symExecRange (liftSym32Arena arena2) (liftModuleV2 m) (liftRv32iPlan plan)
                                      (liftRv32iFuncPlan fp) (prog.val.map liftRv32iInstr) (liftRv32iBlockPlan bplan).startIdx
                                      ((liftRv32iBlockPlan bplan).endIdx - ((liftRv32iFuncPlan fp).savedRegs.length + 3))
                                      true false (liftSymMachState st) =
                                      some (liftSym32Arena arena3, liftSymMachState st1) := by
                                    unfold symExecRange
                                    simpa [liftRv32iBlockPlan, liftRv32iFuncPlan, u8sToNatList, hStartV, hepStartV] using hSeEq
                                  rw [hSeEq']; dsimp only
                                  have hEffBne : ((liftSymMachState st1).effects != (liftIrBlockSym s).effects) = false := by
                                    simp [liftSymMachState, liftIrBlockSym, hEffEqL]
                                  rw [hEffBne]; simp only [Bool.false_eq_true, ↓reduceIte]
                                  rw [hRa0] at hRd1Eq; rw [hRa1] at hRd2Eq
                                  rw [hRd1Eq]; dsimp only
                                  simp only [liftIrBlockSym, ha0V, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                                  have hF64 : (liftFunctionV2 f).retTy.is64 = true := h64
                                  rw [hF64]; simp only [↓reduceIte, hRd2Eq, ha1V, beq_self_eq_true,
                                    Bool.not_true, Bool.false_eq_true]
                                  rw [hepStartV'] at hRest hTailMatch
                                  rw [hRest]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                  exact hTailMatch
                          | false =>
                              simp only [h64, Bool.false_eq_true, ↓reduceIte] at h
                              have ⟨hBA4, hRest, hTailMatch⟩ := check_return_epilogue_tail hSavedB h
                              have ⟨hLowEq, hMbEq, hInitEq, hWF2, hSt2WF⟩ := hSetup (by omega)
                              have ⟨hSeEq, hWF3, hSt3WF, _, _⟩ := sym_exec_range_at_refines m plan fp prog epStart
                                true false hFuncsB hProgB _ (UScalar.cast .Usize bplan.start_idx) arena2 arena3
                                st st1 rfl hWF2 hSt2WF (by omega) hSt1EffB hse
                              have ⟨⟨hRd1Eq, _, _⟩, _⟩ := read_sym_reg_refines hWF3 hSt3WF hBA4 hrd1
                              rw [hLowEq]; dsimp only; rw [← hMbEq]; dsimp only; rw [hInitEq]; dsimp only
                              have hEndGeN' : ¬((liftRv32iBlockPlan bplan).endIdx <
                                  (liftRv32iBlockPlan bplan).startIdx + ((liftRv32iFuncPlan fp).savedRegs.length + 3)) := by
                                simp [liftRv32iBlockPlan, liftRv32iFuncPlan, u8sToNatList]; omega
                              have hepStartV' : epStart.val =
                                  (liftRv32iBlockPlan bplan).endIdx - ((liftRv32iFuncPlan fp).savedRegs.length + 3) := by
                                simp [liftRv32iBlockPlan, liftRv32iFuncPlan, u8sToNatList, hepStartV]
                              simp only [liftBlockV2, htm, liftTermV2, hEndGeN', ↓reduceIte]
                              have hSeEq' : symExecRange (liftSym32Arena arena2) (liftModuleV2 m) (liftRv32iPlan plan)
                                  (liftRv32iFuncPlan fp) (prog.val.map liftRv32iInstr) (liftRv32iBlockPlan bplan).startIdx
                                  ((liftRv32iBlockPlan bplan).endIdx - ((liftRv32iFuncPlan fp).savedRegs.length + 3))
                                  true false (liftSymMachState st) =
                                  some (liftSym32Arena arena3, liftSymMachState st1) := by
                                unfold symExecRange
                                simpa [liftRv32iBlockPlan, liftRv32iFuncPlan, u8sToNatList, hStartV, hepStartV] using hSeEq
                              rw [hSeEq']; dsimp only
                              have hEffBne : ((liftSymMachState st1).effects != (liftIrBlockSym s).effects) = false := by
                                simp [liftSymMachState, liftIrBlockSym, hEffEqL]
                              rw [hEffBne]; simp only [Bool.false_eq_true, ↓reduceIte]
                              rw [hRa0] at hRd1Eq; rw [hRd1Eq]; dsimp only
                              simp only [liftIrBlockSym, ha0V, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                              have hF64 : (liftFunctionV2 f).retTy.is64 = false := h64
                              rw [hF64]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
                              rw [hepStartV'] at hRest hTailMatch
                              rw [hRest]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                              exact hTailMatch
          | Trap =>
              rw [htm] at h; dsimp only at h
              by_cases hEndLe : UScalar.cast .Usize bplan.end_idx ≤ UScalar.cast .Usize bplan.start_idx
              · simp only [hEndLe, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
              simp only [hEndLe, ↓reduceIte] at h
              have hEndGtN : ¬(bplan.end_idx.val ≤ bplan.start_idx.val) := by
                have : ¬((UScalar.cast .Usize bplan.end_idx).val ≤ (UScalar.cast .Usize bplan.start_idx).val) := hEndLe
                rwa [hStartV, hEndV] at this
              rcases ok_bind_elim h with ⟨trapIdx, hTrapIdx, h⟩
              have hTrapIdxV : trapIdx.val = bplan.end_idx.val - 1 := by
                have hsub := uscalar_sub_ok hTrapIdx
                rw [hEndV] at hsub; exact hsub.2
              rcases ok_bind_elim h with ⟨⟨b1, arena3, st1⟩, hse, h⟩; simp only [uncurry_apply_pair] at h
              cases b1 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
              | true =>
                  simp only [↓reduceIte] at h
                  rcases ok_bind_elim h with ⟨b2, hb2, h⟩
                  cases b2 with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                  | true =>
                      simp only [↓reduceIte] at h
                      split at h
                      · rename_i hBA3'
                        have hBA3 : arena3.nodes.val.length < 4294967295 := by
                          have : (alloc.vec.Vec.len arena3.nodes).val <
                            (UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM).val := hBA3'
                          rw [vec_len_val, u32_cast_usize_val, no_sym_val] at this; exact this
                        rcases ok_bind_elim h with ⟨rii, hrii, h⟩
                        rcases ok_bind_elim h with ⟨i12, hi12, h⟩
                        rcases ok_bind_elim h with ⟨i13, hi13, h⟩
                        simp only [ok.injEq, decide_eq_true_eq] at h
                        have hEffEq := mach_effects_eq_spec st1.effects.slice s.effects.slice true hb2
                        simp only [vec_slice_val] at hEffEq
                        have hEffEqL : st1.effects.val.map liftMachEffect = s.effects.val.map liftMachEffect :=
                          beq_iff_eq.mp hEffEq.symm
                        have hSt1EffB : st1.effects.val.length < 4294967295 := by
                          have := congrArg List.length hEffEqL; simp at this; omega
                        have ⟨hmA3, _⟩ := sym_exec_range_at_mono m plan fp prog trapIdx true false _
                          (UScalar.cast .Usize bplan.start_idx) arena2 arena3 st st1 true rfl hse
                        have ⟨hLowEq, hMbEq, hInitEq, hWF2, hSt2WF⟩ := hSetup (by omega)
                        have ⟨hSeEq, _, _, _, _⟩ := sym_exec_range_at_refines m plan fp prog trapIdx true false
                          hFuncsB hProgB _ (UScalar.cast .Usize bplan.start_idx) arena2 arena3 st st1
                          rfl hWF2 hSt2WF hBA3 hSt1EffB hse
                        have ⟨_, hgr⟩ := slice_index_ok hrii
                        rw [hTrapIdxV] at hgr
                        have hEnc12 := encode_instr_spec rii hi12
                        have hEnc13 := encode_instr_spec _ hi13
                        have hEncEq : Magnetite.Rv32i.Encode.encodeInstr (liftRv32iInstr rii) =
                            Magnetite.Rv32i.Encode.encodeInstr (.jal Magnetite.Rv32i.V2ValidatorSpec.regZero 0) := by
                          have h := congrArg u32ToUInt32 h
                          rw [hEnc12, hEnc13] at h
                          have hRhs : liftRv32iInstr
                              (magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.Rv32iInstr.Jal
                                magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO 0#u32) =
                              .jal Magnetite.Rv32i.V2ValidatorSpec.regZero 0 := by
                            dsimp only [liftRv32iInstr, Magnetite.Rv32i.V2ValidatorSpec.regZero]
                            simp [magnetite_ir_v2.magnetite_v2_validator.rv32i_isa.REG_ZERO, u32ToUInt32]
                          rw [hRhs] at h; exact h
                        rw [hLowEq]; dsimp only; rw [← hMbEq]; dsimp only; rw [hInitEq]; dsimp only
                        simp only [liftBlockV2, htm, liftTermV2, liftRv32iBlockPlan, hEndGtN, ↓reduceIte]
                        have hSeEq' : symExecRange (liftSym32Arena arena2) (liftModuleV2 m) (liftRv32iPlan plan)
                            (liftRv32iFuncPlan fp) (prog.val.map liftRv32iInstr) bplan.start_idx.val (bplan.end_idx.val - 1)
                            true false (liftSymMachState st) = some (liftSym32Arena arena3, liftSymMachState st1) := by
                          unfold symExecRange; simpa [hStartV, hTrapIdxV] using hSeEq
                        rw [hSeEq']; dsimp only
                        have hEffBne : ((liftSymMachState st1).effects != (liftIrBlockSym s).effects) = false := by
                          simp [liftSymMachState, liftIrBlockSym, hEffEqL]
                        rw [hEffBne]; simp only [Bool.false_eq_true, ↓reduceIte]
                        simp [List.getElem?_map, hgr, hEncEq]
                      · simp only [ok.injEq, Bool.false_eq_true] at h

private theorem validate_func_blocks_at_spec (m : magnetite_ir_v2.ModuleV2) (plan : RPlan)
    (f : magnetite_ir_v2.FunctionV2) (fp : RFuncPlan) (prog : Slice RInstr)
    (hFuncsB : plan.funcs.val.length < 4294967295)
    (hProgB : prog.val.length < 2 ^ 32) :
    ∀ (rem : Nat) (bi : Std.Usize),
      f.blocks.val.length - bi.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_func_blocks_at m plan f fp prog bi = ok true →
      ∀ j, bi.val ≤ j → j < f.blocks.val.length →
        validateSingleRv32iBlock (liftModuleV2 m) (liftRv32iPlan plan) (liftFunctionV2 f) (liftRv32iFuncPlan fp)
          (prog.val.map liftRv32iInstr) j = true
  | 0, bi, hrem, _, j, hge, hlt => by omega
  | rem + 1, bi, hrem, h, j, hge, hlt => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_func_blocks_at] at h
      have hltBi : ¬(bi ≥ alloc.vec.Vec.len f.blocks) := by
        show ¬((alloc.vec.Vec.len f.blocks).val ≤ bi.val); rw [vec_len_val]; omega
      simp only [hltBi, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨b, hb, h⟩
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨i1, hi1, hrec⟩
          have hi1v : i1.val = bi.val + 1 := uscalar_add_ok hi1
          by_cases heq : j = bi.val
          · subst heq; exact validate_single_rv32i_block_spec hFuncsB hProgB hb
          · exact validate_func_blocks_at_spec m plan f fp prog hFuncsB hProgB rem i1 (by omega) hrec j (by omega) hlt

private theorem validate_plan_funcs_at_spec (m : magnetite_ir_v2.ModuleV2) (plan : RPlan)
    (prog : Slice RInstr)
    (hFuncsB : plan.funcs.val.length < 4294967295)
    (hProgB : prog.val.length < 2 ^ 32) :
    ∀ (rem : Nat) (fi : Std.Usize),
      m.functions.val.length - fi.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_plan_funcs_at m plan prog fi = ok true →
      ∀ j, fi.val ≤ j → j < m.functions.val.length →
        (match (liftModuleV2 m).functions[j]?, (liftRv32iPlan plan).funcs[j]? with
         | some f, some fp =>
             validateFuncPrologue (liftModuleV2 m) (liftRv32iPlan plan) f fp (prog.val.map liftRv32iInstr) &&
             validateFuncBlocks (liftModuleV2 m) (liftRv32iPlan plan) f fp (prog.val.map liftRv32iInstr)
         | _, _ => false) = true
  | 0, fi, hrem, _, j, hge, hlt => by omega
  | rem + 1, fi, hrem, h, j, hge, hlt => by
      rw [magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_plan_funcs_at] at h
      have hltFi : ¬(fi ≥ alloc.vec.Vec.len m.functions) := by
        show ¬((alloc.vec.Vec.len m.functions).val ≤ fi.val); rw [vec_len_val]; omega
      simp only [hltFi, ↓reduceIte] at h
      split at h; · simp only [ok.injEq] at h; cases h
      rcases ok_bind_elim h with ⟨f, hf, h⟩
      rcases ok_bind_elim h with ⟨fp, hfp, h⟩
      rcases ok_bind_elim h with ⟨bPro, hbPro, h⟩
      cases bPro with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      | true =>
          simp only [↓reduceIte] at h
          rcases ok_bind_elim h with ⟨bBlk, hbBlk, h⟩
          cases bBlk with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
          | true =>
              simp only [↓reduceIte] at h
              rcases ok_bind_elim h with ⟨i2, hi2, hrec⟩
              have hi2v : i2.val = fi.val + 1 := uscalar_add_ok hi2
              by_cases heq : j = fi.val
              · subst heq
                have ⟨_, hgf⟩ := vec_index_ok hf
                have ⟨_, hgfp⟩ := vec_index_ok hfp
                have hGetF : (liftModuleV2 m).functions[fi.val]? = some (liftFunctionV2 f) := by
                  simp [liftModuleV2, List.getElem?_map, hgf]
                have hGetFp : (liftRv32iPlan plan).funcs[fi.val]? = some (liftRv32iFuncPlan fp) := by
                  simp [liftRv32iPlan, List.getElem?_map, hgfp]
                rw [hGetF, hGetFp]; dsimp only
                have hPro := validate_func_prologue_spec hFuncsB hProgB hbPro
                have hBlksAll := validate_func_blocks_at_spec m plan f fp prog hFuncsB hProgB
                  f.blocks.val.length 0#usize (by simp) hbBlk
                have hBlks : validateFuncBlocks (liftModuleV2 m) (liftRv32iPlan plan) (liftFunctionV2 f)
                    (liftRv32iFuncPlan fp) (prog.val.map liftRv32iInstr) = true := by
                  unfold validateFuncBlocks
                  rw [List.all_eq_true]
                  intro bi hmem
                  rw [List.mem_range] at hmem
                  have hltB : bi < f.blocks.val.length := by simpa [liftFunctionV2] using hmem
                  exact hBlksAll bi (Nat.zero_le _) hltB
                rw [hPro, hBlks]; rfl
              · exact validate_plan_funcs_at_spec m plan prog hFuncsB hProgB rem i2 (by omega) hrec j (by omega) hlt

/-! ## 6. Top-Level Unconditional Refinement Theorems -/

/-- Unconditional Aeneas refinement of Gate 2 (`magnetite_v2_validator::rv32i_val::validate_rv32i_v2`).
    Whenever the extracted Rust RV32I direct-binary validator accepts `(m, plan, codeBytes)`,
    the Lean 4 specification `validateRv32iV2` accepts the lifted module, plan, and raw bytes. -/
theorem validate_rv32i_v2_refines
    (m : magnetite_ir_v2.ModuleV2) (plan : RPlan) (codeBytes : Slice Std.U8)
    (h : magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_rv32i_v2 m plan codeBytes = ok true) :
    validateRv32iV2 (liftModuleV2 m) (liftRv32iPlan plan) (bytesToList codeBytes.val) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.rv32i_val.validate_rv32i_v2 at h
  rcases ok_bind_elim h with ⟨bMod, hbMod, h⟩
  cases bMod with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
  | true =>
      simp only [↓reduceIte] at h
      have hModOk : validateModuleV2 (liftModuleV2 m) = true :=
        (validate_v2_module_spec m true hbMod).symm
      split at h; · simp only [ok.injEq, Bool.false_eq_true] at h
      rename_i hLenEq'
      simp only [lift, bind_ok] at h
      split at h; · simp only [ok.injEq, Bool.false_eq_true] at h
      rename_i hFuncsB'
      split at h; · simp only [ok.injEq, Bool.false_eq_true] at h
      rename_i hBytesB'
      have hLenEq : plan.funcs.val.length = m.functions.val.length := by
        cases hc : (alloc.vec.Vec.len plan.funcs == alloc.vec.Vec.len m.functions)
        · exfalso; apply hLenEq'; simp [bne, hc]
        · have := congrArg UScalar.val (beq_iff_eq.mp hc); simpa [vec_len_val] using this
      have hFuncsB : plan.funcs.val.length < 4294967295 := by
        have : ¬((UScalar.cast .Usize magnetite_ir_v2.magnetite_v2_validator.rv32i_val.NO_SYM).val ≤
          (alloc.vec.Vec.len m.functions).val) := hFuncsB'
        rw [vec_len_val, u32_cast_usize_val, no_sym_val] at this; omega
      have hBytesB : codeBytes.val.length ≤ 65536 := by
        have : ¬(65536 < (Slice.len codeBytes).val) := hBytesB'
        rw [slice_len_val] at this; omega
      rcases ok_bind_elim h with ⟨o, ho, h⟩
      cases o with
      | none => simp only [ok.injEq, Bool.false_eq_true] at h
      | some prog =>
          simp only [vec_deref_eq] at h
          have hDec := decode_code_bytes_spec codeBytes ho
          have hDecProg : decodeProgram (bytesToList codeBytes.val) = some (prog.val.map liftRv32iInstr) := by
            unfold decodeCodeBytes at hDec
            split at hDec
            · cases hDec
            · exact hDec
          have hProgLen : prog.val.length * 4 = codeBytes.val.length := by
            have := decodeProgram_len (bytesToList codeBytes.val) (prog.val.map liftRv32iInstr) hDecProg
            simpa [bytesToList] using this
          have hProgB : prog.val.length < 2 ^ 32 := by omega
          have hAll := validate_plan_funcs_at_spec m plan prog.slice hFuncsB (by simpa using hProgB)
            m.functions.val.length 0#usize (by simp) h
          unfold validateRv32iV2
          have hLenCond : ((liftRv32iPlan plan).funcs.length != (liftModuleV2 m).functions.length) = false := by
            simp [liftRv32iPlan, liftModuleV2, hLenEq]
          have hBytesCond : ¬((bytesToList codeBytes.val).length > 65536) := by
            simp [bytesToList]; omega
          rw [hModOk]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hLenCond]; simp only [hBytesCond, Bool.false_eq_true, ↓reduceIte]
          rw [hDec]; dsimp only
          unfold validatePlanFuncs
          rw [List.all_eq_true]
          intro fi hmem
          rw [List.mem_range] at hmem
          have hltF : fi < m.functions.val.length := by simpa [liftModuleV2] using hmem
          have hfi := hAll fi (by change 0 ≤ fi; omega) hltF
          simp only [vec_slice_val] at hfi
          cases hmF : (liftModuleV2 m).functions[fi]? <;>
            cases hpF : (liftRv32iPlan plan).funcs[fi]? <;>
            simp [hmF, hpF] at hfi ⊢
          exact hfi

/-- Unconditional Aeneas refinement of the full two-gate Rust validator pipeline
    (`magnetite_v2_validator::validate_v2_pipeline`).
    If the extracted Rust pipeline accepts `(orig, opt, cert, plan, codeBytes)`, then BOTH
    the Lean 4 IR-optimizer validator (`validateIrOpt`) AND the Lean 4 RV32I direct-binary
    validator (`validateRv32iV2`) accept the lifted inputs. -/
theorem validate_v2_pipeline_refines
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RPlan) (codeBytes : Slice Std.U8)
    (h : magnetite_ir_v2.magnetite_v2_validator.validate_v2_pipeline orig opt cert plan codeBytes = ok true) :
    validateIrOpt (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert) = true ∧
    validateRv32iV2 (liftModuleV2 opt) (liftRv32iPlan plan) (bytesToList codeBytes.val) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.validate_v2_pipeline at h
  rcases ok_bind_elim h with ⟨b1, hb1, h⟩
  cases b1 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
  | true =>
      simp only [↓reduceIte] at h
      exact ⟨validate_ir_opt_refines orig opt cert hb1, validate_rv32i_v2_refines opt plan codeBytes h⟩

end Magnetite.Proofs.Rv32iV2ValRefinement
