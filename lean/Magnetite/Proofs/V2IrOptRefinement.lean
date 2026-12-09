import Aeneas
import Magnetite.Extracted.MagnetiteV2Core
import Magnetite.MiniIRv2.Spec
import Magnetite.MiniIRv2.OptValidatorSpec
import Magnetite.Proofs.V2EvalRefinement

/-!
# Gate 1 Aeneas Refinement (`magnetite_v2_validator::ir_opt::validate_ir_opt`)

Connects the Charon+Aeneas-extracted Rust IR optimizer validator
`magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_ir_opt` in `Magnetite.Extracted.MagnetiteV2Core`
directly to the pure Lean 4 specification `Magnetite.MiniIRv2.OptValidator.validateIrOpt`.

Proves unconditionally (zero extra bounds hypotheses — monotonicity of the symbolic arena
and effect log propagates the Rust `< 0xFFFF_FFFF` guards backward to every `as u32` cast):
`magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_ir_opt orig opt = ok true →`
`  validateIrOpt (liftModuleV2 orig) (liftModuleV2 opt) = true`.
-/

namespace Magnetite.Proofs.V2IrOptRefinement

open Aeneas Aeneas.Std Result
open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.Proofs.V2EvalRefinement

/-! ## 1. AST Bridges for Gate 1 Symbolic Types -/

def liftSymNode : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode → SymNode
  | .Const ty val => .const (liftIntTy ty) (u64ToUInt64 val)
  | .Param idx ty => .param idx.val (liftIntTy ty)
  | .EffectVal eidx ty => .effectVal eidx.val (liftIntTy ty)
  | .Binary op ty l r => .binary (liftBinOpV2 op) (liftIntTy ty) l.val r.val
  | .Cast op sty dty s => .cast (liftCastOp op) (liftIntTy sty) (liftIntTy dty) s.val

def liftSymEffect : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymEffect → SymEffect
  | .Load w s ty a => .load (liftMemWidth w) s (liftIntTy ty) a.val
  | .Store w a v => .store (liftMemWidth w) a.val v.val
  | .Call c args => .call c.val (u32sToNatList args.val)

def liftCanonTerm : magnetite_ir_v2.magnetite_v2_validator.ir_opt.CanonTerm → CanonTerm
  | .Jump t args => .jump t.val (u32sToNatList args.val)
  | .BrIf c tt ta et ea => .brIf c.val tt.val (u32sToNatList ta.val) et.val (u32sToNatList ea.val)
  | .Return v => .ret v.val

def liftSymBinPlan : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan → SymBinPlan
  | .Existing id => .existing id.val
  | .Const ty val => .const (liftIntTy ty) (u64ToUInt64 val)
  | .Node op ty l r => .node (liftBinOpV2 op) (liftIntTy ty) l.val r.val

def liftArena (a : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena) : List SymNode :=
  a.nodes.val.map liftSymNode

def liftOptConst : Option (magnetite_ir_v2.IntTy × Std.U64) → Option (IntTy × UInt64)
  | none => none
  | some (ty, v) => some (liftIntTy ty, u64ToUInt64 v)

/-! ## 2. Equality & Lookup Helpers -/

private theorem bool_eq_spec (a b : Bool) :
    magnetite_ir_v2.magnetite_v2_validator.ir_opt.bool_eq a b = ok (a == b) := by
  cases a <;> cases b <;> rfl

private theorem vec_u32_eq_at_spec (a b : Slice Std.U32) :
    ∀ (n : Nat) (i : Std.Usize) (res : Bool),
      a.val.length - i.val = n →
      a.val.length = b.val.length →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.vec_u32_eq_at a b i = ok res →
      res = (u32sToNatList (a.val.drop i.val) == u32sToNatList (b.val.drop i.val))
  | 0, i, res, hn, hlen, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.vec_u32_eq_at] at h
      have hge : i ≥ Slice.len a := by show (Slice.len a).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, res, hn, hlen, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.vec_u32_eq_at] at h
      have hlt : ¬(i ≥ Slice.len a) := by show ¬((Slice.len a).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨x, hx, h1⟩
      rcases ok_bind_elim h1 with ⟨y, hy, h2⟩
      have ⟨_, hgx⟩ := slice_index_ok hx
      have ⟨_, hgy⟩ := slice_index_ok hy
      rw [list_drop_cons hgx, list_drop_cons hgy]
      simp only [u32sToNatList, List.map_cons]
      split at h2
      · rename_i hne
        simp only [ok.injEq] at h2; subst h2
        have hne' : x.val ≠ y.val := uscalar_bne_true hne
        have hF : (x.val == y.val) = false := beq_false_of_ne hne'
        simp [hF]
      · rename_i heq
        have heq' : x.val = y.val := uscalar_bne_false heq
        rcases ok_bind_elim h2 with ⟨i4, hi4, hrec⟩
        have hi4v : i4.val = i.val + 1 := uscalar_add_ok hi4
        have hih := vec_u32_eq_at_spec a b n i4 res (by omega) hlen hrec
        rw [hi4v] at hih
        simp only [u32sToNatList] at hih ⊢
        have hcons : ((x.val :: List.map (fun x : Std.U32 => x.val) (a.val.drop (i.val + 1))) ==
            (y.val :: List.map (fun x : Std.U32 => x.val) (b.val.drop (i.val + 1)))) =
            ((x.val == y.val) && (List.map (fun x : Std.U32 => x.val) (a.val.drop (i.val + 1)) ==
              List.map (fun x : Std.U32 => x.val) (b.val.drop (i.val + 1)))) := rfl
        rw [hcons, heq', beq_self_eq_true, Bool.true_and]; exact hih

private theorem vec_u32_eq_spec (a b : Slice Std.U32) (res : Bool)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.vec_u32_eq a b = ok res) :
    res = (u32sToNatList a.val == u32sToNatList b.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.vec_u32_eq at h
  have hla := slice_len_val a
  have hlb := slice_len_val b
  simp +zetaHave only [] at h
  split at h
  · rename_i heq
    have hlen : a.val.length = b.val.length := by
      have := congrArg UScalar.val heq; omega
    simpa using vec_u32_eq_at_spec a b a.val.length 0#usize res (by simp) hlen h
  · rename_i hne
    simp only [ok.injEq] at h; subst h
    have hne' : a.val.length ≠ b.val.length := fun heq =>
      hne (UScalar.eq_of_val_eq (by omega))
    have hneL : u32sToNatList a.val ≠ u32sToNatList b.val := fun heq =>
      hne' (by have := congrArg List.length heq; simpa [u32sToNatList] using this)
    exact (beq_false_of_ne hneL).symm

private theorem isize_val_eq_iff (a b : Std.Isize) : (a = b) ↔ (a.val = b.val) :=
  ⟨fun h => by rw [h], fun h => IScalar.eq_of_val_eq h⟩

private def symNodeTag : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode → Int
  | .Const _ _ => 0 | .Param _ _ => 1 | .EffectVal _ _ => 2
  | .Binary _ _ _ _ => 3 | .Cast _ _ _ _ => 4

private theorem symNode_read_discriminant_val (x : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode) :
    (x.read_discriminant).val = symNodeTag x := by
  cases x <;> simp [magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode.read_discriminant, symNodeTag]

private theorem sym_node_eq_spec (a b : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode) :
    magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode.Insts.CoreCmpPartialEqSymNode.eq a b =
      ok (liftSymNode a == liftSymNode b) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode.Insts.CoreCmpPartialEqSymNode.eq
  have hdisc : (a.read_discriminant = b.read_discriminant) ↔ (symNodeTag a = symNodeTag b) := by
    rw [isize_val_eq_iff, symNode_read_discriminant_val, symNode_read_discriminant_val]
  cases a <;> cases b <;>
    simp only [hdisc, symNodeTag, liftSymNode, ↓reduceIte,
      show ¬((0 : Int) = 1) by omega, show ¬((0 : Int) = 2) by omega,
      show ¬((0 : Int) = 3) by omega, show ¬((0 : Int) = 4) by omega,
      show ¬((1 : Int) = 0) by omega, show ¬((1 : Int) = 2) by omega,
      show ¬((1 : Int) = 3) by omega, show ¬((1 : Int) = 4) by omega,
      show ¬((2 : Int) = 0) by omega, show ¬((2 : Int) = 1) by omega,
      show ¬((2 : Int) = 3) by omega, show ¬((2 : Int) = 4) by omega,
      show ¬((3 : Int) = 0) by omega, show ¬((3 : Int) = 1) by omega,
      show ¬((3 : Int) = 2) by omega, show ¬((3 : Int) = 4) by omega,
      show ¬((4 : Int) = 0) by omega, show ¬((4 : Int) = 1) by omega,
      show ¬((4 : Int) = 2) by omega, show ¬((4 : Int) = 3) by omega,
      core.cmp.impls.PartialEqU64.eq, core.cmp.impls.PartialEqU32.eq,
      intTy_eq_spec, binOpV2_eq_spec, castOp_eq_spec, lift, bind_ok]
  all_goals try rfl
  all_goals
    repeat (first | split | (congr 1; apply Bool.eq_iff_iff.mpr; simp_all [beq_iff_eq, u64ToUInt64_inj, uscalar_eq_iff]))

private theorem sym_effect_eq_spec (a b : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymEffect) (res : Bool)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_effect_eq a b = ok res) :
    res = (liftSymEffect a == liftSymEffect b) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_effect_eq at h
  cases a <;> cases b <;>
    simp only [liftSymEffect, memWidth_eq_spec, bool_eq_spec, intTy_eq_spec, bind_ok, vec_deref_eq] at h ⊢
  all_goals try (simp only [ok.injEq] at h; subst h; rfl)
  · -- Load/Load
    split at h
    · split at h
      · split at h
        · simp only [ok.injEq] at h; subst h
          apply Bool.eq_iff_iff.mpr; simp_all [beq_iff_eq, uscalar_eq_iff]
        · simp only [ok.injEq] at h; subst h; simp_all [beq_iff_eq]
      · simp only [ok.injEq] at h; subst h; simp_all [beq_iff_eq]
    · simp only [ok.injEq] at h; subst h; simp_all [beq_iff_eq]
  · -- Store/Store
    split at h
    · split at h
      · simp only [ok.injEq] at h; subst h
        apply Bool.eq_iff_iff.mpr; simp_all [beq_iff_eq, uscalar_eq_iff]
      · rename_i hneAddr
        simp only [ok.injEq] at h; subst h
        have hne : _ ≠ _ := fun he => hneAddr (UScalar.eq_of_val_eq he)
        simp_all [beq_iff_eq]
    · simp only [ok.injEq] at h; subst h; simp_all [beq_iff_eq]
  · -- Call/Call
    split at h
    · rename_i hc
      have hv := vec_u32_eq_spec _ _ res h
      rw [hv, hc]; simp
    · rename_i hnc
      simp only [ok.injEq] at h; subst h
      have hne : _ ≠ _ := fun he => hnc (UScalar.eq_of_val_eq he)
      simp [hne]

private theorem sym_effects_eq_at_spec (a b : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymEffect) :
    ∀ (n : Nat) (i : Std.Usize) (res : Bool),
      a.val.length - i.val = n →
      a.val.length = b.val.length →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_effects_eq_at a b i = ok res →
      res = ((a.val.drop i.val).map liftSymEffect == (b.val.drop i.val).map liftSymEffect)
  | 0, i, res, hn, hlen, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_effects_eq_at] at h
      have hge : i ≥ Slice.len a := by show (Slice.len a).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, res, hn, hlen, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_effects_eq_at] at h
      have hlt : ¬(i ≥ Slice.len a) := by show ¬((Slice.len a).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨se, hse, h1⟩
      rcases ok_bind_elim h1 with ⟨se1, hse1, h2⟩
      rcases ok_bind_elim h2 with ⟨b1, hb1, h3⟩
      have ⟨_, hgx⟩ := slice_index_ok hse
      have ⟨_, hgy⟩ := slice_index_ok hse1
      have hb1Eq := sym_effect_eq_spec se se1 b1 hb1
      rw [list_drop_cons hgx, list_drop_cons hgy]
      simp only [List.map_cons]
      cases b1 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h3; subst h3
          simp [← hb1Eq]
      | true =>
          simp only [↓reduceIte] at h3
          rcases ok_bind_elim h3 with ⟨i2, hi2, hrec⟩
          have hi2v : i2.val = i.val + 1 := uscalar_add_ok hi2
          have hih := sym_effects_eq_at_spec a b n i2 res (by omega) hlen hrec
          rw [hi2v] at hih
          have hEq : liftSymEffect se = liftSymEffect se1 := beq_iff_eq.mp hb1Eq.symm
          simpa [hEq] using hih

private theorem sym_effects_eq_spec (a b : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymEffect) (res : Bool)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_effects_eq a b = ok res) :
    res = (a.val.map liftSymEffect == b.val.map liftSymEffect) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_effects_eq at h
  have hla := slice_len_val a
  have hlb := slice_len_val b
  simp +zetaHave only [] at h
  split at h
  · rename_i heq
    have hlen : a.val.length = b.val.length := by have := congrArg UScalar.val heq; omega
    simpa using sym_effects_eq_at_spec a b a.val.length 0#usize res (by simp) hlen h
  · rename_i hne
    simp only [ok.injEq] at h; subst h
    have hne' : a.val.length ≠ b.val.length := fun heq => hne (UScalar.eq_of_val_eq (by omega))
    have hneL : a.val.map liftSymEffect ≠ b.val.map liftSymEffect := fun heq =>
      hne' (by have := congrArg List.length heq; simpa using this)
    exact (beq_false_of_ne hneL).symm

private theorem canon_term_eq_spec (a b : magnetite_ir_v2.magnetite_v2_validator.ir_opt.CanonTerm) (res : Bool)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.canon_term_eq a b = ok res) :
    res = (liftCanonTerm a == liftCanonTerm b) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.canon_term_eq at h
  cases a <;> cases b <;> simp only [liftCanonTerm, vec_deref_eq] at h ⊢
  all_goals try (simp only [ok.injEq] at h; subst h; rfl)
  · -- Jump/Jump
    split at h
    · rename_i ht; rw [vec_u32_eq_spec _ _ res h, ht]; simp
    · rename_i hnt; simp only [ok.injEq] at h; subst h
      have : _ ≠ _ := fun he => hnt (UScalar.eq_of_val_eq he); simp [this]
  · -- BrIf/BrIf
    split at h
    · rename_i hc
      split at h
      · rename_i htt
        split at h
        · rename_i het
          rcases ok_bind_elim h with ⟨b1, hb1, h1⟩
          have hb1Eq := vec_u32_eq_spec _ _ b1 hb1
          simp only [vec_slice_val] at hb1Eq
          cases b1 with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1; subst h1
              have hne : u32sToNatList _ ≠ u32sToNatList _ := fun he => by
                rw [he, beq_self_eq_true] at hb1Eq; cases hb1Eq
              exact (beq_false_of_ne (fun hEq => by injection hEq with _ _ h1 _ _; exact hne h1)).symm
          | true =>
              simp only [↓reduceIte] at h1
              have hb2Eq := vec_u32_eq_spec _ _ res h1
              simp only [vec_slice_val] at hb2Eq
              have hta : u32sToNatList _ = u32sToNatList _ := beq_iff_eq.mp hb1Eq.symm
              rw [hb2Eq, hc, htt, het, hta]; simp
        · rename_i hnet; simp only [ok.injEq] at h; subst h
          have : _ ≠ _ := fun he => hnet (UScalar.eq_of_val_eq he); simp [this]
      · rename_i hntt; simp only [ok.injEq] at h; subst h
        have : _ ≠ _ := fun he => hntt (UScalar.eq_of_val_eq he); simp [this]
    · rename_i hnc; simp only [ok.injEq] at h; subst h
      have : _ ≠ _ := fun he => hnc (UScalar.eq_of_val_eq he); simp [this]
  · -- Return/Return
    simp only [ok.injEq] at h; subst h
    apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, uscalar_eq_iff]

/-! ## 3. Arena Monotonicity & Interning Refinement -/

private theorem find_sym_node_at_spec (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (target : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode) (hBound : nodes.val.length < 2 ^ 32) :
    ∀ (n : Nat) (i : Std.Usize) (res : Option Std.U32),
      nodes.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.find_sym_node_at nodes target i = ok res →
      res.map (fun x => x.val) = findSymNodeAt (nodes.val.map liftSymNode) (liftSymNode target) i.val
  | 0, i, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.find_sym_node_at] at h
      have hge : i ≥ Slice.len nodes := by show (Slice.len nodes).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      rw [findSymNodeAt_eq]
      have hnot : ¬(i.val < (nodes.val.map liftSymNode).length) := by simp; omega
      simp only [hnot, ↓reduceDIte]; rfl
  | n + 1, i, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.find_sym_node_at] at h
      have hlt : ¬(i ≥ Slice.len nodes) := by show ¬((Slice.len nodes).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨sn, hsn, h1⟩
      have ⟨hlti, hgsn⟩ := slice_index_ok hsn
      rw [sym_node_eq_spec] at h1; simp only [bind_ok] at h1
      rw [findSymNodeAt_eq]
      have hltM : i.val < (nodes.val.map liftSymNode).length := by simpa using hlti
      simp only [hltM, ↓reduceDIte]
      have hGet : (nodes.val.map liftSymNode)[i.val] = liftSymNode sn := by
        rw [List.getElem_map]
        have : nodes.val[i.val] = sn := by
          rw [List.getElem?_eq_getElem hlti] at hgsn; exact Option.some.inj hgsn
        rw [this]
      rw [hGet]
      cases heq : (liftSymNode sn == liftSymNode target) with
      | true =>
          simp only [heq, ↓reduceIte, lift, bind_ok, ok.injEq] at h1; subst h1
          simp only [↓reduceIte, Option.map_some, Option.some.injEq]
          exact usize_cast_u32_val (x := i) (by omega)
      | false =>
          simp only [heq, Bool.false_eq_true, ↓reduceIte] at h1
          rcases ok_bind_elim h1 with ⟨i2, hi2, hrec⟩
          have hi2v : i2.val = i.val + 1 := uscalar_add_ok hi2
          have hih := find_sym_node_at_spec nodes target hBound n i2 res (by omega) hrec
          rwa [hi2v] at hih

private theorem arena_intern_mono {a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena}
    {nd : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode} {idx : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_intern a nd = ok (idx, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_intern at h
  rcases ok_bind_elim h with ⟨o, _, h1⟩
  cases o with
  | some _ => simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact Nat.le_refl _
  | none =>
      simp only [lift, bind_ok] at h1
      rcases ok_bind_elim h1 with ⟨v, hv, h2⟩
      simp only [ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨_, rfl⟩
      rw [vec_push_ok hv]; simp

private theorem arena_intern_spec {a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena}
    {nd : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode} {idx : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_intern a nd = ok (idx, a'))
    (hBound : a'.nodes.val.length < 2 ^ 32) :
    (liftArena a', idx.val) = arenaIntern (liftArena a) (liftSymNode nd) := by
  have hMono := arena_intern_mono h
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_intern at h
  simp only [vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨o, ho, h1⟩
  have hFind := find_sym_node_at_spec a.nodes.slice nd (by simp; omega) a.nodes.val.length 0#usize o (by simp) ho
  have h0u : (0#usize).val = 0 := rfl
  simp only [vec_slice_val, h0u] at hFind
  unfold arenaIntern liftArena
  cases o with
  | some id =>
      simp only [Option.map_some] at hFind
      simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
      rw [← hFind]
  | none =>
      simp only [Option.map_none] at hFind
      rw [← hFind]
      simp only [lift, bind_ok] at h1
      rcases ok_bind_elim h1 with ⟨v, hv, h2⟩
      simp only [ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
      have hvv := vec_push_ok hv
      have hlen : (alloc.vec.Vec.len a.nodes).val = a.nodes.val.length := vec_len_val a.nodes
      have hCast : (UScalar.cast .U32 (alloc.vec.Vec.len a.nodes)).val = a.nodes.val.length := by
        rw [usize_cast_u32_val (by omega), hlen]
      simp [hvv, hCast]

private theorem arena_get_const_spec (a : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena) (id : Std.U32)
    (res : Option (magnetite_ir_v2.IntTy × Std.U64))
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_get_const a id = ok res) :
    liftOptConst res = arenaGetConst (liftArena a) id.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_get_const at h
  simp only [lift, bind_ok] at h
  have hidv : (UScalar.cast .Usize id).val = id.val := u32_cast_usize_val id
  unfold arenaGetConst liftArena
  split at h
  · rename_i hge
    simp only [ok.injEq] at h; subst h
    have hge' : a.nodes.val.length ≤ id.val := by
      have : (alloc.vec.Vec.len a.nodes).val ≤ (UScalar.cast .Usize id).val := hge; simp at this; omega
    rw [List.getElem?_eq_none (by simpa using hge')]; rfl
  · rcases ok_bind_elim h with ⟨sn, hsn, h1⟩
    have ⟨_, hgsn⟩ := vec_index_ok hsn; rw [hidv] at hgsn
    have hGet : (a.nodes.val.map liftSymNode)[id.val]? = some (liftSymNode sn) := by
      simp [List.getElem?_map, hgsn]
    rw [hGet]
    cases sn <;> (simp only [ok.injEq] at h1; subst h1; rfl)

private theorem is_comm_binop_spec (op : magnetite_ir_v2.BinOpV2) :
    magnetite_ir_v2.magnetite_v2_validator.ir_opt.is_comm_binop op = ok (isCommBinOp (liftBinOpV2 op)) := by
  cases op <;> rfl

/-! ## 4. `plan_sym_binary`, `mk_sym_binary`, and `mk_sym_cast` Refinement -/

private theorem plan_sym_binary_lookup (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (id : Std.U32) (res : Option (magnetite_ir_v2.IntTy × Std.U64))
    (h : (if UScalar.cast .Usize id < Slice.len nodes then do
            let sn ← Slice.index_usize nodes (UScalar.cast .Usize id)
            match sn with
            | .Const ty val => ok (some (ty, val))
            | .Param _ _ => ok none
            | .EffectVal _ _ => ok none
            | .Binary _ _ _ _ => ok none
            | .Cast _ _ _ _ => ok none
          else ok none) = ok res) :
    liftOptConst res = arenaGetConst (nodes.val.map liftSymNode) id.val := by
  have hidv : (UScalar.cast .Usize id).val = id.val := u32_cast_usize_val id
  have hln := slice_len_val nodes
  unfold arenaGetConst
  split at h
  · rcases ok_bind_elim h with ⟨sn, hsn, h1⟩
    have ⟨_, hgsn⟩ := slice_index_ok hsn; rw [hidv] at hgsn
    have hGet : (nodes.val.map liftSymNode)[id.val]? = some (liftSymNode sn) := by
      simp [List.getElem?_map, hgsn]
    rw [hGet]
    cases sn <;> (simp only [ok.injEq] at h1; subst h1; rfl)
  · rename_i hge
    simp only [ok.injEq] at h; subst h
    have hge' : nodes.val.length ≤ id.val := by
      have : ¬((UScalar.cast .Usize id).val < (Slice.len nodes).val) := hge; omega
    rw [List.getElem?_eq_none (by simpa using hge')]; rfl

private theorem u64_eq_zero_iff (x : Std.U64) : (x = 0#u64) ↔ (u64ToUInt64 x = 0) :=
  ⟨fun h => by rw [h]; rfl, fun h => u64ToUInt64_inj.mp (h.trans (u64ToUInt64_of_bv 0#u64 0 rfl).symm)⟩

private theorem u32_eq_zero_iff (x : Std.U32) : (x = 0#u32) ↔ (u32ToUInt32 x = 0) :=
  ⟨fun h => by rw [h]; rfl, fun h => u32ToUInt32_inj.mp (h.trans (u32ToUInt32_of_bv 0#u32 0 rfl).symm)⟩

private theorem plan_sym_binary_spec (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (op : magnetite_ir_v2.BinOpV2) (op_ty : magnetite_ir_v2.IntTy)
    (lhs rhs : Std.U32) (res : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.plan_sym_binary nodes op op_ty lhs rhs = ok res) :
    liftSymBinPlan res = planSymBinary (nodes.val.map liftSymNode) (liftBinOpV2 op) (liftIntTy op_ty) lhs.val rhs.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.plan_sym_binary at h
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨lc, hlc, h1⟩
  rcases ok_bind_elim h1 with ⟨rc, hrc, h2⟩
  rcases binOpV2_result_ty_spec op op_ty with ⟨resTy, hResTy, hResEq⟩
  rw [hResTy] at h2; simp only [bind_ok] at h2
  have hlcEq := plan_sym_binary_lookup nodes lhs lc hlc
  have hrcEq := plan_sym_binary_lookup nodes rhs rc hrc
  unfold planSymBinary; dsimp only
  rw [← hlcEq, ← hrcEq]
  have hSameConst : lhs = rhs → lc = rc := by
    intro heq; subst heq; rw [hlc] at hrc; exact Result.ok_injective hrc
  -- Helper lemmas for mask/shift facts used across op cases
  rcases intTy_mask_spec op_ty with ⟨allOnes, hAllOnes, hAllOnesEq⟩
  rcases intTy_shift_mask_spec op_ty with ⟨sm, hSm, hSmEq⟩
  have h0u64 : u64ToUInt64 0#u64 = 0 := u64ToUInt64_of_bv _ _ rfl
  have h1u64 : u64ToUInt64 1#u64 = 1 := u64ToUInt64_of_bv _ _ rfl
  cases lc with
  | some pL =>
      rcases pL with ⟨lt, lv⟩
      cases rc with
      | some pR =>
          rcases pR with ⟨rt, rv⟩
          dsimp only [liftOptConst] at h2 ⊢
          rcases ok_bind_elim h2 with ⟨ev, hev, h3⟩
          rcases mask_val_spec resTy ev with ⟨mv, hmv, hmveq⟩
          rw [hmv] at h3; simp only [bind_ok, ok.injEq] at h3; subst h3
          have hevEq := eval_binop_v2_spec op op_ty lv rv ev hev
          simp only [liftSymBinPlan, hResEq, hmveq, hevEq]
      | none =>
          dsimp only [liftOptConst] at h2 ⊢
          have hne : lhs ≠ rhs := fun heq => by have := hSameConst heq; cases this
          have hneNat : (lhs.val == rhs.val) = false := beq_false_of_ne (fun he => hne (UScalar.eq_of_val_eq he))
          simp only [hne, ↓reduceIte, hneNat, Bool.false_eq_true] at h2 ⊢
          rcases mask_val_spec op_ty lv with ⟨c, hc, hceq⟩
          have hc0 : (c = 0#u64) ↔ (maskVal (liftIntTy op_ty) (u64ToUInt64 lv) = 0) := by
            rw [u64_eq_zero_iff, hceq]
          have hcMask : (c = allOnes) ↔ (maskVal (liftIntTy op_ty) (u64ToUInt64 lv) = (liftIntTy op_ty).mask) := by
            rw [← u64ToUInt64_inj, hceq, hAllOnesEq]
          have hcShift : ((UScalar.cast .U32 c &&& sm) = 0#u32) ↔
              ((maskVal (liftIntTy op_ty) (u64ToUInt64 lv)).toUInt32 &&& (liftIntTy op_ty).shiftMask = 0) := by
            rw [u32_eq_zero_iff, u32ToUInt32_and, u64_cast_u32_eq, hceq, hSmEq]
          cases op <;>
            simp only [is_comm_binop_spec, binOpV2_eq_spec, liftBinOpV2, isCommBinOp,
              core.option.Option.is_some, core.option.Option.is_none,
              Option.isSome_some, Option.isNone_none,
              uncurry_apply_pair, bind_ok, ite_self,
              hc, hAllOnes, hSm, hc0, hcMask, beq_iff_eq, reduceCtorEq, ↓reduceIte,
              Bool.false_eq_true, Bool.and_true] at h2 ⊢
          all_goals
            (try split_ifs at h2 ⊢) <;>
              (simp only [ok.injEq] at h2; subst h2; simp [liftSymBinPlan, liftBinOpV2, h0u64, hAllOnesEq])
  | none =>
      cases rc with
      | none =>
          dsimp only [liftOptConst] at h2 ⊢
          by_cases heq : lhs = rhs
          · subst heq
            simp only [↓reduceIte, beq_self_eq_true] at h2 ⊢
            cases op <;>
              simp only [is_comm_binop_spec, binOpV2_eq_spec, liftBinOpV2, isCommBinOp,
                core.option.Option.is_some,                 Option.isSome_none, Option.isNone_none,
                uncurry_apply_pair, bind_ok, ite_self,
                ↓reduceIte, Bool.false_eq_true, Bool.and_true, Bool.and_false,
                ok.injEq] at h2 ⊢
            all_goals (subst h2; simp [liftSymBinPlan, liftBinOpV2, liftIntTy, h0u64, h1u64])
          · have hneNat : (lhs.val == rhs.val) = false := beq_false_of_ne (fun he => heq (UScalar.eq_of_val_eq he))
            simp only [heq, ↓reduceIte, hneNat, Bool.false_eq_true] at h2 ⊢
            cases op <;>
              simp only [is_comm_binop_spec, binOpV2_eq_spec, liftBinOpV2, isCommBinOp,
                core.option.Option.is_some,                 Option.isSome_none, Option.isNone_none,
                uncurry_apply_pair, bind_ok, ite_self,
                ↓reduceIte, Bool.false_eq_true, Bool.and_true, Bool.and_false,
                ok.injEq] at h2 ⊢
            all_goals (subst h2; simp [liftSymBinPlan, liftBinOpV2])
      | some pR =>
          rcases pR with ⟨rt, rv⟩
          dsimp only [liftOptConst] at h2 ⊢
          have hne : lhs ≠ rhs := fun heq => by have := hSameConst heq; cases this
          have hneNat : (lhs.val == rhs.val) = false := beq_false_of_ne (fun he => hne (UScalar.eq_of_val_eq he))
          simp only [hne, ↓reduceIte, hneNat, Bool.false_eq_true] at h2 ⊢
          rcases mask_val_spec op_ty rv with ⟨c, hc, hceq⟩
          have hc0 : (c = 0#u64) ↔ (maskVal (liftIntTy op_ty) (u64ToUInt64 rv) = 0) := by
            rw [u64_eq_zero_iff, hceq]
          have hcMask : (c = allOnes) ↔ (maskVal (liftIntTy op_ty) (u64ToUInt64 rv) = (liftIntTy op_ty).mask) := by
            rw [← u64ToUInt64_inj, hceq, hAllOnesEq]
          have hcShift : ((UScalar.cast .U32 c &&& sm) = 0#u32) ↔
              ((maskVal (liftIntTy op_ty) (u64ToUInt64 rv)).toUInt32 &&& (liftIntTy op_ty).shiftMask = 0) := by
            rw [u32_eq_zero_iff, u32ToUInt32_and, u64_cast_u32_eq, hceq, hSmEq]
          cases op <;>
            simp only [is_comm_binop_spec, binOpV2_eq_spec, liftBinOpV2, isCommBinOp,
              core.option.Option.is_some,               Option.isSome_none, Option.isNone_some,               uncurry_apply_pair, bind_ok, ite_self,
              hc, hAllOnes, hSm, hc0, hcMask, hcShift, beq_iff_eq, reduceCtorEq, ↓reduceIte,
              Bool.false_eq_true, Bool.and_false] at h2 ⊢
          all_goals
            (try split_ifs at h2 ⊢) <;>
              (simp only [ok.injEq] at h2; subst h2; simp [liftSymBinPlan, liftBinOpV2, h0u64, hAllOnesEq])

private theorem mk_sym_binary_mono {a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena}
    {op : magnetite_ir_v2.BinOpV2} {op_ty : magnetite_ir_v2.IntTy} {lhs rhs idx : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.mk_sym_binary a op op_ty lhs rhs = ok (idx, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.mk_sym_binary at h
  rcases ok_bind_elim h with ⟨sbp, _, h1⟩
  cases sbp with
  | Existing _ => simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact Nat.le_refl _
  | Const _ _ => exact arena_intern_mono h1
  | Node _ _ _ _ => exact arena_intern_mono h1

private theorem mk_sym_binary_spec {a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena}
    {op : magnetite_ir_v2.BinOpV2} {op_ty : magnetite_ir_v2.IntTy} {lhs rhs idx : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.mk_sym_binary a op op_ty lhs rhs = ok (idx, a'))
    (hBound : a'.nodes.val.length < 2 ^ 32) :
    (liftArena a', idx.val) = mkSymBinary (liftArena a) (liftBinOpV2 op) (liftIntTy op_ty) lhs.val rhs.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.mk_sym_binary at h
  simp only [vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨sbp, hsbp, h1⟩
  have hPlan := plan_sym_binary_spec a.nodes.slice op op_ty lhs rhs sbp hsbp
  unfold mkSymBinary; rw [show liftArena a = a.nodes.slice.val.map liftSymNode from rfl, ← hPlan]
  cases sbp with
  | Existing id =>
      simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩; rfl
  | Const ty val =>
      exact arena_intern_spec h1 hBound
  | Node op1 ty1 l1 r1 =>
      exact arena_intern_spec h1 hBound

private theorem mk_sym_cast_mono {a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena}
    {op : magnetite_ir_v2.CastOp} {src_ty dst_ty : magnetite_ir_v2.IntTy} {src idx : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.mk_sym_cast a op src_ty dst_ty src = ok (idx, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.mk_sym_cast at h
  rcases ok_bind_elim h with ⟨o, _, h1⟩
  cases o with
  | some p =>
      rcases ok_bind_elim h1 with ⟨_, _, h2⟩
      rcases ok_bind_elim h2 with ⟨_, _, h3⟩
      exact arena_intern_mono h3
  | none =>
      simp only [castOp_eq_spec, intTy_eq_spec, bind_ok, lift] at h1
      repeat (first
        | exact arena_intern_mono h1
        | (simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact Nat.le_refl _)
        | split at h1
        | (rcases ok_bind_elim h1 with ⟨sn, _, h1⟩; cases sn))

private theorem mk_sym_cast_spec {a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena}
    {op : magnetite_ir_v2.CastOp} {src_ty dst_ty : magnetite_ir_v2.IntTy} {src idx : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.mk_sym_cast a op src_ty dst_ty src = ok (idx, a'))
    (hBound : a'.nodes.val.length < 2 ^ 32) :
    (liftArena a', idx.val) = mkSymCast (liftArena a) (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.mk_sym_cast at h
  rcases ok_bind_elim h with ⟨o, ho, h1⟩
  have hoEq := arena_get_const_spec a src o ho
  unfold mkSymCast; rw [← hoEq]
  cases o with
  | some p =>
      rcases p with ⟨_, v⟩; dsimp only [liftOptConst] at h1 ⊢
      rcases ok_bind_elim h1 with ⟨folded, hfold, h2⟩
      rcases mask_val_spec dst_ty folded with ⟨mv, hmv, hmveq⟩
      rw [hmv] at h2; simp only [bind_ok] at h2
      have hfoldEq := eval_cast_v2_spec op src_ty dst_ty v folded hfold
      have hInt := arena_intern_spec h2 hBound
      simpa [liftSymNode, hmveq, hfoldEq] using hInt
  | none =>
      dsimp only [liftOptConst] at h1 ⊢
      simp only [castOp_eq_spec, intTy_eq_spec, bind_ok, lift] at h1
      have hTruncBranch : ∀ (hTr : (if UScalar.cast .Usize src < alloc.vec.Vec.len a.nodes then do
          let sn ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode) a.nodes (UScalar.cast .Usize src)
          match sn with
          | .Const _ _ => magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_intern a (.Cast op src_ty dst_ty src)
          | .Param _ _ => magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_intern a (.Cast op src_ty dst_ty src)
          | .EffectVal _ _ => magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_intern a (.Cast op src_ty dst_ty src)
          | .Binary _ _ _ _ => magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_intern a (.Cast op src_ty dst_ty src)
          | .Cast iop isty _ isrc =>
            if (liftCastOp iop == CastOp.zext) = true then
              if (liftIntTy isty == liftIntTy dst_ty) = true then ok (isrc, a)
              else magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_intern a (.Cast op src_ty dst_ty src)
            else if (liftCastOp iop == CastOp.sext) = true then
              if (liftIntTy isty == liftIntTy dst_ty) = true then ok (isrc, a)
              else magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_intern a (.Cast op src_ty dst_ty src)
            else magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_intern a (.Cast op src_ty dst_ty src)
          else magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_intern a (.Cast op src_ty dst_ty src)) = ok (idx, a')),
          (liftArena a', idx.val) =
            match (liftArena a)[src.val]? with
            | some (.cast innerOp innerSrcTy _ innerSrc) =>
                if (innerOp == .zext || innerOp == .sext) && innerSrcTy == liftIntTy dst_ty then
                  (liftArena a, innerSrc)
                else arenaIntern (liftArena a) (.cast (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val)
            | _ => arenaIntern (liftArena a) (.cast (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val) := by
        intro hTr
        have hsv : (UScalar.cast .Usize src).val = src.val := u32_cast_usize_val src
        split at hTr
        · rcases ok_bind_elim hTr with ⟨sn, hsn, h2⟩
          have ⟨_, hgsn⟩ := vec_index_ok hsn; rw [hsv] at hgsn
          have hGet : (liftArena a)[src.val]? = some (liftSymNode sn) := by
            simp [liftArena, List.getElem?_map, hgsn]
          rw [hGet]
          cases sn with
          | Const _ _ | Param _ _ | EffectVal _ _ | Binary _ _ _ _ =>
              exact arena_intern_spec h2 hBound
          | Cast iop isty idty isrc =>
              dsimp only [liftSymNode]
              cases hz : (liftCastOp iop == .zext) <;> cases hs : (liftCastOp iop == .sext) <;>
                cases ht : (liftIntTy isty == liftIntTy dst_ty) <;>
                simp only [hz, hs, ht, ↓reduceIte, Bool.false_eq_true, Bool.or_true, Bool.or_false,
                  Bool.and_true, Bool.and_false] at h2 ⊢
              all_goals first
                | (simp only [ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩; rfl)
                | exact arena_intern_spec h2 hBound
        · rename_i hge
          have hge' : (liftArena a).length ≤ src.val := by
            have : ¬((UScalar.cast .Usize src).val < (alloc.vec.Vec.len a.nodes).val) := hge
            rw [u32_cast_usize_val, vec_len_val] at this
            simp [liftArena]; omega
          rw [List.getElem?_eq_none hge']
          exact arena_intern_spec hTr hBound
      cases op <;> simp only [liftCastOp, beq_self_eq_true, ↓reduceIte,
        Bool.true_and] at h1 ⊢
      · exact arena_intern_spec h1 hBound
      · exact arena_intern_spec h1 hBound
      · exact hTruncBranch h1
      · cases hty : (liftIntTy src_ty == liftIntTy dst_ty) with
        | true =>
            simp only [hty, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1 ⊢
            rcases h1 with ⟨rfl, rfl⟩; simp
        | false =>
            simp only [hty, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            exact arena_intern_spec h1 hBound

/-! ## 5. Block Symbolic Execution & Module Validation Refinement -/

private theorem map_sym_ids_at_spec (vm : Slice Std.U32) (vd : Slice Bool) (ids : Slice Std.U32) :
    ∀ (n : Nat) (i : Std.Usize) (out res : alloc.vec.Vec Std.U32),
      ids.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.map_sym_ids_at vm vd ids i out = ok (some res) →
      ∃ tail, mapSymIds (u32sToNatList vm.val) vd.val (u32sToNatList (ids.val.drop i.val)) = some tail ∧
        u32sToNatList res.val = u32sToNatList out.val ++ tail
  | 0, i, out, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.map_sym_ids_at] at h
      have hge : i ≥ Slice.len ids := by show (Slice.len ids).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Option.some.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨[], rfl, by simp⟩
  | n + 1, i, out, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.map_sym_ids_at] at h
      have hlt : ¬(i ≥ Slice.len ids) := by show ¬((Slice.len ids).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i2, hi2, h1⟩
      simp only [lift, bind_ok] at h1
      have ⟨_, hgi2⟩ := slice_index_ok hi2
      have hidv : (UScalar.cast .Usize i2).val = i2.val := u32_cast_usize_val i2
      split at h1
      · simp only [ok.injEq] at h1; cases h1
      · split at h1
        · simp only [ok.injEq] at h1; cases h1
        · rcases ok_bind_elim h1 with ⟨bv, hbv, h2⟩
          have ⟨_, hgbv⟩ := slice_index_ok hbv; rw [hidv] at hgbv
          cases bv with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h2; cases h2
          | true =>
              simp only [↓reduceIte] at h2
              rcases ok_bind_elim h2 with ⟨sid, hsid, h3⟩
              rcases ok_bind_elim h3 with ⟨out1, hout1, h4⟩
              rcases ok_bind_elim h4 with ⟨i6, hi6, hrec⟩
              have ⟨_, hgsid⟩ := slice_index_ok hsid; rw [hidv] at hgsid
              have hout1v := vec_push_ok hout1
              have hi6v : i6.val = i.val + 1 := uscalar_add_ok hi6
              rcases map_sym_ids_at_spec vm vd ids n i6 out1 res (by omega) hrec with ⟨tail, hmap, hresEq⟩
              rw [list_drop_cons hgi2]; simp only [u32sToNatList, List.map_cons, mapSymIds]
              have hvm : (List.map (fun x : Std.U32 => x.val) vm.val)[i2.val]? = some sid.val := by
                simp [List.getElem?_map, hgsid]
              rw [hvm, hgbv]
              have hmap' : mapSymIds (List.map (fun x : Std.U32 => x.val) vm.val) vd.val (List.map (fun x => x.val) (ids.val.drop (i.val + 1))) = some tail := by
                simpa [u32sToNatList, hi6v] using hmap
              refine ⟨sid.val :: tail, by dsimp only; rw [hmap'], ?_⟩
              simp only [u32sToNatList] at hresEq
              rw [hresEq, hout1v, List.map_append]; simp

private theorem bind_block_sym_params_at_mono (f : magnetite_ir_v2.FunctionV2) (params : Slice Std.U32) :
    ∀ (n : Nat) (i : Std.Usize) (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
      (vm vm' : Slice Std.U32) (vd vd' : Slice Bool) (b : Bool),
      params.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.bind_block_sym_params_at a f params i vm vd = ok (b, a', vm', vd') →
      a.nodes.val.length ≤ a'.nodes.val.length
  | 0, i, a, a', vm, vm', vd, vd', b, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.bind_block_sym_params_at] at h
      have hge : i ≥ Slice.len params := by show (Slice.len params).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, _, _⟩; exact Nat.le_refl _
  | n + 1, i, a, a', vm, vm', vd, vd', b, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.bind_block_sym_params_at] at h
      have hlt : ¬(i ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i2, _, h1⟩; simp only [lift, bind_ok] at h1
      split at h1
      · simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl, _, _⟩; exact Nat.le_refl _
      · split at h1
        · simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl, _, _⟩; exact Nat.le_refl _
        · split at h1
          · simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl, _, _⟩; exact Nat.le_refl _
          · rcases ok_bind_elim h1 with ⟨it, _, h2⟩
            rcases ok_bind_elim h2 with ⟨⟨sid, a1⟩, ha1, h3⟩
            simp only [uncurry_apply_pair] at h3
            rcases ok_bind_elim h3 with ⟨vm1, _, h4⟩
            rcases ok_bind_elim h4 with ⟨vd1, _, h5⟩
            rcases ok_bind_elim h5 with ⟨i7, hi7, hrec⟩
            have hi7v : i7.val = i.val + 1 := uscalar_add_ok hi7
            exact Nat.le_trans (arena_intern_mono ha1)
              (bind_block_sym_params_at_mono f params n i7 a1 a' vm1 vm' vd1 vd' b (by omega) hrec)

private theorem bind_block_sym_params_at_spec (f : magnetite_ir_v2.FunctionV2) (params : Slice Std.U32)
    (hPLen : params.val.length < 2 ^ 32) :
    ∀ (n : Nat) (i : Std.Usize) (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
      (vm vm' : Slice Std.U32) (vd vd' : Slice Bool),
      params.val.length - i.val = n →
      a'.nodes.val.length < 2 ^ 32 →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.bind_block_sym_params_at a f params i vm vd = ok (true, a', vm', vd') →
      bindBlockSymParams (liftFunctionV2 f) (liftArena a) (u32sToNatList (params.val.drop i.val))
        i.val (u32sToNatList vm.val) vd.val = some (liftArena a', u32sToNatList vm'.val, vd'.val)
  | 0, i, a, a', vm, vm', vd, vd', hn, _, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.bind_block_sym_params_at] at h
      have hge : i ≥ Slice.len params := by show (Slice.len params).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl, rfl⟩
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, a, a', vm, vm', vd, vd', hn, hBound, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.bind_block_sym_params_at] at h
      have hlt : ¬(i ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i2, hi2, h1⟩; simp only [lift, bind_ok] at h1
      have ⟨_, hgi2⟩ := slice_index_ok hi2
      have hpv : (UScalar.cast .Usize i2).val = i2.val := u32_cast_usize_val i2
      split at h1
      · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
      · split at h1
        · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
        · split at h1
          · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
          · rcases ok_bind_elim h1 with ⟨it, hit, h2⟩
            rcases ok_bind_elim h2 with ⟨⟨sid, a1⟩, ha1, h3⟩
            simp only [uncurry_apply_pair] at h3
            rcases ok_bind_elim h3 with ⟨vm1, hvm1, h4⟩
            rcases ok_bind_elim h4 with ⟨vd1, hvd1, h5⟩
            rcases ok_bind_elim h5 with ⟨i7, hi7, hrec⟩
            have ⟨_, hgit⟩ := vec_index_ok hit; rw [hpv] at hgit
            have ⟨hpltVm, hvm1v⟩ := slice_update_ok hvm1; rw [hpv] at hpltVm hvm1v
            have ⟨hpltVd, hvd1v⟩ := slice_update_ok hvd1; rw [hpv] at hpltVd hvd1v
            have hi7v : i7.val = i.val + 1 := uscalar_add_ok hi7
            have hMono := bind_block_sym_params_at_mono f params n i7 a1 a' vm1 vm' vd1 vd' true (by omega) hrec
            have hInt := arena_intern_spec ha1 (by omega)
            have hi6v : (UScalar.cast .U32 i).val = i.val := usize_cast_u32_val (by omega)
            have hih := bind_block_sym_params_at_spec f params hPLen n i7 a1 a' vm1 vm' vd1 vd' (by omega) hBound hrec
            rw [list_drop_cons hgi2]; simp only [u32sToNatList, List.map_cons, bindBlockSymParams]
            have hpltVmL : i2.val < (vm.val.map (fun x : Std.U32 => x.val)).length := by simpa using hpltVm
            have hvt : (liftFunctionV2 f).valueTypes[i2.val]? = some (liftIntTy it) := by
              simp [liftFunctionV2, List.getElem?_map, hgit]
            simp only [hpltVmL, hpltVd, decide_true, Bool.and_self, ↓reduceIte, hvt]
            have hInt' : arenaIntern (liftArena a) (.param i.val (liftIntTy it)) = (liftArena a1, sid.val) := by
              simpa [liftSymNode, hi6v] using hInt.symm
            rw [hInt']; dsimp only
            have hvmSet : u32sToNatList vm1.val = (u32sToNatList vm.val).set i2.val sid.val := by
              rw [hvm1v, u32sToNatList, List.map_set]; rfl
            rw [hvmSet, hvd1v, hi7v] at hih
            simpa [u32sToNatList] using hih

private theorem sym_exec_one_instr_mono (m : magnetite_ir_v2.ModuleV2)
    (ins : magnetite_ir_v2.InstrV2) (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
    (st st' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrSymState) (b : Bool)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_one_instr a m ins st = ok (b, a', st')) :
    a.nodes.val.length ≤ a'.nodes.val.length ∧ st.effects.val.length ≤ st'.effects.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_one_instr at h
  cases ins <;> simp only [lift, bind_ok] at h
  all_goals
    repeat (first
      | (simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
      | split at h)
  · -- Const
    rcases ok_bind_elim h with ⟨_, _, h1⟩; rcases ok_bind_elim h1 with ⟨⟨_, a1⟩, ha1, h2⟩
    simp only [uncurry_apply_pair] at h2
    rcases ok_bind_elim h2 with ⟨⟨_, _⟩, _, h3⟩; simp only [uncurry_apply_pair] at h3
    rcases ok_bind_elim h3 with ⟨⟨_, _⟩, _, h4⟩
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨_, rfl, rfl⟩
    exact ⟨arena_intern_mono ha1, Nat.le_refl _⟩
  · -- Copy
    rcases ok_bind_elim h with ⟨b0, _, h1⟩; cases b0
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [↓reduceIte] at h1
      rcases ok_bind_elim h1 with ⟨_, _, h2⟩
      rcases ok_bind_elim h2 with ⟨⟨_, _⟩, _, h3⟩; simp only [uncurry_apply_pair] at h3
      rcases ok_bind_elim h3 with ⟨⟨_, _⟩, _, h4⟩
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · -- Binary
    rcases ok_bind_elim h with ⟨b0, _, h1⟩; cases b0
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [↓reduceIte] at h1
      rcases ok_bind_elim h1 with ⟨b1, _, h2⟩; cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · simp only [↓reduceIte] at h2
        rcases ok_bind_elim h2 with ⟨_, _, h3⟩; rcases ok_bind_elim h3 with ⟨_, _, h4⟩
        rcases ok_bind_elim h4 with ⟨⟨_, a1⟩, ha1, h5⟩; simp only [uncurry_apply_pair] at h5
        rcases ok_bind_elim h5 with ⟨⟨_, _⟩, _, h6⟩; simp only [uncurry_apply_pair] at h6
        rcases ok_bind_elim h6 with ⟨⟨_, _⟩, _, h7⟩
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h7; rcases h7 with ⟨_, rfl, rfl⟩
        exact ⟨mk_sym_binary_mono ha1, Nat.le_refl _⟩
  · -- Cast
    rcases ok_bind_elim h with ⟨b0, _, h1⟩; cases b0
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [↓reduceIte] at h1
      rcases ok_bind_elim h1 with ⟨_, _, h2⟩
      rcases ok_bind_elim h2 with ⟨⟨_, a1⟩, ha1, h3⟩; simp only [uncurry_apply_pair] at h3
      rcases ok_bind_elim h3 with ⟨⟨_, _⟩, _, h4⟩; simp only [uncurry_apply_pair] at h4
      rcases ok_bind_elim h4 with ⟨⟨_, _⟩, _, h5⟩
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h5; rcases h5 with ⟨_, rfl, rfl⟩
      exact ⟨mk_sym_cast_mono ha1, Nat.le_refl _⟩
  · -- Load
    rcases ok_bind_elim h with ⟨b0, _, h1⟩; cases b0
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [↓reduceIte] at h1
      rcases ok_bind_elim h1 with ⟨_, _, h2⟩; rcases ok_bind_elim h2 with ⟨eff1, heff1, h3⟩
      rcases ok_bind_elim h3 with ⟨⟨_, a1⟩, ha1, h4⟩; simp only [uncurry_apply_pair] at h4
      rcases ok_bind_elim h4 with ⟨⟨_, _⟩, _, h5⟩; simp only [uncurry_apply_pair] at h5
      rcases ok_bind_elim h5 with ⟨⟨_, _⟩, _, h6⟩
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h6; rcases h6 with ⟨_, rfl, rfl⟩
      exact ⟨arena_intern_mono ha1, by rw [vec_push_ok heff1]; simp⟩
  · -- Store
    rcases ok_bind_elim h with ⟨b0, _, h1⟩; cases b0
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [↓reduceIte] at h1
      rcases ok_bind_elim h1 with ⟨b1, _, h2⟩; cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · simp only [↓reduceIte] at h2
        rcases ok_bind_elim h2 with ⟨_, _, h3⟩; rcases ok_bind_elim h3 with ⟨_, _, h4⟩
        rcases ok_bind_elim h4 with ⟨eff1, heff1, h5⟩
        simp only [ok.injEq, Prod.mk.injEq] at h5; rcases h5 with ⟨_, rfl, rfl⟩
        exact ⟨Nat.le_refl _, by rw [vec_push_ok heff1]; simp⟩
  · -- Call
    rcases ok_bind_elim h with ⟨o, _, h1⟩; cases o
    · simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl, rfl⟩; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only at h1
      rcases ok_bind_elim h1 with ⟨eff1, heff1, h2⟩
      rcases ok_bind_elim h2 with ⟨_, _, h3⟩
      rcases ok_bind_elim h3 with ⟨⟨_, a1⟩, ha1, h4⟩; simp only [uncurry_apply_pair] at h4
      rcases ok_bind_elim h4 with ⟨⟨_, _⟩, _, h5⟩; simp only [uncurry_apply_pair] at h5
      rcases ok_bind_elim h5 with ⟨⟨_, _⟩, _, h6⟩
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h6; rcases h6 with ⟨_, rfl, rfl⟩
      exact ⟨arena_intern_mono ha1, by rw [vec_push_ok heff1]; simp⟩

private theorem sym_exec_one_instr_spec (m : magnetite_ir_v2.ModuleV2)
    (ins : magnetite_ir_v2.InstrV2) (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
    (st st' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrSymState)
    (hBound : a'.nodes.val.length < 2 ^ 32)
    (hEffB : st'.effects.val.length < 2 ^ 32)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_one_instr a m ins st = ok (true, a', st')) :
    symExecOneInstr (liftModuleV2 m) (liftArena a) (liftInstrV2 ins)
      (u32sToNatList st.val_map.val) st.val_defined.val (st.effects.val.map liftSymEffect) =
      some (liftArena a', u32sToNatList st'.val_map.val, st'.val_defined.val, st'.effects.val.map liftSymEffect) := by
  have ⟨_, hEffMono⟩ := sym_exec_one_instr_mono m ins a a' st st' true h
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_one_instr at h
  unfold symExecOneInstr
  cases ins with
  | Const dst ty val =>
      simp only [lift, bind_ok] at h; dsimp only [liftInstrV2]
      have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
      split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      · split at h
        · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
        · rcases ok_bind_elim h with ⟨mv, hmv, h1⟩
          rcases ok_bind_elim h1 with ⟨⟨sid, a1⟩, ha1, h2⟩
          simp only [uncurry_apply_pair] at h2
          rcases ok_bind_elim h2 with ⟨⟨_, bm⟩, hbm, h3⟩
          simp only [uncurry_apply_pair] at h3
          rcases ok_bind_elim h3 with ⟨⟨_, bd⟩, hbd, h4⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨_, rfl, rfl⟩
          rcases mask_val_spec ty val with ⟨mv', hmv', hmveq⟩
          rw [hmv'] at hmv; simp only [ok.injEq] at hmv; subst mv'
          have ⟨hdM, _, hbmv⟩ := vec_index_mut_ok hbm; rw [hdv] at hdM
          have ⟨hdD, _, hbdv⟩ := vec_index_mut_ok hbd; rw [hdv] at hdD
          have hInt := arena_intern_spec ha1 hBound
          have hdML : dst.val < (u32sToNatList st.val_map.val).length := by simpa [u32sToNatList] using hdM
          simp only [hdML, hdD, decide_true, Bool.and_self, ↓reduceIte]
          have hInt' : arenaIntern (liftArena a) (.const (liftIntTy ty) (maskVal (liftIntTy ty) (u64ToUInt64 val))) =
              (liftArena a1, sid.val) := by simpa [liftSymNode, hmveq] using hInt.symm
          rw [hInt']; dsimp only
          have hvmSet : u32sToNatList (bm sid).val = (u32sToNatList st.val_map.val).set dst.val sid.val := by
            rw [hbmv sid, hdv, u32sToNatList, List.map_set]; rfl
          rw [hvmSet, hbdv true, hdv]
  | Copy dst src =>
      simp only [lift, bind_ok] at h; dsimp only [liftInstrV2]
      have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
      have hsv : (UScalar.cast .Usize src).val = src.val := u32_cast_usize_val src
      repeat (split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1)
      rcases ok_bind_elim h with ⟨b0, hb0, h1⟩
      have ⟨_, hgb0⟩ := vec_index_ok hb0; rw [hsv] at hgb0
      cases b0 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1; cases h1.1
      | true =>
          simp only [↓reduceIte] at h1
          rcases ok_bind_elim h1 with ⟨sid, hsid, h2⟩
          rcases ok_bind_elim h2 with ⟨⟨_, bm⟩, hbm, h3⟩
          simp only [uncurry_apply_pair] at h3
          rcases ok_bind_elim h3 with ⟨⟨_, bd⟩, hbd, h4⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨_, rfl, rfl⟩
          have ⟨_, hgsid⟩ := vec_index_ok hsid; rw [hsv] at hgsid
          have ⟨hdM, _, hbmv⟩ := vec_index_mut_ok hbm; rw [hdv] at hdM
          have ⟨hdD, _, hbdv⟩ := vec_index_mut_ok hbd; rw [hdv] at hdD
          have hdML : dst.val < (u32sToNatList st.val_map.val).length := by simpa [u32sToNatList] using hdM
          have hvmS : (u32sToNatList st.val_map.val)[src.val]? = some sid.val := by
            simp [u32sToNatList, List.getElem?_map, hgsid]
          simp only [hdML, hdD, decide_true, Bool.and_self, ↓reduceIte, hvmS, hgb0]
          have hvmSet : u32sToNatList (bm sid).val = (u32sToNatList st.val_map.val).set dst.val sid.val := by
            rw [hbmv sid, hdv, u32sToNatList, List.map_set]; rfl
          rw [hvmSet, hbdv true, hdv]
  | Binary dst op opTy lhs rhs =>
      simp only [lift, bind_ok] at h; dsimp only [liftInstrV2]
      have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
      have hlv : (UScalar.cast .Usize lhs).val = lhs.val := u32_cast_usize_val lhs
      have hrv : (UScalar.cast .Usize rhs).val = rhs.val := u32_cast_usize_val rhs
      repeat (split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1)
      rcases ok_bind_elim h with ⟨b0, hb0, h1⟩
      have ⟨_, hgb0⟩ := vec_index_ok hb0; rw [hlv] at hgb0
      cases b0 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1; cases h1.1
      | true =>
          simp only [↓reduceIte] at h1
          rcases ok_bind_elim h1 with ⟨b1, hb1, h2⟩
          have ⟨_, hgb1⟩ := vec_index_ok hb1; rw [hrv] at hgb1
          cases b1 with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; cases h2.1
          | true =>
              simp only [↓reduceIte] at h2
              rcases ok_bind_elim h2 with ⟨lsid, hlsid, h3⟩
              rcases ok_bind_elim h3 with ⟨rsid, hrsid, h4⟩
              rcases ok_bind_elim h4 with ⟨⟨sid, a1⟩, ha1, h5⟩
              simp only [uncurry_apply_pair] at h5
              rcases ok_bind_elim h5 with ⟨⟨_, bm⟩, hbm, h6⟩
              simp only [uncurry_apply_pair] at h6
              rcases ok_bind_elim h6 with ⟨⟨_, bd⟩, hbd, h7⟩
              simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h7; rcases h7 with ⟨_, rfl, rfl⟩
              have ⟨_, hgl⟩ := vec_index_ok hlsid; rw [hlv] at hgl
              have ⟨_, hgr⟩ := vec_index_ok hrsid; rw [hrv] at hgr
              have ⟨hdM, _, hbmv⟩ := vec_index_mut_ok hbm; rw [hdv] at hdM
              have ⟨hdD, _, hbdv⟩ := vec_index_mut_ok hbd; rw [hdv] at hdD
              have hMk := mk_sym_binary_spec ha1 hBound
              have hdML : dst.val < (u32sToNatList st.val_map.val).length := by simpa [u32sToNatList] using hdM
              have hvmL : (u32sToNatList st.val_map.val)[lhs.val]? = some lsid.val := by
                simp [u32sToNatList, List.getElem?_map, hgl]
              have hvmR : (u32sToNatList st.val_map.val)[rhs.val]? = some rsid.val := by
                simp [u32sToNatList, List.getElem?_map, hgr]
              simp only [hdML, hdD, decide_true, Bool.and_self, ↓reduceIte, hvmL, hvmR, hgb0, hgb1]
              rw [← hMk]; dsimp only
              have hvmSet : u32sToNatList (bm sid).val = (u32sToNatList st.val_map.val).set dst.val sid.val := by
                rw [hbmv sid, hdv, u32sToNatList, List.map_set]; rfl
              rw [hvmSet, hbdv true, hdv]
  | Cast dst op srcTy dstTy src =>
      simp only [lift, bind_ok] at h; dsimp only [liftInstrV2]
      have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
      have hsv : (UScalar.cast .Usize src).val = src.val := u32_cast_usize_val src
      repeat (split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1)
      rcases ok_bind_elim h with ⟨b0, hb0, h1⟩
      have ⟨_, hgb0⟩ := vec_index_ok hb0; rw [hsv] at hgb0
      cases b0 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1; cases h1.1
      | true =>
          simp only [↓reduceIte] at h1
          rcases ok_bind_elim h1 with ⟨ssid, hssid, h2⟩
          rcases ok_bind_elim h2 with ⟨⟨sid, a1⟩, ha1, h3⟩
          simp only [uncurry_apply_pair] at h3
          rcases ok_bind_elim h3 with ⟨⟨_, bm⟩, hbm, h4⟩
          simp only [uncurry_apply_pair] at h4
          rcases ok_bind_elim h4 with ⟨⟨_, bd⟩, hbd, h5⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h5; rcases h5 with ⟨_, rfl, rfl⟩
          have ⟨_, hgs⟩ := vec_index_ok hssid; rw [hsv] at hgs
          have ⟨hdM, _, hbmv⟩ := vec_index_mut_ok hbm; rw [hdv] at hdM
          have ⟨hdD, _, hbdv⟩ := vec_index_mut_ok hbd; rw [hdv] at hdD
          have hMk := mk_sym_cast_spec ha1 hBound
          have hdML : dst.val < (u32sToNatList st.val_map.val).length := by simpa [u32sToNatList] using hdM
          have hvmS : (u32sToNatList st.val_map.val)[src.val]? = some ssid.val := by
            simp [u32sToNatList, List.getElem?_map, hgs]
          simp only [hdML, hdD, decide_true, Bool.and_self, ↓reduceIte, hvmS, hgb0]
          rw [← hMk]; dsimp only
          have hvmSet : u32sToNatList (bm sid).val = (u32sToNatList st.val_map.val).set dst.val sid.val := by
            rw [hbmv sid, hdv, u32sToNatList, List.map_set]; rfl
          rw [hvmSet, hbdv true, hdv]
  | Load dst width signed dstTy addr =>
      simp only [lift, bind_ok] at h; dsimp only [liftInstrV2]
      have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
      have hav : (UScalar.cast .Usize addr).val = addr.val := u32_cast_usize_val addr
      repeat (split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1)
      rcases ok_bind_elim h with ⟨b0, hb0, h1⟩
      have ⟨_, hgb0⟩ := vec_index_ok hb0; rw [hav] at hgb0
      cases b0 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1; cases h1.1
      | true =>
          simp only [↓reduceIte] at h1
          rcases ok_bind_elim h1 with ⟨asid, hasid, h2⟩
          rcases ok_bind_elim h2 with ⟨eff1, heff1, h3⟩
          rcases ok_bind_elim h3 with ⟨⟨sid, a1⟩, ha1, h4⟩
          simp only [uncurry_apply_pair] at h4
          rcases ok_bind_elim h4 with ⟨⟨_, bm⟩, hbm, h5⟩
          simp only [uncurry_apply_pair] at h5
          rcases ok_bind_elim h5 with ⟨⟨_, bd⟩, hbd, h6⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h6; rcases h6 with ⟨_, rfl, rfl⟩
          have ⟨_, hga⟩ := vec_index_ok hasid; rw [hav] at hga
          have heff1v := vec_push_ok heff1
          have ⟨hdM, _, hbmv⟩ := vec_index_mut_ok hbm; rw [hdv] at hdM
          have ⟨hdD, _, hbdv⟩ := vec_index_mut_ok hbd; rw [hdv] at hdD
          have hInt := arena_intern_spec ha1 hBound
          have heIdx : (UScalar.cast .U32 (alloc.vec.Vec.len st.effects)).val = st.effects.val.length := by
            rw [usize_cast_u32_val (by rw [vec_len_val]; omega), vec_len_val]
          have hdML : dst.val < (u32sToNatList st.val_map.val).length := by simpa [u32sToNatList] using hdM
          have hvmA : (u32sToNatList st.val_map.val)[addr.val]? = some asid.val := by
            simp [u32sToNatList, List.getElem?_map, hga]
          simp only [hdML, hdD, decide_true, Bool.and_self, ↓reduceIte, hvmA, hgb0]
          have hInt' : arenaIntern (liftArena a) (.effectVal (st.effects.val.map liftSymEffect).length (liftIntTy dstTy)) =
              (liftArena a1, sid.val) := by simpa [liftSymNode, heIdx] using hInt.symm
          rw [hInt']; dsimp only
          have hvmSet : u32sToNatList (bm sid).val = (u32sToNatList st.val_map.val).set dst.val sid.val := by
            rw [hbmv sid, hdv, u32sToNatList, List.map_set]; rfl
          rw [hvmSet, hbdv true, hdv, heff1v, List.map_append]; rfl
  | Store width addr val =>
      simp only [lift, bind_ok] at h; dsimp only [liftInstrV2]
      have hav : (UScalar.cast .Usize addr).val = addr.val := u32_cast_usize_val addr
      have hvv : (UScalar.cast .Usize val).val = val.val := u32_cast_usize_val val
      repeat (split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1)
      rcases ok_bind_elim h with ⟨b0, hb0, h1⟩
      have ⟨_, hgb0⟩ := vec_index_ok hb0; rw [hav] at hgb0
      cases b0 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1; cases h1.1
      | true =>
          simp only [↓reduceIte] at h1
          rcases ok_bind_elim h1 with ⟨b1, hb1, h2⟩
          have ⟨_, hgb1⟩ := vec_index_ok hb1; rw [hvv] at hgb1
          cases b1 with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; cases h2.1
          | true =>
              simp only [↓reduceIte] at h2
              rcases ok_bind_elim h2 with ⟨asid, hasid, h3⟩
              rcases ok_bind_elim h3 with ⟨vsid, hvsid, h4⟩
              rcases ok_bind_elim h4 with ⟨eff1, heff1, h5⟩
              simp only [ok.injEq, Prod.mk.injEq] at h5; rcases h5 with ⟨_, rfl, rfl⟩
              have ⟨_, hga⟩ := vec_index_ok hasid; rw [hav] at hga
              have ⟨_, hgv⟩ := vec_index_ok hvsid; rw [hvv] at hgv
              have heff1v := vec_push_ok heff1
              have hvmA : (u32sToNatList st.val_map.val)[addr.val]? = some asid.val := by
                simp [u32sToNatList, List.getElem?_map, hga]
              have hvmV : (u32sToNatList st.val_map.val)[val.val]? = some vsid.val := by
                simp [u32sToNatList, List.getElem?_map, hgv]
              rw [hvmA, hgb0, hvmV, hgb1, heff1v, List.map_append]; rfl
  | Call dst callee args =>
      simp only [lift, bind_ok, vec_deref_eq] at h; dsimp only [liftInstrV2]
      have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
      have hcv : (UScalar.cast .Usize callee).val = callee.val := u32_cast_usize_val callee
      repeat (split at h; · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1)
      rcases ok_bind_elim h with ⟨o, ho, h1⟩
      cases o with
      | none => simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
      | some sargs =>
          simp only at h1
          rcases ok_bind_elim h1 with ⟨eff1, heff1, h2⟩
          rcases ok_bind_elim h2 with ⟨cf, hcf, h3⟩
          rcases ok_bind_elim h3 with ⟨⟨sid, a1⟩, ha1, h4⟩
          simp only [uncurry_apply_pair] at h4
          rcases ok_bind_elim h4 with ⟨⟨_, bm⟩, hbm, h5⟩
          simp only [uncurry_apply_pair] at h5
          rcases ok_bind_elim h5 with ⟨⟨_, bd⟩, hbd, h6⟩
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h6; rcases h6 with ⟨_, rfl, rfl⟩
          rcases map_sym_ids_at_spec st.val_map.slice st.val_defined.slice args.slice
              args.val.length 0#usize (alloc.vec.Vec.new Std.U32) sargs (by simp) ho with ⟨tail, hmap, hEq⟩
          have hnil : u32sToNatList (alloc.vec.Vec.new Std.U32).val = [] := rfl
          rw [hnil, List.nil_append] at hEq
          have hmap' : mapSymIds (u32sToNatList st.val_map.val) st.val_defined.val (u32sToNatList args.val) =
              some (u32sToNatList sargs.val) := by simpa [hEq] using hmap
          have ⟨_, hgcf⟩ := vec_index_ok hcf; rw [hcv] at hgcf
          have hgcfL : (liftModuleV2 m).functions[callee.val]? = some (liftFunctionV2 cf) := by
            simp [liftModuleV2, List.getElem?_map, hgcf]
          have heff1v := vec_push_ok heff1
          have ⟨hdM, _, hbmv⟩ := vec_index_mut_ok hbm; rw [hdv] at hdM
          have ⟨hdD, _, hbdv⟩ := vec_index_mut_ok hbd; rw [hdv] at hdD
          have hInt := arena_intern_spec ha1 hBound
          have heIdx : (UScalar.cast .U32 (alloc.vec.Vec.len st.effects)).val = st.effects.val.length := by
            rw [usize_cast_u32_val (by rw [vec_len_val]; omega), vec_len_val]
          have hdML : dst.val < (u32sToNatList st.val_map.val).length := by simpa [u32sToNatList] using hdM
          simp only [hdML, hdD, decide_true, Bool.and_self, ↓reduceIte, hgcfL, hmap']
          have hInt' : arenaIntern (liftArena a) (.effectVal (st.effects.val.map liftSymEffect).length (liftFunctionV2 cf).retTy) =
              (liftArena a1, sid.val) := by simpa [liftSymNode, liftFunctionV2, heIdx] using hInt.symm
          rw [hInt']; dsimp only
          have hvmSet : u32sToNatList (bm sid).val = (u32sToNatList st.val_map.val).set dst.val sid.val := by
            rw [hbmv sid, hdv, u32sToNatList, List.map_set]; rfl
          rw [hvmSet, hbdv true, hdv, heff1v, List.map_append]; rfl

private theorem sym_exec_instrs_at_mono (m : magnetite_ir_v2.ModuleV2)
    (instrs : Slice magnetite_ir_v2.InstrV2) :
    ∀ (n : Nat) (i : Std.Usize) (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
      (st st' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrSymState) (b : Bool),
      instrs.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_instrs_at a m instrs i st = ok (b, a', st') →
      a.nodes.val.length ≤ a'.nodes.val.length ∧ st.effects.val.length ≤ st'.effects.val.length
  | 0, i, a, a', st, st', b, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_instrs_at] at h
      have hge : i ≥ Slice.len instrs := by show (Slice.len instrs).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | n + 1, i, a, a', st, st', b, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_instrs_at] at h
      have hlt : ¬(i ≥ Slice.len instrs) := by show ¬((Slice.len instrs).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨iv, _, h1⟩
      rcases ok_bind_elim h1 with ⟨⟨b1, a1, st1⟩, hstep, h2⟩
      have ⟨hm1, he1⟩ := sym_exec_one_instr_mono m iv a a1 st st1 b1 hstep
      cases b1 with
      | false =>
          simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2
          rcases h2 with ⟨_, rfl, rfl⟩; exact ⟨hm1, he1⟩
      | true =>
          simp only [uncurry_apply_pair, ↓reduceIte] at h2
          rcases ok_bind_elim h2 with ⟨i2, hi2, hrec⟩
          have hi2v : i2.val = i.val + 1 := uscalar_add_ok hi2
          have ⟨hm2, he2⟩ := sym_exec_instrs_at_mono m instrs n i2 a1 a' st1 st' b (by omega) hrec
          exact ⟨Nat.le_trans hm1 hm2, Nat.le_trans he1 he2⟩

private theorem sym_exec_instrs_at_spec (m : magnetite_ir_v2.ModuleV2)
    (instrs : Slice magnetite_ir_v2.InstrV2) :
    ∀ (n : Nat) (i : Std.Usize) (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
      (st st' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrSymState),
      instrs.val.length - i.val = n →
      a'.nodes.val.length < 2 ^ 32 →
      st'.effects.val.length < 2 ^ 32 →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_instrs_at a m instrs i st = ok (true, a', st') →
      symExecInstrs (liftModuleV2 m) (liftArena a) ((instrs.val.drop i.val).map liftInstrV2)
        (u32sToNatList st.val_map.val) st.val_defined.val (st.effects.val.map liftSymEffect) =
        some (liftArena a', u32sToNatList st'.val_map.val, st'.val_defined.val, st'.effects.val.map liftSymEffect)
  | 0, i, a, a', st, st', hn, _, _, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_instrs_at] at h
      have hge : i ≥ Slice.len instrs := by show (Slice.len instrs).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, a, a', st, st', hn, hBound, hEffB, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_instrs_at] at h
      have hlt : ¬(i ≥ Slice.len instrs) := by show ¬((Slice.len instrs).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨iv, hiv, h1⟩
      have ⟨_, hgiv⟩ := slice_index_ok hiv
      rcases ok_bind_elim h1 with ⟨⟨b1, a1, st1⟩, hstep, h2⟩
      cases b1 with
      | false => simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; cases h2.1
      | true =>
          simp only [uncurry_apply_pair, ↓reduceIte] at h2
          rcases ok_bind_elim h2 with ⟨i2, hi2, hrec⟩
          have hi2v : i2.val = i.val + 1 := uscalar_add_ok hi2
          have ⟨hm2, he2⟩ := sym_exec_instrs_at_mono m instrs n i2 a1 a' st1 st' true (by omega) hrec
          have hOne := sym_exec_one_instr_spec m iv a a1 st st1 (by omega) (by omega) hstep
          have hih := sym_exec_instrs_at_spec m instrs n i2 a1 a' st1 st' (by omega) hBound hEffB hrec
          rw [list_drop_cons hgiv]; simp only [List.map_cons, symExecInstrs, hOne]
          rwa [hi2v] at hih

private theorem sym_exec_block_mono (m : magnetite_ir_v2.ModuleV2) (f : magnetite_ir_v2.FunctionV2)
    (b : magnetite_ir_v2.BlockV2) (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
    (res : Option (alloc.vec.Vec magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymEffect × magnetite_ir_v2.magnetite_v2_validator.ir_opt.CanonTerm))
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_block a m f b = ok (res, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_block at h
  rcases ok_bind_elim h with ⟨_, _, h1⟩; rcases ok_bind_elim h1 with ⟨_, _, h2⟩
  simp only [lift, bind_ok, vec_deref_eq, alloc.vec.Vec.deref_mut, uncurry_apply_pair] at h2
  rcases ok_bind_elim h2 with ⟨⟨bp, a1, _, _⟩, hbp, h3⟩
  have hm1 := bind_block_sym_params_at_mono f b.params.slice b.params.val.length 0#usize a a1 _ _ _ _ bp (by simp) hbp
  cases bp with
  | false => simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨_, rfl⟩; exact hm1
  | true =>
      simp only [uncurry_apply_pair, ↓reduceIte] at h3
      rcases ok_bind_elim h3 with ⟨⟨bi, a2, st⟩, hbi, h4⟩
      have hm2 := (sym_exec_instrs_at_mono m b.instrs.slice b.instrs.val.length 0#usize a1 a2 _ st bi (by simp) hbi).1
      have h12 := Nat.le_trans hm1 hm2
      cases bi with
      | false => simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨_, rfl⟩; exact h12
      | true =>
          simp +zetaHave only [uncurry_apply_pair, ↓reduceIte] at h4
          cases htm : b.term with
          | Jump _ _ =>
              rw [htm] at h4; dsimp only at h4
              rcases ok_bind_elim h4 with ⟨o, _, h5⟩
              cases o <;> (simp only [ok.injEq, Prod.mk.injEq] at h5; rcases h5 with ⟨_, rfl⟩; exact h12)
          | Return _ =>
              rw [htm] at h4; dsimp only at h4
              split at h4
              · simp only [ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨_, rfl⟩; exact h12
              · split at h4
                · simp only [ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨_, rfl⟩; exact h12
                · rcases ok_bind_elim h4 with ⟨b2, _, h5⟩
                  cases b2 with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h5; rcases h5 with ⟨_, rfl⟩; exact h12
                  | true =>
                      simp only [↓reduceIte] at h5
                      rcases ok_bind_elim h5 with ⟨_, _, h6⟩
                      simp only [ok.injEq, Prod.mk.injEq] at h6; rcases h6 with ⟨_, rfl⟩; exact h12
          | BrIf _ _ _ _ _ =>
              rw [htm] at h4; dsimp only at h4
              split at h4
              · simp only [ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨_, rfl⟩; exact h12
              · split at h4
                · simp only [ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨_, rfl⟩; exact h12
                · rcases ok_bind_elim h4 with ⟨b2, _, h5⟩
                  cases b2 with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h5; rcases h5 with ⟨_, rfl⟩; exact h12
                  | true =>
                      simp +zetaHave only [↓reduceIte] at h5
                      rcases ok_bind_elim h5 with ⟨_, _, h6⟩
                      rcases ok_bind_elim h6 with ⟨o1, _, h7⟩
                      cases o1 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at h7; rcases h7 with ⟨_, rfl⟩; exact h12
                      | some _ =>
                          simp +zetaHave only at h7
                          rcases ok_bind_elim h7 with ⟨o2, _, h8⟩
                          cases o2 with
                          | none => simp only [ok.injEq, Prod.mk.injEq] at h8; rcases h8 with ⟨_, rfl⟩; exact h12
                          | some _ =>
                              rcases ok_bind_elim h8 with ⟨oc, _, h9⟩
                              cases oc with
                              | some p =>
                                  rcases p with ⟨_, _⟩
                                  simp +zetaHave only [uncurry_apply_pair] at h9
                                  split at h9 <;> (simp only [ok.injEq, Prod.mk.injEq] at h9; rcases h9 with ⟨_, rfl⟩; exact h12)
                              | none =>
                                  dsimp only at h9
                                  split at h9
                                  · rcases ok_bind_elim h9 with ⟨b3, _, h10⟩
                                    cases b3 <;> (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h10; rcases h10 with ⟨_, rfl⟩; exact h12)
                                  · simp only [ok.injEq, Prod.mk.injEq] at h9; rcases h9 with ⟨_, rfl⟩; exact h12

private theorem sym_exec_block_spec (m : magnetite_ir_v2.ModuleV2) (f : magnetite_ir_v2.FunctionV2)
    (b : magnetite_ir_v2.BlockV2) (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
    (effs : alloc.vec.Vec magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymEffect)
    (term : magnetite_ir_v2.magnetite_v2_validator.ir_opt.CanonTerm)
    (hPLen : b.params.val.length < 2 ^ 32)
    (hBound : a'.nodes.val.length < 2 ^ 32)
    (hEffB : effs.val.length < 2 ^ 32)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_block a m f b = ok (some (effs, term), a')) :
    symExecBlock (liftModuleV2 m) (liftFunctionV2 f) (liftBlockV2 b) (liftArena a) =
      some (liftArena a', effs.val.map liftSymEffect, liftCanonTerm term) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_block at h
  rcases ok_bind_elim h with ⟨v0, hv0, h1⟩
  rcases ok_bind_elim h1 with ⟨v1, hv1, h2⟩
  have hv0v : v0.val = List.replicate f.value_types.val.length 0#u32 :=
    vec_from_elem_ok (cl := core.clone.CloneU32) (x := 0#u32) rfl hv0
  have hv1v : v1.val = List.replicate f.value_types.val.length false :=
    vec_from_elem_ok (cl := core.clone.CloneBool) (x := false) rfl hv1
  simp only [lift, bind_ok, vec_deref_eq, alloc.vec.Vec.deref_mut, uncurry_apply_pair] at h2
  rcases ok_bind_elim h2 with ⟨⟨bp, a1, s3, s4⟩, hbp, h3⟩
  cases bp with
  | false => simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h3; cases h3.1
  | true =>
      simp only [uncurry_apply_pair, ↓reduceIte] at h3
      rcases ok_bind_elim h3 with ⟨⟨bi, a2, st⟩, hbi, h4⟩
      cases bi with
      | false => simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h4; cases h4.1
      | true =>
          simp +zetaHave only [uncurry_apply_pair, ↓reduceIte] at h4
          -- First determine that `a2 = a'` and `st.effects = effs` in all 3 terminator arms
          have hA2Eq : a2 = a' ∧ st.effects = effs := by
            cases htm : b.term with
            | Jump _ _ =>
                rw [htm] at h4; dsimp only at h4
                rcases ok_bind_elim h4 with ⟨o, _, h5⟩
                cases o with
                | none => simp only [ok.injEq, Prod.mk.injEq] at h5; cases h5.1
                | some _ => simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h5; exact ⟨h5.2, h5.1.1⟩
            | Return _ =>
                rw [htm] at h4; dsimp only at h4
                split at h4
                · simp only [ok.injEq, Prod.mk.injEq] at h4; cases h4.1
                · split at h4
                  · simp only [ok.injEq, Prod.mk.injEq] at h4; cases h4.1
                  · rcases ok_bind_elim h4 with ⟨b2, _, h5⟩
                    cases b2 with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h5; cases h5.1
                    | true =>
                        simp only [↓reduceIte] at h5
                        rcases ok_bind_elim h5 with ⟨_, _, h6⟩
                        simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h6; exact ⟨h6.2, h6.1.1⟩
            | BrIf _ _ _ _ _ =>
                rw [htm] at h4; dsimp only at h4
                split at h4
                · simp only [ok.injEq, Prod.mk.injEq] at h4; cases h4.1
                · split at h4
                  · simp only [ok.injEq, Prod.mk.injEq] at h4; cases h4.1
                  · rcases ok_bind_elim h4 with ⟨b2, _, h5⟩
                    cases b2 with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h5; cases h5.1
                    | true =>
                        simp +zetaHave only [↓reduceIte] at h5
                        rcases ok_bind_elim h5 with ⟨_, _, h6⟩
                        rcases ok_bind_elim h6 with ⟨o1, _, h7⟩
                        cases o1 with
                        | none => simp only [ok.injEq, Prod.mk.injEq] at h7; cases h7.1
                        | some _ =>
                            simp +zetaHave only at h7
                            rcases ok_bind_elim h7 with ⟨o2, _, h8⟩
                            cases o2 with
                            | none => simp only [ok.injEq, Prod.mk.injEq] at h8; cases h8.1
                            | some _ =>
                                rcases ok_bind_elim h8 with ⟨oc, _, h9⟩
                                cases oc with
                                | some p =>
                                    rcases p with ⟨_, _⟩
                                    simp +zetaHave only [uncurry_apply_pair] at h9
                                    split at h9 <;> (simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h9; exact ⟨h9.2, h9.1.1⟩)
                                | none =>
                                    dsimp only at h9
                                    split at h9
                                    · rcases ok_bind_elim h9 with ⟨b3, _, h10⟩
                                      cases b3 <;> (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h10; exact ⟨h10.2, h10.1.1⟩)
                                    · simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h9; exact ⟨h9.2, h9.1.1⟩
          rcases hA2Eq with ⟨rfl, rfl⟩
          have hMono2 := (sym_exec_instrs_at_mono m b.instrs.slice b.instrs.val.length 0#usize a1 a2 _ st true (by simp) hbi).1
          have hBpSpec := bind_block_sym_params_at_spec f b.params.slice hPLen b.params.val.length 0#usize a a1 v0.slice s3 v1.slice s4 (by simp) (by omega) hbp
          have hBiSpec := sym_exec_instrs_at_spec m b.instrs.slice b.instrs.val.length 0#usize a1 a2 _ st (by simp) hBound hEffB hbi
          unfold symExecBlock
          simp +zetaHave only []
          have hRep0 : u32sToNatList v0.slice.val = List.replicate (liftFunctionV2 f).valueTypes.length 0 := by
            show u32sToNatList v0.val = _; rw [hv0v]; simp [u32sToNatList, liftFunctionV2]
          have hRepF : v1.slice.val = List.replicate (liftFunctionV2 f).valueTypes.length false := by
            show v1.val = _; rw [hv1v]; simp [liftFunctionV2]
          have hBp' : bindBlockSymParams (liftFunctionV2 f) (liftArena a) (liftBlockV2 b).params 0
              (List.replicate (liftFunctionV2 f).valueTypes.length 0) (List.replicate (liftFunctionV2 f).valueTypes.length false) =
              some (liftArena a1, u32sToNatList s3.val, s4.val) := by
            rw [← hRep0, ← hRepF]; simpa [liftBlockV2] using hBpSpec
          rw [hBp']; dsimp only
          have hBi' : symExecInstrs (liftModuleV2 m) (liftArena a1) (liftBlockV2 b).instrs
              (u32sToNatList s3.val) s4.val [] =
              some (liftArena a2, u32sToNatList st.val_map.val, st.val_defined.val, st.effects.val.map liftSymEffect) := by
            exact hBiSpec
          rw [hBi']; dsimp only
          cases htm : b.term with
          | Jump target args =>
              rw [htm] at h4; simp +zetaHave only at h4; simp only [liftBlockV2, htm, liftTermV2]
              rcases ok_bind_elim h4 with ⟨o, ho, h5⟩
              cases o with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h5; cases h5.1
              | some v4 =>
                  simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h5; rcases h5 with ⟨⟨_, rfl⟩, _⟩
                  rcases map_sym_ids_at_spec st.val_map.slice st.val_defined.slice args.slice
                      args.val.length 0#usize (alloc.vec.Vec.new Std.U32) v4 (by simp) ho with ⟨tail, hmap, hEq⟩
                  have hnil : u32sToNatList (alloc.vec.Vec.new Std.U32).val = [] := rfl
                  rw [hnil, List.nil_append] at hEq
                  have hmap' : mapSymIds (u32sToNatList st.val_map.val) st.val_defined.val (u32sToNatList args.val) =
                      some (u32sToNatList v4.val) := by simpa [hEq] using hmap
                  rw [hmap']; rfl
          | Return val =>
              rw [htm] at h4; simp +zetaHave only at h4; simp only [liftBlockV2, htm, liftTermV2]
              have hvv : (UScalar.cast .Usize val).val = val.val := u32_cast_usize_val val
              split at h4
              · simp only [ok.injEq, Prod.mk.injEq] at h4; cases h4.1
              · split at h4
                · simp only [ok.injEq, Prod.mk.injEq] at h4; cases h4.1
                · rcases ok_bind_elim h4 with ⟨b2, hb2, h5⟩
                  have ⟨_, hgb2⟩ := vec_index_ok hb2; rw [hvv] at hgb2
                  cases b2 with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h5; cases h5.1
                  | true =>
                      simp only [↓reduceIte] at h5
                      rcases ok_bind_elim h5 with ⟨sv, hsv, h6⟩
                      simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h6; rcases h6 with ⟨⟨_, rfl⟩, _⟩
                      have ⟨_, hgsv⟩ := vec_index_ok hsv; rw [hvv] at hgsv
                      have hvmV : (u32sToNatList st.val_map.val)[val.val]? = some sv.val := by
                        simp [u32sToNatList, List.getElem?_map, hgsv]
                      rw [hvmV, hgb2]; rfl
          | BrIf cond tt ta et ea =>
              rw [htm] at h4; simp +zetaHave only at h4; simp only [liftBlockV2, htm, liftTermV2]
              have hcv : (UScalar.cast .Usize cond).val = cond.val := u32_cast_usize_val cond
              split at h4
              · simp only [ok.injEq, Prod.mk.injEq] at h4; cases h4.1
              · split at h4
                · simp only [ok.injEq, Prod.mk.injEq] at h4; cases h4.1
                · rcases ok_bind_elim h4 with ⟨b2, hb2, h5⟩
                  have ⟨_, hgb2⟩ := vec_index_ok hb2; rw [hcv] at hgb2
                  cases b2 with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h5; cases h5.1
                  | true =>
                      simp +zetaHave only [↓reduceIte] at h5
                      rcases ok_bind_elim h5 with ⟨sc, hsc, h6⟩
                      rcases ok_bind_elim h6 with ⟨oTa, hoTa, h7⟩
                      have ⟨_, hgsc⟩ := vec_index_ok hsc; rw [hcv] at hgsc
                      cases oTa with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at h7; cases h7.1
                      | some v4 =>
                          simp +zetaHave only at h7
                          rcases ok_bind_elim h7 with ⟨oEa, hoEa, h8⟩
                          cases oEa with
                          | none => simp only [ok.injEq, Prod.mk.injEq] at h8; cases h8.1
                          | some v5 =>
                              rcases ok_bind_elim h8 with ⟨oc, hoc, h9⟩
                              rcases map_sym_ids_at_spec st.val_map.slice st.val_defined.slice ta.slice
                                  ta.val.length 0#usize (alloc.vec.Vec.new Std.U32) v4 (by simp) hoTa with ⟨tTa, hmTa, hEqTa⟩
                              rcases map_sym_ids_at_spec st.val_map.slice st.val_defined.slice ea.slice
                                  ea.val.length 0#usize (alloc.vec.Vec.new Std.U32) v5 (by simp) hoEa with ⟨tEa, hmEa, hEqEa⟩
                              have hnil : u32sToNatList (alloc.vec.Vec.new Std.U32).val = [] := rfl
                              rw [hnil, List.nil_append] at hEqTa hEqEa
                              have hmTa' : mapSymIds (u32sToNatList st.val_map.val) st.val_defined.val (u32sToNatList ta.val) =
                                  some (u32sToNatList v4.val) := by simpa [hEqTa] using hmTa
                              have hmEa' : mapSymIds (u32sToNatList st.val_map.val) st.val_defined.val (u32sToNatList ea.val) =
                                  some (u32sToNatList v5.val) := by simpa [hEqEa] using hmEa
                              have hvmC : (u32sToNatList st.val_map.val)[cond.val]? = some sc.val := by
                                simp [u32sToNatList, List.getElem?_map, hgsc]
                              have hocEq := arena_get_const_spec a2 sc oc hoc
                              rw [hvmC, hgb2, hmTa', hmEa']; dsimp only; rw [← hocEq]
                              cases oc with
                              | some pc =>
                                  rcases pc with ⟨ct, cv⟩; dsimp only [liftOptConst] at h9 ⊢
                                  have hCnz : (cv != 0#u64) = (u64ToUInt64 cv != 0) := by
                                    cases hc : (cv == 0#u64) with
                                    | true => rw [beq_iff_eq.mp hc]; rfl
                                    | false =>
                                        have hne : cv ≠ 0#u64 := fun he => by rw [he] at hc; cases hc
                                        have hne' : u64ToUInt64 cv ≠ 0 := fun he => hne ((u64_eq_zero_iff cv).mpr he)
                                        simp [bne, beq_false_of_ne hne, beq_false_of_ne hne']
                                  simp +zetaHave only [uncurry_apply_pair] at h9
                                  rw [hCnz] at h9
                                  split at h9
                                  · rename_i hT; simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h9
                                    rcases h9 with ⟨⟨_, rfl⟩, _⟩; simp [hT, liftCanonTerm]
                                  · rename_i hF; simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h9
                                    rcases h9 with ⟨⟨_, rfl⟩, _⟩; simp [hF, liftCanonTerm]
                              | none =>
                                  dsimp only [liftOptConst] at h9 ⊢
                                  split at h9
                                  · rename_i htt
                                    rcases ok_bind_elim h9 with ⟨b3, hb3, h10⟩
                                    have hb3Eq := vec_u32_eq_spec v4.slice v5.slice b3 hb3
                                    simp only [vec_slice_val] at hb3Eq
                                    cases b3 with
                                    | true =>
                                        simp only [↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h10
                                        rcases h10 with ⟨⟨_, rfl⟩, _⟩
                                        simp [htt, ← hb3Eq, liftCanonTerm]
                                    | false =>
                                        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h10
                                        rcases h10 with ⟨⟨_, rfl⟩, _⟩
                                        simp [htt, ← hb3Eq, liftCanonTerm]
                                  · rename_i hntt
                                    simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h9
                                    rcases h9 with ⟨⟨_, rfl⟩, _⟩
                                    have hF : (tt.val == et.val) = false :=
                                      beq_false_of_ne (fun he => hntt (UScalar.eq_of_val_eq he))
                                    simp [hF, liftCanonTerm]

private theorem check_param_types_match_at_spec (f1 f2 : magnetite_ir_v2.FunctionV2)
    (p1 p2 : Slice Std.U32) :
    ∀ (n : Nat) (i : Std.Usize),
      p1.val.length - i.val = n →
      p1.val.length = p2.val.length →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.check_param_types_match_at f1 p1 f2 p2 i = ok true →
      ((u32sToNatList (p1.val.drop i.val)).zip (u32sToNatList (p2.val.drop i.val))).all (fun (a, b) =>
        match (liftFunctionV2 f1).valueTypes[a]?, (liftFunctionV2 f2).valueTypes[b]? with
        | some t1, some t2 => t1 == t2
        | _, _ => false) = true
  | 0, i, hn, _, _ => by
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, hn, hlen, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.check_param_types_match_at] at h
      have hlt1 : ¬(i ≥ Slice.len p1) := by show ¬((Slice.len p1).val ≤ i.val); rw [slice_len_val]; omega
      have hlt2 : ¬(i ≥ Slice.len p2) := by show ¬((Slice.len p2).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt1, hlt2, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i3, hi3, h1⟩; simp +zetaHave only [lift, bind_ok] at h1
      rcases ok_bind_elim h1 with ⟨i4, hi4, h2⟩
      have ⟨_, hgi3⟩ := slice_index_ok hi3
      have ⟨_, hgi4⟩ := slice_index_ok hi4
      have hav : (UScalar.cast .Usize i3).val = i3.val := u32_cast_usize_val i3
      have hbv : (UScalar.cast .Usize i4).val = i4.val := u32_cast_usize_val i4
      split at h2
      · simp only [ok.injEq] at h2; cases h2
      · split at h2
        · simp only [ok.injEq] at h2; cases h2
        · rcases ok_bind_elim h2 with ⟨it, hit, h3⟩
          rcases ok_bind_elim h3 with ⟨it1, hit1, h4⟩
          have ⟨_, hgit⟩ := vec_index_ok hit; rw [hav] at hgit
          have ⟨_, hgit1⟩ := vec_index_ok hit1; rw [hbv] at hgit1
          rw [intTy_ne_spec] at h4; simp only [bind_ok] at h4
          cases heq : (liftIntTy it == liftIntTy it1) with
          | false =>
              have hT : (liftIntTy it != liftIntTy it1) = true := by simp [bne, heq]
              simp only [hT, ↓reduceIte, ok.injEq] at h4; cases h4
          | true =>
              have hF : (liftIntTy it != liftIntTy it1) = false := by simp [bne, heq]
              simp only [hF, Bool.false_eq_true, ↓reduceIte] at h4
              rcases ok_bind_elim h4 with ⟨i7, hi7, hrec⟩
              have hi7v : i7.val = i.val + 1 := uscalar_add_ok hi7
              have hih := check_param_types_match_at_spec f1 f2 p1 p2 n i7 (by omega) hlen hrec
              rw [list_drop_cons hgi3, list_drop_cons hgi4]
              simp only [u32sToNatList, List.map_cons, List.zip_cons_cons, List.all_cons]
              have hvt1 : (liftFunctionV2 f1).valueTypes[i3.val]? = some (liftIntTy it) := by
                simp [liftFunctionV2, List.getElem?_map, hgit]
              have hvt2 : (liftFunctionV2 f2).valueTypes[i4.val]? = some (liftIntTy it1) := by
                simp [liftFunctionV2, List.getElem?_map, hgit1]
              rw [hvt1, hvt2]; dsimp only; rw [heq]; simpa [u32sToNatList, hi7v] using hih

private theorem validate_opt_block_pair_spec (origM optM : magnetite_ir_v2.ModuleV2)
    (origF optF : magnetite_ir_v2.FunctionV2) (origB optB : magnetite_ir_v2.BlockV2)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_opt_block_pair origM origF origB optM optF optB = ok true) :
    validateOptBlockPair (liftModuleV2 origM) (liftFunctionV2 origF) (liftBlockV2 origB)
      (liftModuleV2 optM) (liftFunctionV2 optF) (liftBlockV2 optB) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_opt_block_pair at h
  simp +zetaHave only [vec_deref_eq] at h
  split at h
  · simp only [ok.injEq] at h; cases h
  · rename_i hpEq
    have hpEq' : origB.params.val.length = optB.params.val.length := by
      have := uscalar_bne_false hpEq; simp at this; exact this
    split at h
    · simp only [ok.injEq] at h; cases h
    · rename_i hpSmall
      have hpSmall' : origB.params.val.length < 4294967295 := by
        have : ¬(4294967295 ≤ (alloc.vec.Vec.len origB.params).val) := hpSmall
        simp at this; omega
      rcases ok_bind_elim h with ⟨bp, hbp, h1⟩
      cases bp with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1
      | true =>
          simp only [↓reduceIte] at h1
          rcases ok_bind_elim h1 with ⟨⟨o, arena⟩, hOrig, h2⟩
          simp only [uncurry_apply_pair] at h2
          cases o with
          | none => simp only [ok.injEq, Bool.false_eq_true] at h2
          | some pOrig =>
              rcases pOrig with ⟨origEff, origTerm⟩
              simp only [uncurry_apply_pair] at h2
              rcases ok_bind_elim h2 with ⟨⟨o1, arena1⟩, hOpt, h3⟩
              simp only [uncurry_apply_pair] at h3
              cases o1 with
              | none => simp only [ok.injEq, Bool.false_eq_true] at h3
              | some pOpt =>
                  rcases pOpt with ⟨optEff, optTerm⟩
                  simp +zetaHave only [uncurry_apply_pair] at h3
                  split at h3
                  · rename_i hArB
                    have hArB' : arena1.nodes.val.length < 2 ^ 32 := by
                      have : (alloc.vec.Vec.len arena1.nodes).val < 4294967295 := hArB
                      simp at this; omega
                    split at h3
                    · rename_i hEffB
                      have hEffB' : origEff.val.length < 2 ^ 32 := by
                        have : (alloc.vec.Vec.len origEff).val < 4294967295 := hEffB
                        simp at this; omega
                      rcases ok_bind_elim h3 with ⟨b1, hb1, h4⟩
                      cases b1 with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h4
                      | true =>
                          simp only [↓reduceIte] at h4
                          have hEffEq := sym_effects_eq_spec origEff.slice optEff.slice true hb1
                          simp only [vec_slice_val] at hEffEq
                          have hTermEq := canon_term_eq_spec origTerm optTerm true h4
                          have hOptEffLen : optEff.val.length = origEff.val.length := by
                            have := congrArg List.length (beq_iff_eq.mp hEffEq.symm); simpa using this.symm
                          have hArMono := sym_exec_block_mono optM optF optB arena arena1 (some (optEff, optTerm)) hOpt
                          have hOrigSpec := sym_exec_block_spec origM origF origB
                            { nodes := alloc.vec.Vec.new _ } arena origEff origTerm
                            (by omega) (by omega) hEffB' hOrig
                          have hOptSpec := sym_exec_block_spec optM optF optB
                            arena arena1 optEff optTerm
                            (by omega) hArB' (by omega) hOpt
                          have hPm : paramTypesMatch (liftFunctionV2 origF) (liftBlockV2 origB).params
                              (liftFunctionV2 optF) (liftBlockV2 optB).params = true := by
                            unfold paramTypesMatch
                            have hPt := check_param_types_match_at_spec origF optF origB.params.slice optB.params.slice
                              origB.params.val.length 0#usize (by simp) hpEq' hbp
                            simp only [liftBlockV2, u32sToNatList, List.length_map, hpEq', beq_self_eq_true, Bool.true_and]
                            simp only [u32sToNatList] at hPt
                            exact hPt
                          unfold validateOptBlockPair
                          rw [hPm]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          have hNilA : liftArena { nodes := alloc.vec.Vec.new magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode } = [] := rfl
                          rw [hNilA] at hOrigSpec
                          rw [hOrigSpec]; dsimp only; rw [hOptSpec]; dsimp only
                          exact Bool.and_eq_true_iff.mpr ⟨hEffEq.symm, hTermEq.symm⟩
                    · simp only [ok.injEq] at h3; cases h3
                  · simp only [ok.injEq] at h3; cases h3

private theorem validate_opt_blocks_at_spec (origM optM : magnetite_ir_v2.ModuleV2)
    (origF optF : magnetite_ir_v2.FunctionV2) :
    ∀ (n : Nat) (bi : Std.Usize),
      origF.blocks.val.length - bi.val = n →
      origF.blocks.val.length = optF.blocks.val.length →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_opt_blocks_at origM origF optM optF bi = ok true →
      (((origF.blocks.val.drop bi.val).map liftBlockV2).zip
       ((optF.blocks.val.drop bi.val).map liftBlockV2)).all (fun (origB, optB) =>
        validateOptBlockPair (liftModuleV2 origM) (liftFunctionV2 origF) origB
          (liftModuleV2 optM) (liftFunctionV2 optF) optB) = true
  | 0, bi, hn, _, _ => by
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, bi, hn, hlen, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_opt_blocks_at] at h
      have hlt1 : ¬(bi ≥ alloc.vec.Vec.len origF.blocks) := by show ¬((alloc.vec.Vec.len origF.blocks).val ≤ bi.val); simp; omega
      have hlt2 : ¬(bi ≥ alloc.vec.Vec.len optF.blocks) := by show ¬((alloc.vec.Vec.len optF.blocks).val ≤ bi.val); simp; omega
      simp only [hlt1, hlt2, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨bv, hbv, h1⟩
      rcases ok_bind_elim h1 with ⟨bv1, hbv1, h2⟩
      rcases ok_bind_elim h2 with ⟨b, hb, h3⟩
      have ⟨_, hgbv⟩ := vec_index_ok hbv
      have ⟨_, hgbv1⟩ := vec_index_ok hbv1
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h3
      | true =>
          simp only [↓reduceIte] at h3
          rcases ok_bind_elim h3 with ⟨i2, hi2, hrec⟩
          have hi2v : i2.val = bi.val + 1 := uscalar_add_ok hi2
          have hPair := validate_opt_block_pair_spec origM optM origF optF bv bv1 hb
          have hih := validate_opt_blocks_at_spec origM optM origF optF n i2 (by omega) hlen hrec
          rw [list_drop_cons hgbv, list_drop_cons hgbv1]
          simp only [List.map_cons, List.zip_cons_cons, List.all_cons, hPair, Bool.true_and]
          rwa [hi2v] at hih

private theorem validate_opt_funcs_at_spec (origM optM : magnetite_ir_v2.ModuleV2) :
    ∀ (n : Nat) (fi : Std.Usize),
      origM.functions.val.length - fi.val = n →
      origM.functions.val.length = optM.functions.val.length →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_opt_funcs_at origM optM fi = ok true →
      (((origM.functions.val.drop fi.val).map liftFunctionV2).zip
       ((optM.functions.val.drop fi.val).map liftFunctionV2)).all (fun (origF, optF) =>
        origF.paramCount == optF.paramCount &&
        origF.retTy == optF.retTy &&
        origF.blocks.length == optF.blocks.length &&
        (origF.blocks.zip optF.blocks).all (fun (origB, optB) =>
          validateOptBlockPair (liftModuleV2 origM) origF origB (liftModuleV2 optM) optF optB)) = true
  | 0, fi, hn, _, _ => by
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, fi, hn, hlen, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_opt_funcs_at] at h
      have hlt1 : ¬(fi ≥ alloc.vec.Vec.len origM.functions) := by show ¬((alloc.vec.Vec.len origM.functions).val ≤ fi.val); simp; omega
      have hlt2 : ¬(fi ≥ alloc.vec.Vec.len optM.functions) := by show ¬((alloc.vec.Vec.len optM.functions).val ≤ fi.val); simp; omega
      simp only [hlt1, hlt2, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨origF, horigF, h1⟩
      rcases ok_bind_elim h1 with ⟨optF, hoptF, h2⟩
      have ⟨_, hgf1⟩ := vec_index_ok horigF
      have ⟨_, hgf2⟩ := vec_index_ok hoptF
      split at h2
      · simp only [ok.injEq] at h2; cases h2
      · rename_i hpcEq
        have hpcEq' : origF.param_count.val = optF.param_count.val := uscalar_bne_false hpcEq
        rw [intTy_ne_spec] at h2; simp only [bind_ok] at h2
        cases hrt : (liftIntTy origF.ret_ty == liftIntTy optF.ret_ty) with
        | false =>
            have hT : (liftIntTy origF.ret_ty != liftIntTy optF.ret_ty) = true := by simp [bne, hrt]
            simp only [hT, ↓reduceIte, ok.injEq] at h2; cases h2
        | true =>
            have hF : (liftIntTy origF.ret_ty != liftIntTy optF.ret_ty) = false := by simp [bne, hrt]
            simp only [hF, Bool.false_eq_true, ↓reduceIte] at h2
            split at h2
            · simp only [ok.injEq] at h2; cases h2
            · rename_i hblEq
              have hblEq' : origF.blocks.val.length = optF.blocks.val.length := by
                have := uscalar_bne_false hblEq; simp at this; exact this
              rcases ok_bind_elim h2 with ⟨b1, hb1, h3⟩
              cases b1 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h3
              | true =>
                  simp only [↓reduceIte] at h3
                  rcases ok_bind_elim h3 with ⟨i4, hi4, hrec⟩
                  have hi4v : i4.val = fi.val + 1 := uscalar_add_ok hi4
                  have hBlks := validate_opt_blocks_at_spec origM optM origF optF origF.blocks.val.length 0#usize (by simp) hblEq' hb1
                  have hih := validate_opt_funcs_at_spec origM optM n i4 (by omega) hlen hrec
                  rw [list_drop_cons hgf1, list_drop_cons hgf2]
                  simp only [List.map_cons, List.zip_cons_cons, List.all_cons]
                  have hF1 : (liftFunctionV2 origF).paramCount = origF.param_count.val := rfl
                  have hF2 : (liftFunctionV2 optF).paramCount = optF.param_count.val := rfl
                  have hR1 : (liftFunctionV2 origF).retTy = liftIntTy origF.ret_ty := rfl
                  have hR2 : (liftFunctionV2 optF).retTy = liftIntTy optF.ret_ty := rfl
                  have hB1 : (liftFunctionV2 origF).blocks = origF.blocks.val.map liftBlockV2 := rfl
                  have hB2 : (liftFunctionV2 optF).blocks = optF.blocks.val.map liftBlockV2 := rfl
                  simp only [hF1, hF2, hR1, hR2, hB1, hB2, List.length_map, hpcEq', hrt, hblEq',
                    beq_self_eq_true, Bool.true_and]
                  have hBlks' : ((origF.blocks.val.map liftBlockV2).zip (optF.blocks.val.map liftBlockV2)).all
                      (fun (origB, optB) => validateOptBlockPair (liftModuleV2 origM) (liftFunctionV2 origF) origB
                        (liftModuleV2 optM) (liftFunctionV2 optF) optB) = true := by
                    simpa using hBlks
                  rw [hBlks', Bool.true_and]
                  rwa [hi4v] at hih

/--
  **Gate 1 Aeneas Implementation Refinement Theorem (`validate_ir_opt_refines`).**

  Whenever the Charon+Aeneas-extracted Rust validator `magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_ir_opt`
  returns `ok true` on `(orig, opt)`, the Lean 4 specification `validateIrOpt` holds on
  `(liftModuleV2 orig, liftModuleV2 opt)`.
-/
theorem validate_ir_opt_refines (orig opt : magnetite_ir_v2.ModuleV2)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_ir_opt orig opt = ok true) :
    validateIrOpt (liftModuleV2 orig) (liftModuleV2 opt) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_ir_opt at h
  rcases ok_bind_elim h with ⟨b, hb, h1⟩
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1
  | true =>
      simp only [↓reduceIte] at h1
      rcases ok_bind_elim h1 with ⟨b1, hb1, h2⟩
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h2
      | true =>
          simp only [↓reduceIte] at h2
          split at h2
          · simp only [ok.injEq] at h2; cases h2
          · rename_i hmsEq
            have hmsEq' : orig.mem_size.val = opt.mem_size.val := uscalar_bne_false hmsEq
            split at h2
            · simp only [ok.injEq] at h2; cases h2
            · rename_i hefEq
              have hefEq' : orig.entry_func.val = opt.entry_func.val := uscalar_bne_false hefEq
              split at h2
              · simp only [ok.injEq] at h2; cases h2
              · rename_i hfnEq
                have hfnEq' : orig.functions.val.length = opt.functions.val.length := by
                  have := uscalar_bne_false hfnEq; simp at this; exact this
                have hVorig := validate_v2_module_spec orig true hb
                have hVopt := validate_v2_module_spec opt true hb1
                have hFuncs := validate_opt_funcs_at_spec orig opt orig.functions.val.length 0#usize (by simp) hfnEq' h2
                unfold validateIrOpt
                rw [← hVorig, ← hVopt]
                have hm1 : (liftModuleV2 orig).memSize = orig.mem_size.val := rfl
                have hm2 : (liftModuleV2 opt).memSize = opt.mem_size.val := rfl
                have he1 : (liftModuleV2 orig).entryFunc = orig.entry_func.val := rfl
                have he2 : (liftModuleV2 opt).entryFunc = opt.entry_func.val := rfl
                have hf1 : (liftModuleV2 orig).functions = orig.functions.val.map liftFunctionV2 := rfl
                have hf2 : (liftModuleV2 opt).functions = opt.functions.val.map liftFunctionV2 := rfl
                simp only [hm1, hm2, he1, he2, hf1, hf2, List.length_map, hmsEq', hefEq', hfnEq',
                  beq_self_eq_true, Bool.true_and]
                simpa using hFuncs

end Magnetite.Proofs.V2IrOptRefinement
