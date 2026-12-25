import Aeneas
import Magnetite.Extracted.MagnetiteV2Core
import Magnetite.MiniIRv2.Spec
import Magnetite.MiniIRv2.OptValidatorSpec
import Magnetite.Proofs.V2EvalRefinement

/-!
# Gate 1 Aeneas Refinement (`magnetite_v2_validator::ir_opt`)

Connects the Charon+Aeneas-extracted Rust IR optimizer validator and branch-provenance
extractor in `Magnetite.Extracted.MagnetiteV2Core` directly to the pure Lean 4
specifications in `Magnetite.MiniIRv2.OptValidator`:

- `validate_ir_opt_refines`:
  `magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_ir_opt orig opt cert = ok true →`
  `  validateIrOpt (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert) = true`
- `extract_ir_branch_provenance_refines`:
  `magnetite_ir_v2.magnetite_v2_validator.ir_opt.extract_ir_branch_provenance orig opt cert = ok (some prov) →`
  `  extractIrBranchProvenance (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert) =`
  `    some (prov.val.map liftIrBranchProvenance)`

Both theorems are unconditional (zero extra bounds hypotheses — monotonicity of the
symbolic arena and effect log propagates the Rust `< 0xFFFF_FFFF` guards backward to
every `as u32` cast).
-/

namespace Magnetite.Proofs.V2IrOptRefinement

open Aeneas Aeneas.Std Result ControlFlow
open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.Proofs.V2EvalRefinement

/-! ## 1. AST Bridges for Gate 1 Symbolic, Witness, and Provenance Types -/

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
  | .Trap => .trap

def liftSymBinPlan : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan → SymBinPlan
  | .Existing id => .existing id.val
  | .Const ty val => .const (liftIntTy ty) (u64ToUInt64 val)
  | .ReassocConst op ty base c => .reassocConst (liftBinOpV2 op) (liftIntTy ty) base.val (u64ToUInt64 c)
  | .Node op ty l r => .node (liftBinOpV2 op) (liftIntTy ty) l.val r.val

def liftSymCastPlan : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymCastPlan → SymCastPlan
  | .Existing id => .existing id.val
  | .Const ty val => .const (liftIntTy ty) (u64ToUInt64 val)
  | .Node op sty dty s => .node (liftCastOp op) (liftIntTy sty) (liftIntTy dty) s.val

def liftOptBlockRule : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptBlockRule → OptBlockRule
  | .Dead => .dead
  | .FoldedTrampoline => .foldedTrampoline
  | .Live ob h1 h2 => .live ob.val (u32sToNatList h1.val) (u32sToNatList h2.val)

def liftOptFuncCert (fc : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptFuncCert) : OptFuncCert :=
  { blocks := fc.blocks.val.map liftOptBlockRule }

def liftOptCert (c : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert) : OptCert :=
  { funcs := c.funcs.val.map liftOptFuncCert }

def liftIrBranchOutcome : magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrBranchOutcome → IrBranchOutcome
  | .Surviving ob => .surviving ob.val
  | .ConstantFolded taken => .constantFolded taken
  | .SameTargetFolded => .sameTargetFolded
  | .JumpThreaded => .jumpThreaded
  | .DeadBlock => .deadBlock

def liftIrBranchProvenance (p : magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrBranchProvenance) : IrBranchProvenance :=
  { funcIdx := p.func_idx.val, origBlock := p.orig_block.val, outcome := liftIrBranchOutcome p.outcome }

def liftArena (a : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena) : List SymNode :=
  a.nodes.val.map liftSymNode

def liftOptConst : Option (magnetite_ir_v2.IntTy × Std.U64) → Option (IntTy × UInt64)
  | none => none
  | some (ty, v) => some (liftIntTy ty, u64ToUInt64 v)

/-! ## 2. Equality, Empty, & Lookup Helpers -/

private theorem ok_eq_elim {α : Type*} {a b : α} (h : ok a = ok b) : a = b := by
  simpa [ok.injEq] using h

private theorem vec_is_empty_spec {α : Type} (v : alloc.vec.Vec α) :
    alloc.vec.Vec.is_empty v = ok v.val.isEmpty := by
  unfold alloc.vec.Vec.is_empty
  have hl : v.length = v.val.length := rfl
  rw [hl]
  cases h : v.val with
  | nil => simp
  | cons _ _ => simp

private theorem slice_is_empty_spec {α : Type} (s : Slice α) :
    core.slice.Slice.is_empty s = ok s.val.isEmpty := by
  unfold core.slice.Slice.is_empty
  have hl : s.length = s.val.length := rfl
  rw [hl]
  cases h : s.val with
  | nil => simp
  | cons _ _ => simp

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

/-! ## 3. Arena Monotonicity, Interning, & Lookup Refinement -/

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

private theorem find_sym_node_at_none_of_ne (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (target : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (hNe : ∀ sn ∈ nodes.val, liftSymNode sn ≠ liftSymNode target) :
    ∀ (n : Nat) (i : Std.Usize) (res : Option Std.U32),
      nodes.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.find_sym_node_at nodes target i = ok res →
      res = none
  | 0, i, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.find_sym_node_at] at h
      have hge : i ≥ Slice.len nodes := by show (Slice.len nodes).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; exact h.symm
  | n + 1, i, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.find_sym_node_at] at h
      have hlt : ¬(i ≥ Slice.len nodes) := by show ¬((Slice.len nodes).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨sn, hsn, h1⟩
      have ⟨_, hgsn⟩ := slice_index_ok hsn
      rw [sym_node_eq_spec] at h1; simp only [bind_ok] at h1
      have hMem : sn ∈ nodes.val := List.mem_of_getElem? hgsn
      have hF : (liftSymNode sn == liftSymNode target) = false := beq_false_of_ne (hNe sn hMem)
      simp only [hF, Bool.false_eq_true, ↓reduceIte] at h1
      rcases ok_bind_elim h1 with ⟨i2, hi2, hrec⟩
      have hi2v : i2.val = i.val + 1 := uscalar_add_ok hi2
      exact find_sym_node_at_none_of_ne nodes target hNe n i2 res (by omega) hrec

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

private theorem arena_intern_fresh {a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena}
    {nd : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode} {idx : Std.U32}
    (hNe : ∀ sn ∈ a.nodes.val, liftSymNode sn ≠ liftSymNode nd)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_intern a nd = ok (idx, a')) :
    a'.nodes.val = a.nodes.val ++ [nd] := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_intern at h
  simp only [vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨o, ho, h1⟩
  have hNone := find_sym_node_at_none_of_ne a.nodes.slice nd (by simpa using hNe) a.nodes.val.length 0#usize o (by simp) ho
  subst hNone
  simp only [lift, bind_ok] at h1
  rcases ok_bind_elim h1 with ⟨v, hv, h2⟩
  simp only [ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨_, rfl⟩
  exact vec_push_ok hv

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

private theorem get_sym_node_spec (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (id : Std.U32) (res : Option magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.get_sym_node nodes id = ok res) :
    res.map liftSymNode = (nodes.val.map liftSymNode)[id.val]? := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.get_sym_node at h
  simp only [lift, bind_ok] at h
  have hidv : (UScalar.cast .Usize id).val = id.val := u32_cast_usize_val id
  have hln := slice_len_val nodes
  split at h
  · rcases ok_bind_elim h with ⟨sn, hsn, h1⟩
    simp only [ok.injEq] at h1; subst h1
    have ⟨_, hgsn⟩ := slice_index_ok hsn; rw [hidv] at hgsn
    simp [List.getElem?_map, hgsn]
  · rename_i hge
    simp only [ok.injEq] at h; subst h
    have hge' : nodes.val.length ≤ id.val := by
      have : ¬((UScalar.cast .Usize id).val < (Slice.len nodes).val) := hge; omega
    rw [List.getElem?_eq_none (by simpa using hge')]; rfl

private theorem get_sym_const_spec (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (id : Std.U32) (res : Option (magnetite_ir_v2.IntTy × Std.U64))
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.get_sym_const nodes id = ok res) :
    liftOptConst res = arenaGetConst (nodes.val.map liftSymNode) id.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.get_sym_const at h
  rcases ok_bind_elim h with ⟨o, ho, h1⟩
  have hoEq := get_sym_node_spec nodes id o ho
  unfold arenaGetConst; rw [← hoEq]
  cases o with
  | none => simp only [ok.injEq] at h1; subst h1; rfl
  | some sn =>
      cases sn <;> (simp only [ok.injEq] at h1; subst h1; rfl)

private theorem arena_get_const_spec (a : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena) (id : Std.U32)
    (res : Option (magnetite_ir_v2.IntTy × Std.U64))
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_get_const a id = ok res) :
    liftOptConst res = arenaGetConst (liftArena a) id.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.arena_get_const at h
  simp only [vec_deref_eq] at h
  exact get_sym_const_spec a.nodes.slice id res h

private theorem is_comm_binop_spec (op : magnetite_ir_v2.BinOpV2) :
    magnetite_ir_v2.magnetite_v2_validator.ir_opt.is_comm_binop op = ok (isCommBinOp (liftBinOpV2 op)) := by
  cases op <;> rfl

private theorem canonicalize_cmp_op_spec (op : magnetite_ir_v2.BinOpV2) (l r : Std.U32) :
    ∃ op' l' r',
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.canonicalize_cmp_op op l r = ok (op', l', r') ∧
      (liftBinOpV2 op', l'.val, r'.val) = canonicalizeCmpOp (liftBinOpV2 op) l.val r.val := by
  cases op <;> exact ⟨_, _, _, rfl, rfl⟩

private theorem should_swap_comm_spec (op : magnetite_ir_v2.BinOpV2) (lc rc : Bool) (l r : Std.U32) :
    magnetite_ir_v2.magnetite_v2_validator.ir_opt.should_swap_comm op lc rc l r =
      ok (shouldSwapComm (liftBinOpV2 op) lc rc l.val r.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.should_swap_comm shouldSwapComm
  rw [is_comm_binop_spec]; simp only [bind_ok]
  cases isCommBinOp (liftBinOpV2 op) <;> cases rc <;> cases lc <;> rfl

/-! ## 4. Algebraic Simplification, `plan_sym_binary`, and `plan_sym_cast` Refinement -/

private theorem u64_eq_zero_iff (x : Std.U64) : (x = 0#u64) ↔ (u64ToUInt64 x = 0) :=
  ⟨fun h => by rw [h]; rfl, fun h => u64ToUInt64_inj.mp (h.trans (u64ToUInt64_of_bv 0#u64 0 rfl).symm)⟩

private theorem u32_eq_zero_iff (x : Std.U32) : (x = 0#u32) ↔ (u32ToUInt32 x = 0) :=
  ⟨fun h => by rw [h]; rfl, fun h => u32ToUInt32_inj.mp (h.trans (u32ToUInt32_of_bv 0#u32 0 rfl).symm)⟩

private theorem try_reassoc_right_const_spec
    (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (op : magnetite_ir_v2.BinOpV2) (op_ty : magnetite_ir_v2.IntTy)
    (nl : Std.U32) (c2 : Std.U64)
    (res : Option magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_reassoc_right_const nodes op op_ty nl c2 = ok res) :
    res.map liftSymBinPlan =
      tryReassocRightConst (nodes.val.map liftSymNode) (liftBinOpV2 op) (liftIntTy op_ty) nl.val (u64ToUInt64 c2) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_reassoc_right_const at h
  unfold tryReassocRightConst
  rcases intTy_mask_spec op_ty with ⟨allOnes, hAllOnes, hAllOnesEq⟩
  rw [hAllOnes] at h; simp only [bind_ok] at h
  rcases ok_bind_elim h with ⟨o, ho, h1⟩
  have hoEq := get_sym_node_spec nodes nl o ho
  rw [← hoEq]
  cases o with
  | none => simp only [ok.injEq] at h1; subst h1; rfl
  | some sn =>
      cases sn with
      | Const _ _ | Param _ _ | EffectVal _ _ | Cast _ _ _ _ =>
          simp only [ok.injEq] at h1; subst h1; rfl
      | Binary inner_op inner_ty x y =>
          dsimp only [Option.map_some, liftSymNode] at h1 ⊢
          rw [intTy_ne_spec] at h1; simp only [bind_ok] at h1
          cases hty : (liftIntTy inner_ty != liftIntTy op_ty) with
          | true =>
              simp only [hty, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl
          | false =>
              simp only [hty, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              rcases ok_bind_elim h1 with ⟨o1, ho1, h2⟩
              have ho1Eq := get_sym_const_spec nodes y o1 ho1
              rw [← ho1Eq]
              cases o1 with
              | none => simp only [ok.injEq] at h2; subst h2; rfl
              | some p =>
                  rcases p with ⟨_, raw⟩
                  simp only [liftOptConst, uncurry_apply_pair] at h2 ⊢
                  rcases mask_val_spec op_ty raw with ⟨c1, hc1, hc1Eq⟩
                  rw [hc1] at h2; simp only [bind_ok] at h2
                  have h2' := h2
                  have h0u64 : u64ToUInt64 0#u64 = 0 := u64ToUInt64_of_bv _ _ rfl
                  cases op with
                  | Add =>
                      cases inner_op with
                      | Add =>
                          rcases ok_bind_elim h2' with ⟨ev, hev, h3⟩
                          rcases mask_val_spec op_ty ev with ⟨comb, hcomb, hcombEq⟩
                          rw [hcomb] at h3; simp only [bind_ok] at h3
                          have hevEq := eval_binop_v2_spec .Add op_ty c1 c2 ev hev
                          have hc0 : (comb = 0#u64) ↔ (u64ToUInt64 comb = 0) := u64_eq_zero_iff comb
                          have hval : maskVal (liftIntTy op_ty) (evalBinOpV2 .add (liftIntTy op_ty) (maskVal (liftIntTy op_ty) (u64ToUInt64 raw)) (u64ToUInt64 c2)) = u64ToUInt64 comb := by
                            rw [hcombEq, hevEq, hc1Eq]; rfl
                          split at h3
                          · rename_i hz; simp only [ok.injEq] at h3; subst h3
                            simp only [liftBinOpV2, hval, hc0.mp hz, beq_self_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan]
                          · rename_i hnz; simp only [ok.injEq] at h3; subst h3
                            have hF : (u64ToUInt64 comb == 0) = false := beq_false_of_ne (fun e => hnz (hc0.mpr e))
                            simp only [liftBinOpV2, hval, hF, Bool.false_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan]
                      | Sub =>
                          rcases ok_bind_elim h2' with ⟨ev, hev, h3⟩
                          rcases mask_val_spec op_ty ev with ⟨diff, hdiff, hdiffEq⟩
                          rw [hdiff] at h3; simp only [bind_ok] at h3
                          have hevEq := eval_binop_v2_spec .Sub op_ty c2 c1 ev hev
                          have hc0 : (diff = 0#u64) ↔ (u64ToUInt64 diff = 0) := u64_eq_zero_iff diff
                          have hval : maskVal (liftIntTy op_ty) (evalBinOpV2 .sub (liftIntTy op_ty) (u64ToUInt64 c2) (maskVal (liftIntTy op_ty) (u64ToUInt64 raw))) = u64ToUInt64 diff := by
                            rw [hdiffEq, hevEq, hc1Eq]; rfl
                          split at h3
                          · rename_i hz; simp only [ok.injEq] at h3; subst h3
                            simp only [liftBinOpV2, hval, hc0.mp hz, beq_self_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan]
                          · rename_i hnz; simp only [ok.injEq] at h3; subst h3
                            have hF : (u64ToUInt64 diff == 0) = false := beq_false_of_ne (fun e => hnz (hc0.mpr e))
                            simp only [liftBinOpV2, hval, hF, Bool.false_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan]
                      | _ => simp only [ok.injEq] at h2'; subst h2'; rfl
                  | Sub =>
                      cases inner_op with
                      | Add =>
                          rcases ok_bind_elim h2' with ⟨ev, hev, h3⟩
                          rcases mask_val_spec op_ty ev with ⟨diff, hdiff, hdiffEq⟩
                          rw [hdiff] at h3; simp only [bind_ok] at h3
                          have hevEq := eval_binop_v2_spec .Sub op_ty c1 c2 ev hev
                          have hc0 : (diff = 0#u64) ↔ (u64ToUInt64 diff = 0) := u64_eq_zero_iff diff
                          have hval : maskVal (liftIntTy op_ty) (evalBinOpV2 .sub (liftIntTy op_ty) (maskVal (liftIntTy op_ty) (u64ToUInt64 raw)) (u64ToUInt64 c2)) = u64ToUInt64 diff := by
                            rw [hdiffEq, hevEq, hc1Eq]; rfl
                          split at h3
                          · rename_i hz; simp only [ok.injEq] at h3; subst h3
                            simp only [liftBinOpV2, hval, hc0.mp hz, beq_self_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan]
                          · rename_i hnz; simp only [ok.injEq] at h3; subst h3
                            have hF : (u64ToUInt64 diff == 0) = false := beq_false_of_ne (fun e => hnz (hc0.mpr e))
                            simp only [liftBinOpV2, hval, hF, Bool.false_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan]
                      | Sub =>
                          rcases ok_bind_elim h2' with ⟨ev, hev, h3⟩
                          rcases mask_val_spec op_ty ev with ⟨sum, hsum, hsumEq⟩
                          rw [hsum] at h3; simp only [bind_ok] at h3
                          have hevEq := eval_binop_v2_spec .Add op_ty c1 c2 ev hev
                          have hc0 : (sum = 0#u64) ↔ (u64ToUInt64 sum = 0) := u64_eq_zero_iff sum
                          have hval : maskVal (liftIntTy op_ty) (evalBinOpV2 .add (liftIntTy op_ty) (maskVal (liftIntTy op_ty) (u64ToUInt64 raw)) (u64ToUInt64 c2)) = u64ToUInt64 sum := by
                            rw [hsumEq, hevEq, hc1Eq]; rfl
                          split at h3
                          · rename_i hz; simp only [ok.injEq] at h3; subst h3
                            simp only [liftBinOpV2, hval, hc0.mp hz, beq_self_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan]
                          · rename_i hnz; simp only [ok.injEq] at h3; subst h3
                            have hF : (u64ToUInt64 sum == 0) = false := beq_false_of_ne (fun e => hnz (hc0.mpr e))
                            simp only [liftBinOpV2, hval, hF, Bool.false_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan]
                      | _ => simp only [ok.injEq] at h2'; subst h2'; rfl
                  | And =>
                      cases inner_op with
                      | And =>
                          rcases ok_bind_elim h2' with ⟨ev, hev, h3⟩
                          rcases mask_val_spec op_ty ev with ⟨comb, hcomb, hcombEq⟩
                          rw [hcomb] at h3; simp only [bind_ok] at h3
                          have hevEq := eval_binop_v2_spec .And op_ty c1 c2 ev hev
                          have hc0 : (comb = 0#u64) ↔ (u64ToUInt64 comb = 0) := u64_eq_zero_iff comb
                          have hcM : (comb = allOnes) ↔ (u64ToUInt64 comb = (liftIntTy op_ty).mask) := by
                            rw [← u64ToUInt64_inj, hAllOnesEq]
                          have hval : maskVal (liftIntTy op_ty) (evalBinOpV2 .and (liftIntTy op_ty) (maskVal (liftIntTy op_ty) (u64ToUInt64 raw)) (u64ToUInt64 c2)) = u64ToUInt64 comb := by
                            rw [hcombEq, hevEq, hc1Eq]; rfl
                          split at h3
                          · rename_i hz; simp only [ok.injEq] at h3; subst h3
                            simp only [liftBinOpV2, hval, hc0.mp hz, beq_self_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan, h0u64]
                          · rename_i hnz
                            have hF0 : (u64ToUInt64 comb == 0) = false := beq_false_of_ne (fun e => hnz (hc0.mpr e))
                            split at h3
                            · rename_i hm; simp only [ok.injEq] at h3; subst h3
                              simp only [liftBinOpV2, hval, hF0, Bool.false_eq_true, ↓reduceIte]
                              simp only [hcM.mp hm, beq_self_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan]
                            · rename_i hnm; simp only [ok.injEq] at h3; subst h3
                              have hFM : (u64ToUInt64 comb == (liftIntTy op_ty).mask) = false := beq_false_of_ne (fun e => hnm (hcM.mpr e))
                              simp only [liftBinOpV2, hval, hF0, hFM, Bool.false_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan]
                      | _ => simp only [ok.injEq] at h2'; subst h2'; rfl
                  | Or =>
                      cases inner_op with
                      | Or =>
                          rcases ok_bind_elim h2' with ⟨ev, hev, h3⟩
                          rcases mask_val_spec op_ty ev with ⟨comb, hcomb, hcombEq⟩
                          rw [hcomb] at h3; simp only [bind_ok] at h3
                          have hevEq := eval_binop_v2_spec .Or op_ty c1 c2 ev hev
                          have hc0 : (comb = 0#u64) ↔ (u64ToUInt64 comb = 0) := u64_eq_zero_iff comb
                          have hcM : (comb = allOnes) ↔ (u64ToUInt64 comb = (liftIntTy op_ty).mask) := by
                            rw [← u64ToUInt64_inj, hAllOnesEq]
                          have hval : maskVal (liftIntTy op_ty) (evalBinOpV2 .or (liftIntTy op_ty) (maskVal (liftIntTy op_ty) (u64ToUInt64 raw)) (u64ToUInt64 c2)) = u64ToUInt64 comb := by
                            rw [hcombEq, hevEq, hc1Eq]; rfl
                          split at h3
                          · rename_i hz; simp only [ok.injEq] at h3; subst h3
                            simp only [liftBinOpV2, hval, hc0.mp hz, beq_self_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan]
                          · rename_i hnz
                            have hF0 : (u64ToUInt64 comb == 0) = false := beq_false_of_ne (fun e => hnz (hc0.mpr e))
                            split at h3
                            · rename_i hm; simp only [ok.injEq] at h3; subst h3
                              simp only [liftBinOpV2, hval, hF0, Bool.false_eq_true, ↓reduceIte]
                              simp only [hcM.mp hm, beq_self_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan, hAllOnesEq]
                            · rename_i hnm; simp only [ok.injEq] at h3; subst h3
                              have hFM : (u64ToUInt64 comb == (liftIntTy op_ty).mask) = false := beq_false_of_ne (fun e => hnm (hcM.mpr e))
                              simp only [liftBinOpV2, hval, hF0, hFM, Bool.false_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan]
                      | _ => simp only [ok.injEq] at h2'; subst h2'; rfl
                  | Xor =>
                      cases inner_op with
                      | Xor =>
                          rcases ok_bind_elim h2' with ⟨ev, hev, h3⟩
                          rcases mask_val_spec op_ty ev with ⟨comb, hcomb, hcombEq⟩
                          rw [hcomb] at h3; simp only [bind_ok] at h3
                          have hevEq := eval_binop_v2_spec .Xor op_ty c1 c2 ev hev
                          have hc0 : (comb = 0#u64) ↔ (u64ToUInt64 comb = 0) := u64_eq_zero_iff comb
                          have hval : maskVal (liftIntTy op_ty) (evalBinOpV2 .xor (liftIntTy op_ty) (maskVal (liftIntTy op_ty) (u64ToUInt64 raw)) (u64ToUInt64 c2)) = u64ToUInt64 comb := by
                            rw [hcombEq, hevEq, hc1Eq]; rfl
                          split at h3
                          · rename_i hz; simp only [ok.injEq] at h3; subst h3
                            simp only [liftBinOpV2, hval, hc0.mp hz, beq_self_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan]
                          · rename_i hnz; simp only [ok.injEq] at h3; subst h3
                            have hF : (u64ToUInt64 comb == 0) = false := beq_false_of_ne (fun e => hnz (hc0.mpr e))
                            simp only [liftBinOpV2, hval, hF, Bool.false_eq_true, ↓reduceIte, Option.map_some, liftSymBinPlan]
                      | _ => simp only [ok.injEq] at h2'; subst h2'; rfl
                  | _ => simp only [ok.injEq] at h2'; subst h2'; rfl

private theorem try_var_cancel_left_spec
    (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (op : magnetite_ir_v2.BinOpV2) (op_ty : magnetite_ir_v2.IntTy)
    (nl nr : Std.U32)
    (res : Option magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_var_cancel_left nodes op op_ty nl nr = ok res) :
    res.map liftSymBinPlan =
      tryVarCancelLeft (nodes.val.map liftSymNode) (liftBinOpV2 op) (liftIntTy op_ty) nl.val nr.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_var_cancel_left at h
  unfold tryVarCancelLeft
  rcases ok_bind_elim h with ⟨o, ho, h1⟩
  have hoEq := get_sym_node_spec nodes nl o ho
  rw [← hoEq]
  cases o with
  | none => simp only [ok.injEq] at h1; subst h1; rfl
  | some sn =>
      cases sn with
      | Const _ _ | Param _ _ | EffectVal _ _ | Cast _ _ _ _ =>
          simp only [ok.injEq] at h1; subst h1; rfl
      | Binary iop ity x y =>
          dsimp only [Option.map_some, liftSymNode] at h1 ⊢
          rw [intTy_ne_spec] at h1; simp only [bind_ok] at h1
          cases hty : (liftIntTy ity != liftIntTy op_ty) with
          | true => simp only [hty, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl
          | false =>
              simp only [hty, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              cases op with
              | Add =>
                  cases iop with
                  | Sub =>
                      by_cases hy : nr = y
                      · subst hy; simp only [↓reduceIte, beq_self_eq_true, ok.injEq] at h1 ⊢; subst h1; rfl
                      · have hyF : (nr.val == y.val) = false := beq_false_of_ne (fun e => hy (UScalar.eq_of_val_eq e))
                        simp only [hy, hyF, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl
                  | _ => simp only [ok.injEq] at h1; subst h1; rfl
              | Sub =>
                  cases iop with
                  | Add =>
                      by_cases hy : nr = y
                      · subst hy; simp only [↓reduceIte, beq_self_eq_true, ok.injEq] at h1 ⊢; subst h1; rfl
                      · have hyF : (nr.val == y.val) = false := beq_false_of_ne (fun e => hy (UScalar.eq_of_val_eq e))
                        simp only [hy, hyF, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                        by_cases hx : nr = x
                        · subst hx; simp only [↓reduceIte, beq_self_eq_true, ok.injEq] at h1 ⊢; subst h1; rfl
                        · have hxF : (nr.val == x.val) = false := beq_false_of_ne (fun e => hx (UScalar.eq_of_val_eq e))
                          simp only [hx, hxF, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl
                  | _ => simp only [ok.injEq] at h1; subst h1; rfl
              | Xor =>
                  cases iop with
                  | Xor =>
                      by_cases hy : nr = y
                      · subst hy; simp only [↓reduceIte, beq_self_eq_true, ok.injEq] at h1 ⊢; subst h1; rfl
                      · have hyF : (nr.val == y.val) = false := beq_false_of_ne (fun e => hy (UScalar.eq_of_val_eq e))
                        simp only [hy, hyF, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                        by_cases hx : nr = x
                        · subst hx; simp only [↓reduceIte, beq_self_eq_true, ok.injEq] at h1 ⊢; subst h1; rfl
                        · have hxF : (nr.val == x.val) = false := beq_false_of_ne (fun e => hx (UScalar.eq_of_val_eq e))
                          simp only [hx, hxF, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl
                  | _ => simp only [ok.injEq] at h1; subst h1; rfl
              | And =>
                  cases iop with
                  | And =>
                      by_cases hy : nr = y
                      · subst hy; simp only [↓reduceIte, beq_self_eq_true, Bool.true_or, ok.injEq] at h1 ⊢; subst h1; rfl
                      · have hyF : (nr.val == y.val) = false := beq_false_of_ne (fun e => hy (UScalar.eq_of_val_eq e))
                        simp only [hy, hyF, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at h1 ⊢
                        by_cases hx : nr = x
                        · subst hx; simp only [↓reduceIte, beq_self_eq_true, ok.injEq] at h1 ⊢; subst h1; rfl
                        · have hxF : (nr.val == x.val) = false := beq_false_of_ne (fun e => hx (UScalar.eq_of_val_eq e))
                          simp only [hx, hxF, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl
                  | _ => simp only [ok.injEq] at h1; subst h1; rfl
              | Or =>
                  cases iop with
                  | Or =>
                      by_cases hy : nr = y
                      · subst hy; simp only [↓reduceIte, beq_self_eq_true, Bool.true_or, ok.injEq] at h1 ⊢; subst h1; rfl
                      · have hyF : (nr.val == y.val) = false := beq_false_of_ne (fun e => hy (UScalar.eq_of_val_eq e))
                        simp only [hy, hyF, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at h1 ⊢
                        by_cases hx : nr = x
                        · subst hx; simp only [↓reduceIte, beq_self_eq_true, ok.injEq] at h1 ⊢; subst h1; rfl
                        · have hxF : (nr.val == x.val) = false := beq_false_of_ne (fun e => hx (UScalar.eq_of_val_eq e))
                          simp only [hx, hxF, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl
                  | _ => simp only [ok.injEq] at h1; subst h1; rfl
              | _ => simp only [ok.injEq] at h1; subst h1; rfl

private theorem try_var_cancel_right_spec
    (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (op : magnetite_ir_v2.BinOpV2) (op_ty : magnetite_ir_v2.IntTy)
    (nl nr : Std.U32)
    (res : Option magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_var_cancel_right nodes op op_ty nl nr = ok res) :
    res.map liftSymBinPlan =
      tryVarCancelRight (nodes.val.map liftSymNode) (liftBinOpV2 op) (liftIntTy op_ty) nl.val nr.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_var_cancel_right at h
  unfold tryVarCancelRight
  rcases ok_bind_elim h with ⟨o, ho, h1⟩
  have hoEq := get_sym_node_spec nodes nr o ho
  rw [← hoEq]
  cases o with
  | none => simp only [ok.injEq] at h1; subst h1; rfl
  | some sn =>
      cases sn with
      | Const _ _ | Param _ _ | EffectVal _ _ | Cast _ _ _ _ =>
          simp only [ok.injEq] at h1; subst h1; rfl
      | Binary iop ity x y =>
          dsimp only [Option.map_some, liftSymNode] at h1 ⊢
          rw [intTy_ne_spec] at h1; simp only [bind_ok] at h1
          cases hty : (liftIntTy ity != liftIntTy op_ty) with
          | true => simp only [hty, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl
          | false =>
              simp only [hty, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              cases op with
              | Add =>
                  cases iop with
                  | Sub =>
                      by_cases hy : nl = y
                      · subst hy; simp only [↓reduceIte, beq_self_eq_true, ok.injEq] at h1 ⊢; subst h1; rfl
                      · have hyF : (nl.val == y.val) = false := beq_false_of_ne (fun e => hy (UScalar.eq_of_val_eq e))
                        simp only [hy, hyF, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl
                  | _ => simp only [ok.injEq] at h1; subst h1; rfl
              | Xor =>
                  cases iop with
                  | Xor =>
                      by_cases hy : nl = y
                      · subst hy; simp only [↓reduceIte, beq_self_eq_true, ok.injEq] at h1 ⊢; subst h1; rfl
                      · have hyF : (nl.val == y.val) = false := beq_false_of_ne (fun e => hy (UScalar.eq_of_val_eq e))
                        simp only [hy, hyF, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                        by_cases hx : nl = x
                        · subst hx; simp only [↓reduceIte, beq_self_eq_true, ok.injEq] at h1 ⊢; subst h1; rfl
                        · have hxF : (nl.val == x.val) = false := beq_false_of_ne (fun e => hx (UScalar.eq_of_val_eq e))
                          simp only [hx, hxF, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl
                  | _ => simp only [ok.injEq] at h1; subst h1; rfl
              | And =>
                  cases iop with
                  | And =>
                      by_cases hy : nl = y
                      · subst hy; simp only [↓reduceIte, beq_self_eq_true, Bool.true_or, ok.injEq] at h1 ⊢; subst h1; rfl
                      · have hyF : (nl.val == y.val) = false := beq_false_of_ne (fun e => hy (UScalar.eq_of_val_eq e))
                        simp only [hy, hyF, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at h1 ⊢
                        by_cases hx : nl = x
                        · subst hx; simp only [↓reduceIte, beq_self_eq_true, ok.injEq] at h1 ⊢; subst h1; rfl
                        · have hxF : (nl.val == x.val) = false := beq_false_of_ne (fun e => hx (UScalar.eq_of_val_eq e))
                          simp only [hx, hxF, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl
                  | _ => simp only [ok.injEq] at h1; subst h1; rfl
              | Or =>
                  cases iop with
                  | Or =>
                      by_cases hy : nl = y
                      · subst hy; simp only [↓reduceIte, beq_self_eq_true, Bool.true_or, ok.injEq] at h1 ⊢; subst h1; rfl
                      · have hyF : (nl.val == y.val) = false := beq_false_of_ne (fun e => hy (UScalar.eq_of_val_eq e))
                        simp only [hy, hyF, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at h1 ⊢
                        by_cases hx : nl = x
                        · subst hx; simp only [↓reduceIte, beq_self_eq_true, ok.injEq] at h1 ⊢; subst h1; rfl
                        · have hxF : (nl.val == x.val) = false := beq_false_of_ne (fun e => hx (UScalar.eq_of_val_eq e))
                          simp only [hx, hxF, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl
                  | _ => simp only [ok.injEq] at h1; subst h1; rfl
              | _ => simp only [ok.injEq] at h1; subst h1; rfl

private theorem try_var_cancel_spec
    (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (op : magnetite_ir_v2.BinOpV2) (op_ty : magnetite_ir_v2.IntTy)
    (nl nr : Std.U32)
    (res : Option magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_var_cancel nodes op op_ty nl nr = ok res) :
    res.map liftSymBinPlan =
      tryVarCancel (nodes.val.map liftSymNode) (liftBinOpV2 op) (liftIntTy op_ty) nl.val nr.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_var_cancel at h
  unfold tryVarCancel
  rcases ok_bind_elim h with ⟨o, ho, h1⟩
  have hL := try_var_cancel_left_spec nodes op op_ty nl nr o ho
  rw [← hL]
  cases o with
  | some p => simp only [ok.injEq] at h1; subst h1; rfl
  | none => exact try_var_cancel_right_spec nodes op op_ty nl nr res h1

private theorem plan_sym_binary_fallback_spec
    (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (op : magnetite_ir_v2.BinOpV2) (op_ty : magnetite_ir_v2.IntTy)
    (nl nr : Std.U32) (res : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan)
    (h : (do
      let o ← magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_var_cancel nodes op op_ty nl nr
      match o with
      | none => ok (magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan.Node op op_ty nl nr)
      | some cancel => ok cancel) = ok res) :
    liftSymBinPlan res =
      match tryVarCancel (nodes.val.map liftSymNode) (liftBinOpV2 op) (liftIntTy op_ty) nl.val nr.val with
      | some p => p
      | none => .node (liftBinOpV2 op) (liftIntTy op_ty) nl.val nr.val := by
  rcases ok_bind_elim h with ⟨o, ho, h1⟩
  have hC := try_var_cancel_spec nodes op op_ty nl nr o ho
  rw [← hC]
  cases o with
  | none => simp only [ok.injEq] at h1; subst h1; rfl
  | some p => simp only [ok.injEq] at h1; subst h1; rfl

private theorem plan_sym_binary_reassoc_nonshift_spec
    (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (op : magnetite_ir_v2.BinOpV2) (op_ty : magnetite_ir_v2.IntTy)
    (nl nr : Std.U32) (c : Std.U64) (nlc : Option (magnetite_ir_v2.IntTy × Std.U64))
    (res : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan)
    (hNonShift : op ≠ .Shl ∧ op ≠ .ShrU ∧ op ≠ .ShrS)
    (h : (do
      let o ← magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_reassoc_right_const nodes op op_ty nl c
      match o with
      | none =>
          match nlc with
          | none => do
              let o1 ← magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_var_cancel nodes op op_ty nl nr
              match o1 with
              | none => ok (magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan.Node op op_ty nl nr)
              | some cancel => ok cancel
          | some p1 => do
              let (_, c_raw1) := p1
              let i2 ← magnetite_ir_v2.mask_val op_ty c_raw1
              if i2 = 0#u64 then do
                let o1 ← magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_var_cancel nodes op op_ty nl nr
                match o1 with
                | none => ok (magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan.Node op op_ty nl nr)
                | some cancel => ok cancel
              else do
                let o1 ← magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_var_cancel nodes op op_ty nl nr
                match o1 with
                | none => ok (magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan.Node op op_ty nl nr)
                | some cancel => ok cancel
      | some reassoc => ok reassoc) = ok res) :
    liftSymBinPlan res =
      match tryReassocRightConst (nodes.val.map liftSymNode) (liftBinOpV2 op) (liftIntTy op_ty) nl.val (u64ToUInt64 c) with
      | some p => p
      | none =>
          match (match liftOptConst nlc with
                 | some (_, cRaw) =>
                     if maskVal (liftIntTy op_ty) cRaw == 0 then
                       match liftBinOpV2 op with
                       | .shl | .shrU | .shrS => some (.const (liftIntTy op_ty) 0)
                       | _ => none
                     else none
                 | none => none) with
          | some p => p
          | none =>
              match tryVarCancel (nodes.val.map liftSymNode) (liftBinOpV2 op) (liftIntTy op_ty) nl.val nr.val with
              | some p => p
              | none => .node (liftBinOpV2 op) (liftIntTy op_ty) nl.val nr.val := by
  have hLNone : (match liftOptConst nlc with
      | some (_, cRaw) =>
          if maskVal (liftIntTy op_ty) cRaw == 0 then
            match liftBinOpV2 op with
            | .shl | .shrU | .shrS => some (SymBinPlan.const (liftIntTy op_ty) 0)
            | _ => none
          else none
      | none => none) = none := by
    cases nlc with
    | none => rfl
    | some p =>
        cases op <;> simp_all [liftOptConst, liftBinOpV2]
  rw [hLNone]
  rcases ok_bind_elim h with ⟨o, ho, h1⟩
  have hR := try_reassoc_right_const_spec nodes op op_ty nl c o ho
  rw [← hR]
  cases o with
  | some p => simp only [ok.injEq] at h1; subst h1; rfl
  | none =>
      cases nlc with
      | none => exact plan_sym_binary_fallback_spec nodes op op_ty nl nr res h1
      | some p =>
          rcases p with ⟨_, cRaw⟩
          simp only [uncurry_apply_pair] at h1
          rcases mask_val_spec op_ty cRaw with ⟨mv, hmv, _⟩
          rw [hmv] at h1; simp only [bind_ok] at h1
          split at h1 <;> exact plan_sym_binary_fallback_spec nodes op op_ty nl nr res h1

private theorem plan_sym_binary_reassoc_shift_spec
    (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (op : magnetite_ir_v2.BinOpV2) (op_ty : magnetite_ir_v2.IntTy)
    (nl nr : Std.U32) (c : Std.U64) (nlc : Option (magnetite_ir_v2.IntTy × Std.U64))
    (res : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan)
    (hShift : op = .Shl ∨ op = .ShrU ∨ op = .ShrS)
    (h : (do
      let o ← magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_reassoc_right_const nodes op op_ty nl c
      match o with
      | none =>
          match nlc with
          | none => do
              let o1 ← magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_var_cancel nodes op op_ty nl nr
              match o1 with
              | none => ok (magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan.Node op op_ty nl nr)
              | some cancel => ok cancel
          | some p1 => do
              let (_, c_raw1) := p1
              let i2 ← magnetite_ir_v2.mask_val op_ty c_raw1
              if i2 = 0#u64 then
                ok (magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan.Const op_ty 0#u64)
              else do
                let o1 ← magnetite_ir_v2.magnetite_v2_validator.ir_opt.try_var_cancel nodes op op_ty nl nr
                match o1 with
                | none => ok (magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan.Node op op_ty nl nr)
                | some cancel => ok cancel
      | some reassoc => ok reassoc) = ok res) :
    liftSymBinPlan res =
      match tryReassocRightConst (nodes.val.map liftSymNode) (liftBinOpV2 op) (liftIntTy op_ty) nl.val (u64ToUInt64 c) with
      | some p => p
      | none =>
          match (match liftOptConst nlc with
                 | some (_, cRaw) =>
                     if maskVal (liftIntTy op_ty) cRaw == 0 then
                       match liftBinOpV2 op with
                       | .shl | .shrU | .shrS => some (.const (liftIntTy op_ty) 0)
                       | _ => none
                     else none
                 | none => none) with
          | some p => p
          | none =>
              match tryVarCancel (nodes.val.map liftSymNode) (liftBinOpV2 op) (liftIntTy op_ty) nl.val nr.val with
              | some p => p
              | none => .node (liftBinOpV2 op) (liftIntTy op_ty) nl.val nr.val := by
  have h0u64 : u64ToUInt64 0#u64 = 0 := u64ToUInt64_of_bv _ _ rfl
  rcases ok_bind_elim h with ⟨o, ho, h1⟩
  have hR := try_reassoc_right_const_spec nodes op op_ty nl c o ho
  rw [← hR]
  cases o with
  | some p => simp only [ok.injEq] at h1; subst h1; rfl
  | none =>
      cases nlc with
      | none => exact plan_sym_binary_fallback_spec nodes op op_ty nl nr res h1
      | some p =>
          rcases p with ⟨_, cRaw⟩
          simp only [liftOptConst, uncurry_apply_pair] at h1 ⊢
          rcases mask_val_spec op_ty cRaw with ⟨mv, hmv, hmvEq⟩
          rw [hmv] at h1; simp only [bind_ok] at h1
          have hzIff : (mv = 0#u64) ↔ (maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw) = 0) := by
            rw [u64_eq_zero_iff, hmvEq]
          split at h1
          · rename_i hz
            have hz' : (maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw) == 0) = true := beq_iff_eq.mpr (hzIff.mp hz)
            simp only [hz', ↓reduceIte]
            simp only [ok.injEq] at h1; subst h1
            rcases hShift with rfl | rfl | rfl <;> simp [liftSymBinPlan, liftBinOpV2, h0u64]
          · rename_i hnz
            have hnz' : (maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw) == 0) = false :=
              beq_false_of_ne (fun he => hnz (hzIff.mpr he))
            simp only [hnz', Bool.false_eq_true, ↓reduceIte]
            exact plan_sym_binary_fallback_spec nodes op op_ty nl nr res h1

private theorem plan_sym_binary_after_comm_spec
    (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (op : magnetite_ir_v2.BinOpV2) (op_ty : magnetite_ir_v2.IntTy)
    (nl nr : Std.U32)
    (nlc nrc : Option (magnetite_ir_v2.IntTy × Std.U64))
    (res : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.plan_sym_binary_after_comm nodes op op_ty nl nr nlc nrc = ok res) :
    liftSymBinPlan res =
      planSymBinaryAfterComm (nodes.val.map liftSymNode) (liftBinOpV2 op) (liftIntTy op_ty)
        nl.val nr.val (liftOptConst nlc) (liftOptConst nrc) := by
  have h0u64 : u64ToUInt64 0#u64 = 0 := u64ToUInt64_of_bv _ _ rfl
  cases nrc with
  | none =>
      unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.plan_sym_binary_after_comm at h
      unfold planSymBinaryAfterComm
      cases nlc with
      | none => exact plan_sym_binary_fallback_spec nodes op op_ty nl nr res h
      | some p =>
          rcases p with ⟨_, cRaw⟩
          simp only [liftOptConst, uncurry_apply_pair] at h ⊢
          rcases mask_val_spec op_ty cRaw with ⟨mv, hmv, hmvEq⟩
          rw [hmv] at h; simp only [bind_ok] at h
          have hzIff : (mv = 0#u64) ↔ (maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw) = 0) := by
            rw [u64_eq_zero_iff, hmvEq]
          split at h
          · rename_i hz
            have hz' : (maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw) == 0) = true := beq_iff_eq.mpr (hzIff.mp hz)
            simp only [hz', ↓reduceIte]
            cases op with
            | Shl | ShrU | ShrS =>
                simp only [ok.injEq] at h; subst h; simp [liftSymBinPlan, liftBinOpV2, h0u64]
            | _ => exact plan_sym_binary_fallback_spec nodes _ op_ty nl nr res h
          · rename_i hnz
            have hnz' : (maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw) == 0) = false :=
              beq_false_of_ne (fun he => hnz (hzIff.mpr he))
            simp only [hnz', Bool.false_eq_true, ↓reduceIte]
            exact plan_sym_binary_fallback_spec nodes op op_ty nl nr res h
  | some pR =>
      rcases pR with ⟨_, cRaw⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.plan_sym_binary_after_comm at h
      unfold planSymBinaryAfterComm
      simp only [liftOptConst, uncurry_apply_pair] at h ⊢
      rcases mask_val_spec op_ty cRaw with ⟨c, hc, hcEq⟩
      rcases intTy_mask_spec op_ty with ⟨allOnes, hAllOnes, hAllOnesEq⟩
      rcases intTy_shift_mask_spec op_ty with ⟨sm, hSm, hSmEq⟩
      rw [hc] at h; simp only [bind_ok] at h
      rw [hAllOnes] at h; simp only [bind_ok, lift] at h
      rw [hSm] at h; simp only [bind_ok] at h
      have hc0 : (c = 0#u64) ↔ (maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw) = 0) := by
        rw [u64_eq_zero_iff, hcEq]
      have hcMask : (c = allOnes) ↔ (maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw) = (liftIntTy op_ty).mask) := by
        rw [← u64ToUInt64_inj, hcEq, hAllOnesEq]
      have hcShift : ((UScalar.cast .U32 c &&& sm) = 0#u32) ↔
          ((maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw)).toUInt32 &&& (liftIntTy op_ty).shiftMask = 0) := by
        rw [u32_eq_zero_iff, u32ToUInt32_and, u64_cast_u32_eq, hcEq, hSmEq]
      cases op
      all_goals
        simp only [liftBinOpV2] at h ⊢
      · -- Add
        split at h
        · rename_i hcz; simp only [ok.injEq] at h; subst h; simp [hc0.mp hcz, liftSymBinPlan]
        · rename_i hcnz
          simp only [binOpV2_eq_spec, liftBinOpV2, bind_ok] at h
          have hF : (maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw) == 0) = false := beq_false_of_ne (fun e => hcnz (hc0.mpr e))
          simp only [hF, Bool.false_eq_true, ↓reduceIte]
          rw [← hcEq]
          exact plan_sym_binary_reassoc_nonshift_spec nodes .Add op_ty nl nr c nlc res ⟨by nofun, by nofun, by nofun⟩ h
      · -- Sub
        split at h
        · rename_i hcz; simp only [ok.injEq] at h; subst h; simp [hc0.mp hcz, liftSymBinPlan]
        · rename_i hcnz
          simp only [binOpV2_eq_spec, liftBinOpV2, bind_ok] at h
          have hF : (maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw) == 0) = false := beq_false_of_ne (fun e => hcnz (hc0.mpr e))
          simp only [hF, Bool.false_eq_true, ↓reduceIte]
          rw [← hcEq]
          exact plan_sym_binary_reassoc_nonshift_spec nodes .Sub op_ty nl nr c nlc res ⟨by nofun, by nofun, by nofun⟩ h
      · -- And
        split at h
        · rename_i hcz; simp only [ok.injEq] at h; subst h; simp [hc0.mp hcz, liftSymBinPlan, h0u64]
        · rename_i hcnz
          have hF : (maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw) == 0) = false := beq_false_of_ne (fun e => hcnz (hc0.mpr e))
          simp only [hF, Bool.false_eq_true, ↓reduceIte]
          split at h
          · rename_i hcm; simp only [ok.injEq] at h; subst h; simp [hcMask.mp hcm, liftSymBinPlan]
          · rename_i hcnm
            have hFM : (maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw) == (liftIntTy op_ty).mask) = false :=
              beq_false_of_ne (fun e => hcnm (hcMask.mpr e))
            simp only [hFM, Bool.false_eq_true, ↓reduceIte]
            rw [← hcEq]
            exact plan_sym_binary_reassoc_nonshift_spec nodes .And op_ty nl nr c nlc res ⟨by nofun, by nofun, by nofun⟩ h
      · -- Or
        split at h
        · rename_i hcz; simp only [ok.injEq] at h; subst h; simp [hc0.mp hcz, liftSymBinPlan]
        · rename_i hcnz
          simp only [binOpV2_eq_spec, liftBinOpV2, bind_ok, beq_self_eq_true, ↓reduceIte] at h
          have hF : (maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw) == 0) = false := beq_false_of_ne (fun e => hcnz (hc0.mpr e))
          simp only [hF, Bool.false_eq_true, ↓reduceIte]
          split at h
          · rename_i hcm; simp only [ok.injEq] at h; subst h; simp [hcMask.mp hcm, liftSymBinPlan, hAllOnesEq]
          · rename_i hcnm
            have hFM : (maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw) == (liftIntTy op_ty).mask) = false :=
              beq_false_of_ne (fun e => hcnm (hcMask.mpr e))
            simp only [hFM, Bool.false_eq_true, ↓reduceIte]
            rw [← hcEq]
            exact plan_sym_binary_reassoc_nonshift_spec nodes .Or op_ty nl nr c nlc res ⟨by nofun, by nofun, by nofun⟩ h
      · -- Xor
        split at h
        · rename_i hcz; simp only [ok.injEq] at h; subst h; simp [hc0.mp hcz, liftSymBinPlan]
        · rename_i hcnz
          simp only [binOpV2_eq_spec, liftBinOpV2, bind_ok] at h
          have hF : (maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw) == 0) = false := beq_false_of_ne (fun e => hcnz (hc0.mpr e))
          simp only [hF, Bool.false_eq_true, ↓reduceIte]
          rw [← hcEq]
          exact plan_sym_binary_reassoc_nonshift_spec nodes .Xor op_ty nl nr c nlc res ⟨by nofun, by nofun, by nofun⟩ h
      · -- Shl
        split at h
        · rename_i hsz; simp only [ok.injEq] at h; subst h; simp [hcShift.mp hsz, liftSymBinPlan]
        · rename_i hsnz
          have hF : ((maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw)).toUInt32 &&& (liftIntTy op_ty).shiftMask == 0) = false :=
            beq_false_of_ne (fun e => hsnz (hcShift.mpr e))
          simp only [hF, Bool.false_eq_true, ↓reduceIte]
          rw [← hcEq]
          exact plan_sym_binary_reassoc_shift_spec nodes .Shl op_ty nl nr c nlc res (Or.inl rfl) h
      · -- ShrU
        split at h
        · rename_i hsz; simp only [ok.injEq] at h; subst h; simp [hcShift.mp hsz, liftSymBinPlan]
        · rename_i hsnz
          have hF : ((maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw)).toUInt32 &&& (liftIntTy op_ty).shiftMask == 0) = false :=
            beq_false_of_ne (fun e => hsnz (hcShift.mpr e))
          simp only [hF, Bool.false_eq_true, ↓reduceIte]
          rw [← hcEq]
          exact plan_sym_binary_reassoc_shift_spec nodes .ShrU op_ty nl nr c nlc res (Or.inr (Or.inl rfl)) h
      · -- ShrS
        split at h
        · rename_i hsz; simp only [ok.injEq] at h; subst h; simp [hcShift.mp hsz, liftSymBinPlan]
        · rename_i hsnz
          have hF : ((maskVal (liftIntTy op_ty) (u64ToUInt64 cRaw)).toUInt32 &&& (liftIntTy op_ty).shiftMask == 0) = false :=
            beq_false_of_ne (fun e => hsnz (hcShift.mpr e))
          simp only [hF, Bool.false_eq_true, ↓reduceIte]
          rw [← hcEq]
          exact plan_sym_binary_reassoc_shift_spec nodes .ShrS op_ty nl nr c nlc res (Or.inr (Or.inr rfl)) h
      -- Comparisons (10 remaining ops)
      all_goals
        rw [← hcEq]
        exact plan_sym_binary_reassoc_nonshift_spec nodes _ op_ty nl nr c nlc res ⟨by nofun, by nofun, by nofun⟩ h

private theorem plan_sym_binary_swap_tail_spec
    (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (op : magnetite_ir_v2.BinOpV2) (op_ty : magnetite_ir_v2.IntTy)
    (lhs rhs : Std.U32)
    (lc rc : Option (magnetite_ir_v2.IntTy × Std.U64))
    (res : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan)
    (h : (do
      let b2 ← magnetite_ir_v2.magnetite_v2_validator.ir_opt.should_swap_comm op
        (core.option.Option.is_some lc) (core.option.Option.is_some rc) lhs rhs
      if b2 then
        magnetite_ir_v2.magnetite_v2_validator.ir_opt.plan_sym_binary_after_comm nodes op op_ty rhs lhs rc lc
      else
        magnetite_ir_v2.magnetite_v2_validator.ir_opt.plan_sym_binary_after_comm nodes op op_ty lhs rhs lc rc) = ok res) :
    liftSymBinPlan res =
      if shouldSwapComm (liftBinOpV2 op) (liftOptConst lc).isSome (liftOptConst rc).isSome lhs.val rhs.val then
        planSymBinaryAfterComm (nodes.val.map liftSymNode) (liftBinOpV2 op) (liftIntTy op_ty) rhs.val lhs.val (liftOptConst rc) (liftOptConst lc)
      else
        planSymBinaryAfterComm (nodes.val.map liftSymNode) (liftBinOpV2 op) (liftIntTy op_ty) lhs.val rhs.val (liftOptConst lc) (liftOptConst rc) := by
  have hLcSome : core.option.Option.is_some lc = (liftOptConst lc).isSome := by cases lc <;> rfl
  have hRcSome : core.option.Option.is_some rc = (liftOptConst rc).isSome := by cases rc <;> rfl
  rw [hLcSome, hRcSome, should_swap_comm_spec] at h
  simp only [bind_ok] at h
  cases hsw : shouldSwapComm (liftBinOpV2 op) (liftOptConst lc).isSome (liftOptConst rc).isSome lhs.val rhs.val with
  | true =>
      simp only [hsw, ↓reduceIte] at h ⊢
      exact plan_sym_binary_after_comm_spec nodes op op_ty rhs lhs rc lc res h
  | false =>
      simp only [hsw, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact plan_sym_binary_after_comm_spec nodes op op_ty lhs rhs lc rc res h

private theorem plan_sym_binary_spec (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (raw_op : magnetite_ir_v2.BinOpV2) (op_ty : magnetite_ir_v2.IntTy)
    (raw_lhs raw_rhs : Std.U32) (res : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymBinPlan)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.plan_sym_binary nodes raw_op op_ty raw_lhs raw_rhs = ok res) :
    liftSymBinPlan res =
      planSymBinary (nodes.val.map liftSymNode) (liftBinOpV2 raw_op) (liftIntTy op_ty) raw_lhs.val raw_rhs.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.plan_sym_binary at h
  rcases canonicalize_cmp_op_spec raw_op raw_lhs raw_rhs with ⟨op, lhs, rhs, hcan, hcanEq⟩
  rw [hcan] at h; simp only [bind_ok] at h
  rcases ok_bind_elim h with ⟨lc, hlc, h1⟩
  rcases ok_bind_elim h1 with ⟨rc, hrc, h2⟩
  rcases binOpV2_result_ty_spec op op_ty with ⟨resTy, hResTy, hResEq⟩
  rw [hResTy] at h2; simp only [bind_ok] at h2
  have hlcEq := get_sym_const_spec nodes lhs lc hlc
  have hrcEq := get_sym_const_spec nodes rhs rc hrc
  unfold planSymBinary
  rw [← hcanEq]; dsimp only
  rw [← hlcEq, ← hrcEq]
  have h0u64 : u64ToUInt64 0#u64 = 0 := u64ToUInt64_of_bv _ _ rfl
  have h1u64 : u64ToUInt64 1#u64 = 1 := u64ToUInt64_of_bv _ _ rfl
  cases lc with
  | none =>
      by_cases heq : lhs = rhs
      · subst heq
        simp only [liftOptConst, ↓reduceIte, beq_self_eq_true] at h2 ⊢
        cases op with
        | Sub | Xor | And | Or | Eq | Ne | LtU | LeU | GtU | GeU | LtS | LeS | GtS | GeS =>
            simp only [ok.injEq] at h2; subst h2
            simp only [liftSymBinPlan, liftBinOpV2, liftIntTy, h0u64, h1u64]
        | Add | Shl | ShrU | ShrS =>
            exact plan_sym_binary_swap_tail_spec nodes _ op_ty lhs lhs none rc res h2
      · have hneNat : (lhs.val == rhs.val) = false := beq_false_of_ne (fun he => heq (UScalar.eq_of_val_eq he))
        simp only [heq, ↓reduceIte, hneNat, Bool.false_eq_true] at h2 ⊢
        exact plan_sym_binary_swap_tail_spec nodes op op_ty lhs rhs none rc res h2
  | some pL =>
      rcases pL with ⟨lt, lv⟩
      cases rc with
      | none =>
          by_cases heq : lhs = rhs
          · subst heq
            simp only [liftOptConst, ↓reduceIte, beq_self_eq_true] at h2 ⊢
            cases op with
            | Sub | Xor | And | Or | Eq | Ne | LtU | LeU | GtU | GeU | LtS | LeS | GtS | GeS =>
                simp only [ok.injEq] at h2; subst h2
                simp only [liftSymBinPlan, liftBinOpV2, liftIntTy, h0u64, h1u64]
            | Add | Shl | ShrU | ShrS =>
                exact plan_sym_binary_swap_tail_spec nodes _ op_ty lhs lhs (some (lt, lv)) none res h2
          · have hneNat : (lhs.val == rhs.val) = false := beq_false_of_ne (fun he => heq (UScalar.eq_of_val_eq he))
            simp only [heq, ↓reduceIte, hneNat, Bool.false_eq_true] at h2 ⊢
            exact plan_sym_binary_swap_tail_spec nodes op op_ty lhs rhs (some (lt, lv)) none res h2
      | some pR =>
          rcases pR with ⟨rt, rv⟩
          simp only [liftOptConst, uncurry_apply_pair] at h2 ⊢
          rcases ok_bind_elim h2 with ⟨ev, hev, h3⟩
          rcases mask_val_spec resTy ev with ⟨mv, hmv, hmveq⟩
          rw [hmv] at h3; simp only [bind_ok, ok.injEq] at h3; subst h3
          have hevEq := eval_binop_v2_spec op op_ty lv rv ev hev
          simp only [liftSymBinPlan, hResEq, hmveq, hevEq]

private theorem mk_sym_binary_mono {a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena}
    {op : magnetite_ir_v2.BinOpV2} {op_ty : magnetite_ir_v2.IntTy} {lhs rhs idx : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.mk_sym_binary a op op_ty lhs rhs = ok (idx, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.mk_sym_binary at h
  rcases ok_bind_elim h with ⟨sbp, _, h1⟩
  cases sbp with
  | Existing _ => simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact Nat.le_refl _
  | Const _ _ => exact arena_intern_mono h1
  | ReassocConst _ _ _ _ =>
      rcases ok_bind_elim h1 with ⟨⟨_, a1⟩, ha1, h2⟩
      exact Nat.le_trans (arena_intern_mono ha1) (arena_intern_mono h2)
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
  | ReassocConst op1 op_ty1 base c =>
      rcases ok_bind_elim h1 with ⟨⟨cid, a1⟩, ha1, h2⟩
      have hm2 := arena_intern_mono h2
      have hInt1 := arena_intern_spec ha1 (by omega)
      have hInt2 := arena_intern_spec h2 hBound
      dsimp only [liftSymBinPlan]
      rw [show arenaIntern (a.nodes.slice.val.map liftSymNode) (.const (liftIntTy op_ty1) (u64ToUInt64 c)) =
          (liftArena a1, cid.val) from hInt1.symm]
      exact hInt2
  | Node op1 ty1 l1 r1 =>
      exact arena_intern_spec h1 hBound

private theorem plan_sym_cast_node_branch_spec
    (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (op : magnetite_ir_v2.CastOp) (src_ty dst_ty : magnetite_ir_v2.IntTy) (src : Std.U32)
    (res : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymCastPlan)
    (h : (do
      let o1 ← magnetite_ir_v2.magnetite_v2_validator.ir_opt.get_sym_node nodes src
      match o1 with
      | none => ok (magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymCastPlan.Node op src_ty dst_ty src)
      | some sn =>
        match sn with
        | .Const _ _ => ok (magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymCastPlan.Node op src_ty dst_ty src)
        | .Param _ _ => ok (magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymCastPlan.Node op src_ty dst_ty src)
        | .EffectVal _ _ => ok (magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymCastPlan.Node op src_ty dst_ty src)
        | .Binary _ _ _ _ => ok (magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymCastPlan.Node op src_ty dst_ty src)
        | .Cast inner_op inner_src_ty inner_dst_ty inner_src =>
          let b2 ← magnetite_ir_v2.IntTy.Insts.CoreCmpPartialEqIntTy.eq inner_dst_ty src_ty
          if b2 then
            match op with
            | .ZExt =>
              match inner_op with
              | .ZExt =>
                let i ← magnetite_ir_v2.IntTy.bit_width inner_src_ty
                let i1 ← magnetite_ir_v2.IntTy.bit_width src_ty
                if i < i1 then
                  let i2 ← magnetite_ir_v2.IntTy.bit_width dst_ty
                  if i1 < i2 then ok (.Node .ZExt inner_src_ty dst_ty inner_src)
                  else ok (.Node .ZExt src_ty dst_ty src)
                else ok (.Node .ZExt src_ty dst_ty src)
              | .SExt => ok (.Node .ZExt src_ty dst_ty src)
              | .Trunc => ok (.Node .ZExt src_ty dst_ty src)
              | .Bitcast => ok (.Node .ZExt src_ty dst_ty src)
            | .SExt =>
              match inner_op with
              | .ZExt => ok (.Node .SExt src_ty dst_ty src)
              | .SExt =>
                let i ← magnetite_ir_v2.IntTy.bit_width inner_src_ty
                let i1 ← magnetite_ir_v2.IntTy.bit_width src_ty
                if i < i1 then
                  let i2 ← magnetite_ir_v2.IntTy.bit_width dst_ty
                  if i1 < i2 then ok (.Node .SExt inner_src_ty dst_ty inner_src)
                  else ok (.Node .SExt src_ty dst_ty src)
                else ok (.Node .SExt src_ty dst_ty src)
              | .Trunc => ok (.Node .SExt src_ty dst_ty src)
              | .Bitcast => ok (.Node .SExt src_ty dst_ty src)
            | .Trunc =>
              match inner_op with
              | .ZExt =>
                let b3 ← magnetite_ir_v2.IntTy.Insts.CoreCmpPartialEqIntTy.eq inner_src_ty dst_ty
                if b3 then ok (.Existing inner_src) else ok (.Node .Trunc src_ty dst_ty src)
              | .SExt =>
                let b3 ← magnetite_ir_v2.IntTy.Insts.CoreCmpPartialEqIntTy.eq inner_src_ty dst_ty
                if b3 then ok (.Existing inner_src) else ok (.Node .Trunc src_ty dst_ty src)
              | .Trunc =>
                let i ← magnetite_ir_v2.IntTy.bit_width dst_ty
                let i1 ← magnetite_ir_v2.IntTy.bit_width src_ty
                if i < i1 then
                  let i2 ← magnetite_ir_v2.IntTy.bit_width inner_src_ty
                  if i1 < i2 then ok (.Node .Trunc inner_src_ty dst_ty inner_src)
                  else ok (.Node .Trunc src_ty dst_ty src)
                else ok (.Node .Trunc src_ty dst_ty src)
              | .Bitcast => ok (.Node .Trunc src_ty dst_ty src)
            | .Bitcast =>
              match inner_op with
              | .ZExt => ok (.Node .Bitcast src_ty dst_ty src)
              | .SExt => ok (.Node .Bitcast src_ty dst_ty src)
              | .Trunc => ok (.Node .Bitcast src_ty dst_ty src)
              | .Bitcast =>
                let b3 ← magnetite_ir_v2.IntTy.Insts.CoreCmpPartialEqIntTy.eq inner_src_ty dst_ty
                if b3 then ok (.Existing inner_src) else ok (.Node .Bitcast src_ty dst_ty src)
          else ok (.Node op src_ty dst_ty src)) = ok res) :
    liftSymCastPlan res =
      match (nodes.val.map liftSymNode)[src.val]? with
      | some (.cast innerOp innerSrcTy innerDstTy innerSrc) =>
          if innerDstTy == liftIntTy src_ty then
            match liftCastOp op with
            | .trunc =>
                match innerOp with
                | .zext | .sext =>
                    if innerSrcTy == liftIntTy dst_ty then .existing innerSrc
                    else .node (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val
                | .trunc =>
                    if (liftIntTy dst_ty).bitWidth < (liftIntTy src_ty).bitWidth && (liftIntTy src_ty).bitWidth < innerSrcTy.bitWidth then
                      .node .trunc innerSrcTy (liftIntTy dst_ty) innerSrc
                    else .node (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val
                | .bitcast => .node (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val
            | .bitcast =>
                match innerOp with
                | .bitcast =>
                    if innerSrcTy == liftIntTy dst_ty then .existing innerSrc
                    else .node (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val
                | _ => .node (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val
            | .zext =>
                match innerOp with
                | .zext =>
                    if innerSrcTy.bitWidth < (liftIntTy src_ty).bitWidth && (liftIntTy src_ty).bitWidth < (liftIntTy dst_ty).bitWidth then
                      .node .zext innerSrcTy (liftIntTy dst_ty) innerSrc
                    else .node (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val
                | _ => .node (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val
            | .sext =>
                match innerOp with
                | .sext =>
                    if innerSrcTy.bitWidth < (liftIntTy src_ty).bitWidth && (liftIntTy src_ty).bitWidth < (liftIntTy dst_ty).bitWidth then
                      .node .sext innerSrcTy (liftIntTy dst_ty) innerSrc
                    else .node (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val
                | _ => .node (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val
          else .node (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val
      | _ => .node (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val := by
  rcases ok_bind_elim h with ⟨o1, ho1, h1⟩
  have ho1Eq := get_sym_node_spec nodes src o1 ho1
  rw [← ho1Eq]
  cases o1 with
  | none => simp only [ok.injEq] at h1; subst h1; rfl
  | some sn =>
      cases sn with
      | Const _ _ | Param _ _ | EffectVal _ _ | Binary _ _ _ _ =>
          simp only [ok.injEq] at h1; subst h1; rfl
      | Cast inner_op inner_src_ty inner_dst_ty inner_src =>
          dsimp only [Option.map_some, liftSymNode] at h1 ⊢
          rw [intTy_eq_spec] at h1; simp only [bind_ok] at h1
          cases hdt : (liftIntTy inner_dst_ty == liftIntTy src_ty) with
          | false => simp only [hdt, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl
          | true =>
              simp only [hdt, ↓reduceIte] at h1 ⊢
              rcases intTy_bit_width_spec inner_src_ty with ⟨bwI, hBwI, hBwIEq⟩
              rcases intTy_bit_width_spec src_ty with ⟨bwS, hBwS, hBwSEq⟩
              rcases intTy_bit_width_spec dst_ty with ⟨bwD, hBwD, hBwDEq⟩
              cases op with
              | ZExt =>
                  cases inner_op with
                  | ZExt =>
                      simp only [liftCastOp, hBwI, hBwS, bind_ok] at h1 ⊢
                      by_cases h1lt : bwI < bwS
                      · have h1lt' : (liftIntTy inner_src_ty).bitWidth < (liftIntTy src_ty).bitWidth := by
                          rw [← hBwIEq, ← hBwSEq]; exact h1lt
                        simp only [h1lt, ↓reduceIte, hBwD, bind_ok] at h1
                        by_cases h2lt : bwS < bwD
                        · have h2lt' : (liftIntTy src_ty).bitWidth < (liftIntTy dst_ty).bitWidth := by
                            rw [← hBwSEq, ← hBwDEq]; exact h2lt
                          simp only [h2lt, ↓reduceIte, ok.injEq] at h1; subst h1
                          simp [liftSymCastPlan, liftCastOp, h1lt', h2lt']
                        · have h2ge' : ¬((liftIntTy src_ty).bitWidth < (liftIntTy dst_ty).bitWidth) := by
                            rw [← hBwSEq, ← hBwDEq]; exact h2lt
                          simp only [h2lt, ↓reduceIte, ok.injEq] at h1; subst h1
                          simp [liftSymCastPlan, liftCastOp, h2ge']
                      · have h1ge' : ¬((liftIntTy inner_src_ty).bitWidth < (liftIntTy src_ty).bitWidth) := by
                          rw [← hBwIEq, ← hBwSEq]; exact h1lt
                        simp only [h1lt, ↓reduceIte, ok.injEq] at h1; subst h1
                        simp [liftSymCastPlan, liftCastOp, h1ge']
                  | SExt | Trunc | Bitcast => simp only [ok.injEq] at h1; subst h1; rfl
              | SExt =>
                  cases inner_op with
                  | SExt =>
                      simp only [liftCastOp, hBwI, hBwS, bind_ok] at h1 ⊢
                      by_cases h1lt : bwI < bwS
                      · have h1lt' : (liftIntTy inner_src_ty).bitWidth < (liftIntTy src_ty).bitWidth := by
                          rw [← hBwIEq, ← hBwSEq]; exact h1lt
                        simp only [h1lt, ↓reduceIte, hBwD, bind_ok] at h1
                        by_cases h2lt : bwS < bwD
                        · have h2lt' : (liftIntTy src_ty).bitWidth < (liftIntTy dst_ty).bitWidth := by
                            rw [← hBwSEq, ← hBwDEq]; exact h2lt
                          simp only [h2lt, ↓reduceIte, ok.injEq] at h1; subst h1
                          simp [liftSymCastPlan, liftCastOp, h1lt', h2lt']
                        · have h2ge' : ¬((liftIntTy src_ty).bitWidth < (liftIntTy dst_ty).bitWidth) := by
                            rw [← hBwSEq, ← hBwDEq]; exact h2lt
                          simp only [h2lt, ↓reduceIte, ok.injEq] at h1; subst h1
                          simp [liftSymCastPlan, liftCastOp, h2ge']
                      · have h1ge' : ¬((liftIntTy inner_src_ty).bitWidth < (liftIntTy src_ty).bitWidth) := by
                          rw [← hBwIEq, ← hBwSEq]; exact h1lt
                        simp only [h1lt, ↓reduceIte, ok.injEq] at h1; subst h1
                        simp [liftSymCastPlan, liftCastOp, h1ge']
                  | ZExt | Trunc | Bitcast => simp only [ok.injEq] at h1; subst h1; rfl
              | Trunc =>
                  cases inner_op with
                  | ZExt | SExt =>
                      simp only [liftCastOp, intTy_eq_spec, bind_ok] at h1 ⊢
                      cases hsd : (liftIntTy inner_src_ty == liftIntTy dst_ty) <;>
                        (simp only [hsd, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl)
                  | Trunc =>
                      simp only [liftCastOp, hBwD, hBwS, bind_ok] at h1 ⊢
                      by_cases h1lt : bwD < bwS
                      · have h1lt' : (liftIntTy dst_ty).bitWidth < (liftIntTy src_ty).bitWidth := by
                          rw [← hBwDEq, ← hBwSEq]; exact h1lt
                        simp only [h1lt, ↓reduceIte, hBwI, bind_ok] at h1
                        by_cases h2lt : bwS < bwI
                        · have h2lt' : (liftIntTy src_ty).bitWidth < (liftIntTy inner_src_ty).bitWidth := by
                            rw [← hBwSEq, ← hBwIEq]; exact h2lt
                          simp only [h2lt, ↓reduceIte, ok.injEq] at h1; subst h1
                          simp [liftSymCastPlan, liftCastOp, h1lt', h2lt']
                        · have h2ge' : ¬((liftIntTy src_ty).bitWidth < (liftIntTy inner_src_ty).bitWidth) := by
                            rw [← hBwSEq, ← hBwIEq]; exact h2lt
                          simp only [h2lt, ↓reduceIte, ok.injEq] at h1; subst h1
                          simp [liftSymCastPlan, liftCastOp, h2ge']
                      · have h1ge' : ¬((liftIntTy dst_ty).bitWidth < (liftIntTy src_ty).bitWidth) := by
                          rw [← hBwDEq, ← hBwSEq]; exact h1lt
                        simp only [h1lt, ↓reduceIte, ok.injEq] at h1; subst h1
                        simp [liftSymCastPlan, liftCastOp, h1ge']
                  | Bitcast => simp only [ok.injEq] at h1; subst h1; rfl
              | Bitcast =>
                  cases inner_op with
                  | Bitcast =>
                      simp only [liftCastOp, intTy_eq_spec, bind_ok] at h1 ⊢
                      cases hsd : (liftIntTy inner_src_ty == liftIntTy dst_ty) <;>
                        (simp only [hsd, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl)
                  | ZExt | SExt | Trunc => simp only [ok.injEq] at h1; subst h1; rfl

private theorem plan_sym_cast_spec (nodes : Slice magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode)
    (op : magnetite_ir_v2.CastOp) (src_ty dst_ty : magnetite_ir_v2.IntTy) (src : Std.U32)
    (res : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymCastPlan)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.plan_sym_cast nodes op src_ty dst_ty src = ok res) :
    liftSymCastPlan res =
      planSymCast (nodes.val.map liftSymNode) (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.plan_sym_cast at h
  unfold planSymCast
  rcases ok_bind_elim h with ⟨o, ho, h1⟩
  have hoEq := get_sym_const_spec nodes src o ho
  rw [← hoEq]
  cases o with
  | some p =>
      rcases p with ⟨_, v⟩; dsimp only [liftOptConst] at h1 ⊢
      rcases ok_bind_elim h1 with ⟨folded, hfold, h2⟩
      rcases mask_val_spec dst_ty folded with ⟨mv, hmv, hmveq⟩
      rw [hmv] at h2; simp only [bind_ok, ok.injEq] at h2; subst h2
      have hfoldEq := eval_cast_v2_spec op src_ty dst_ty v folded hfold
      simp only [liftSymCastPlan, hmveq, hfoldEq]
  | none =>
      dsimp only [liftOptConst] at h1 ⊢
      have hBc : liftCastOp magnetite_ir_v2.CastOp.Bitcast = .bitcast := rfl
      rw [castOp_eq_spec, hBc] at h1; simp only [bind_ok] at h1
      cases hbc : (liftCastOp op == .bitcast) with
      | false =>
          simp only [hbc, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at h1 ⊢
          exact plan_sym_cast_node_branch_spec nodes op src_ty dst_ty src res h1
      | true =>
          simp only [hbc, ↓reduceIte, Bool.true_and] at h1 ⊢
          rw [intTy_eq_spec] at h1; simp only [bind_ok] at h1
          cases hty : (liftIntTy src_ty == liftIntTy dst_ty) with
          | true =>
              simp only [hty, ↓reduceIte, ok.injEq] at h1 ⊢; subst h1; rfl
          | false =>
              simp only [hty, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              exact plan_sym_cast_node_branch_spec nodes op src_ty dst_ty src res h1

private theorem mk_sym_cast_mono {a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena}
    {op : magnetite_ir_v2.CastOp} {src_ty dst_ty : magnetite_ir_v2.IntTy} {src idx : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.mk_sym_cast a op src_ty dst_ty src = ok (idx, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.mk_sym_cast at h
  rcases ok_bind_elim h with ⟨scp, _, h1⟩
  cases scp with
  | Existing _ => simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact Nat.le_refl _
  | Const _ _ => exact arena_intern_mono h1
  | Node _ _ _ _ => exact arena_intern_mono h1

private theorem mk_sym_cast_spec {a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena}
    {op : magnetite_ir_v2.CastOp} {src_ty dst_ty : magnetite_ir_v2.IntTy} {src idx : Std.U32}
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.mk_sym_cast a op src_ty dst_ty src = ok (idx, a'))
    (hBound : a'.nodes.val.length < 2 ^ 32) :
    (liftArena a', idx.val) = mkSymCast (liftArena a) (liftCastOp op) (liftIntTy src_ty) (liftIntTy dst_ty) src.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.mk_sym_cast at h
  simp only [vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨scp, hscp, h1⟩
  have hPlan := plan_sym_cast_spec a.nodes.slice op src_ty dst_ty src scp hscp
  unfold mkSymCast; rw [show liftArena a = a.nodes.slice.val.map liftSymNode from rfl, ← hPlan]
  cases scp with
  | Existing id => simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩; rfl
  | Const _ _ => exact arena_intern_spec h1 hBound
  | Node _ _ _ _ => exact arena_intern_spec h1 hBound

/-! ## 5. Block Symbolic Execution Refinement -/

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

private theorem bind_block_sym_params_at_len_ge (f : magnetite_ir_v2.FunctionV2) (params : Slice Std.U32) :
    ∀ (k : Nat) (i : Std.Usize) (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
      (vm vm' : Slice Std.U32) (vd vd' : Slice Bool),
      i.val + k ≤ params.val.length →
      i.val + k ≤ 4294967295 →
      (∀ sn ∈ a.nodes.val, ∀ idx ty, sn = .Param idx ty → idx.val < i.val) →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.bind_block_sym_params_at a f params i vm vd = ok (true, a', vm', vd') →
      a.nodes.val.length + k ≤ a'.nodes.val.length
  | 0, i, a, a', vm, vm', vd, vd', _, _, _, h => by
      simpa using bind_block_sym_params_at_mono f params (params.val.length - i.val) i a a' vm vm' vd vd' true rfl h
  | k + 1, i, a, a', vm, vm', vd, vd', hle, hcap, hInv, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.bind_block_sym_params_at] at h
      have hlt : ¬(i ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i2, _, h1⟩; simp only [lift, bind_ok] at h1
      split at h1
      · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
      · split at h1
        · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
        · split at h1
          · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
          · rcases ok_bind_elim h1 with ⟨it, _, h2⟩
            rcases ok_bind_elim h2 with ⟨⟨sid, a1⟩, ha1, h3⟩
            simp only [uncurry_apply_pair] at h3
            rcases ok_bind_elim h3 with ⟨vm1, _, h4⟩
            rcases ok_bind_elim h4 with ⟨vd1, _, h5⟩
            rcases ok_bind_elim h5 with ⟨i7, hi7, hrec⟩
            have hi7v : i7.val = i.val + 1 := uscalar_add_ok hi7
            have hi6v : (UScalar.cast .U32 i).val = i.val := usize_cast_u32_val (by omega)
            have hNe : ∀ sn ∈ a.nodes.val, liftSymNode sn ≠ liftSymNode (.Param (UScalar.cast .U32 i) it) := by
              intro sn hMem hEq
              cases sn with
              | Param idx ty =>
                  injection hEq with hIdx _
                  have hlt' := hInv _ hMem idx ty rfl
                  omega
              | _ => cases hEq
            have hPush := arena_intern_fresh hNe ha1
            have hInv1 : ∀ sn ∈ a1.nodes.val, ∀ idx ty, sn = .Param idx ty → idx.val < i7.val := by
              intro sn hMem idx ty hP
              rw [hPush, List.mem_append, List.mem_singleton] at hMem
              rcases hMem with hOld | rfl
              · have := hInv sn hOld idx ty hP; omega
              · injection hP with hIdx _; rw [← hIdx]; omega
            have hih := bind_block_sym_params_at_len_ge f params k i7 a1 a' vm1 vm' vd1 vd' (by omega) (by omega) hInv1 hrec
            rw [hPush] at hih; simp at hih; omega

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

private theorem bind_block_sym_args_at_spec (params arg_sids : Slice Std.U32) :
    ∀ (n : Nat) (i : Std.Usize) (vm vm' : Slice Std.U32) (vd vd' : Slice Bool),
      params.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.bind_block_sym_args_at params arg_sids i vm vd = ok (true, vm', vd') →
      bindBlockSymArgs (u32sToNatList (params.val.drop i.val)) (u32sToNatList (arg_sids.val.drop i.val))
        (u32sToNatList vm.val) vd.val = some (u32sToNatList vm'.val, vd'.val)
  | 0, i, vm, vm', vd, vd', hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.bind_block_sym_args_at] at h
      have hge : i ≥ Slice.len params := by show (Slice.len params).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, rfl⟩
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, vm, vm', vd, vd', hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.bind_block_sym_args_at] at h
      have hlt : ¬(i ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
      · rcases ok_bind_elim h with ⟨i3, hi3, h1⟩; simp only [lift, bind_ok] at h1
        have ⟨_, hgi3⟩ := slice_index_ok hi3
        have hpv : (UScalar.cast .Usize i3).val = i3.val := u32_cast_usize_val i3
        split at h1
        · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
        · split at h1
          · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
          · rcases ok_bind_elim h1 with ⟨i6, hi6, h2⟩
            rcases ok_bind_elim h2 with ⟨vm1, hvm1, h3⟩
            rcases ok_bind_elim h3 with ⟨vd1, hvd1, h4⟩
            rcases ok_bind_elim h4 with ⟨i7, hi7, hrec⟩
            have ⟨_, hgi6⟩ := slice_index_ok hi6
            have ⟨hpltVm, hvm1v⟩ := slice_update_ok hvm1; rw [hpv] at hpltVm hvm1v
            have ⟨hpltVd, hvd1v⟩ := slice_update_ok hvd1; rw [hpv] at hpltVd hvd1v
            have hi7v : i7.val = i.val + 1 := uscalar_add_ok hi7
            have hih := bind_block_sym_args_at_spec params arg_sids n i7 vm1 vm' vd1 vd' (by omega) hrec
            rw [list_drop_cons hgi3, list_drop_cons hgi6]
            simp only [u32sToNatList, List.map_cons, bindBlockSymArgs]
            have hpltVmL : i3.val < (vm.val.map (fun x : Std.U32 => x.val)).length := by simpa using hpltVm
            simp only [hpltVmL, hpltVd, decide_true, Bool.and_self, ↓reduceIte]
            have hvmSet : u32sToNatList vm1.val = (u32sToNatList vm.val).set i3.val i6.val := by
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

private theorem sym_exec_block_body_mono (m : magnetite_ir_v2.ModuleV2) (b : magnetite_ir_v2.BlockV2)
    (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
    (st : magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrSymState)
    (res : Option (alloc.vec.Vec magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymEffect × magnetite_ir_v2.magnetite_v2_validator.ir_opt.CanonTerm))
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_block_body a m b st = ok (res, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_block_body at h
  simp only [vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨⟨bi, a1, st1⟩, hbi, h1⟩
  have hm1 := (sym_exec_instrs_at_mono m b.instrs.slice b.instrs.val.length 0#usize a a1 st st1 bi (by simp) hbi).1
  cases bi with
  | false => simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact hm1
  | true =>
      simp +zetaHave only [uncurry_apply_pair, ↓reduceIte] at h1
      cases htm : b.term with
      | Trap =>
          rw [htm] at h1; dsimp only at h1
          simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact hm1
      | Jump _ _ =>
          rw [htm] at h1; dsimp only at h1
          rcases ok_bind_elim h1 with ⟨o, _, h2⟩
          cases o <;> (simp only [ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨_, rfl⟩; exact hm1)
      | Return _ =>
          rw [htm] at h1; dsimp only at h1
          simp only [lift, bind_ok] at h1
          split at h1
          · simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact hm1
          · split at h1
            · simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact hm1
            · rcases ok_bind_elim h1 with ⟨b2, _, h2⟩
              cases b2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨_, rfl⟩; exact hm1
              | true =>
                  simp only [↓reduceIte] at h2
                  rcases ok_bind_elim h2 with ⟨_, _, h3⟩
                  simp only [ok.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨_, rfl⟩; exact hm1
      | BrIf _ _ _ _ _ =>
          rw [htm] at h1; dsimp only at h1
          simp only [lift, bind_ok] at h1
          split at h1
          · simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact hm1
          · split at h1
            · simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact hm1
            · rcases ok_bind_elim h1 with ⟨b2, _, h2⟩
              cases b2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨_, rfl⟩; exact hm1
              | true =>
                  simp +zetaHave only [↓reduceIte] at h2
                  rcases ok_bind_elim h2 with ⟨_, _, h3⟩
                  rcases ok_bind_elim h3 with ⟨o1, _, h4⟩
                  cases o1 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨_, rfl⟩; exact hm1
                  | some _ =>
                      simp +zetaHave only at h4
                      rcases ok_bind_elim h4 with ⟨o2, _, h5⟩
                      cases o2 with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at h5; rcases h5 with ⟨_, rfl⟩; exact hm1
                      | some _ =>
                          rcases ok_bind_elim h5 with ⟨oc, _, h6⟩
                          cases oc with
                          | some p =>
                              rcases p with ⟨_, _⟩
                              simp +zetaHave only [uncurry_apply_pair] at h6
                              split at h6 <;> (simp only [ok.injEq, Prod.mk.injEq] at h6; rcases h6 with ⟨_, rfl⟩; exact hm1)
                          | none =>
                              dsimp only at h6
                              split at h6
                              · rcases ok_bind_elim h6 with ⟨b3, _, h7⟩
                                cases b3 <;> (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h7; rcases h7 with ⟨_, rfl⟩; exact hm1)
                              · simp only [ok.injEq, Prod.mk.injEq] at h6; rcases h6 with ⟨_, rfl⟩; exact hm1

private theorem sym_exec_block_body_spec (m : magnetite_ir_v2.ModuleV2) (b : magnetite_ir_v2.BlockV2)
    (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
    (st : magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrSymState)
    (effs : alloc.vec.Vec magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymEffect)
    (term : magnetite_ir_v2.magnetite_v2_validator.ir_opt.CanonTerm)
    (hEffEmpty : st.effects.val = [])
    (hBound : a'.nodes.val.length < 2 ^ 32)
    (hEffB : effs.val.length < 2 ^ 32)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_block_body a m b st = ok (some (effs, term), a')) :
    symExecBlockBody (liftModuleV2 m) (liftBlockV2 b) (liftArena a)
      (u32sToNatList st.val_map.val) st.val_defined.val =
      some (liftArena a', effs.val.map liftSymEffect, liftCanonTerm term) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_block_body at h
  simp only [vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨⟨bi, a1, st1⟩, hbi, h1⟩
  cases bi with
  | false => simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h1; cases h1.1
  | true =>
      simp +zetaHave only [uncurry_apply_pair, ↓reduceIte] at h1
      have hA1Eq : a1 = a' ∧ st1.effects = effs := by
        cases htm : b.term with
        | Trap =>
            rw [htm] at h1; dsimp only at h1
            simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h1; exact ⟨h1.2, h1.1.1⟩
        | Jump _ _ =>
            rw [htm] at h1; dsimp only at h1
            rcases ok_bind_elim h1 with ⟨o, _, h2⟩
            cases o with
            | none => simp only [ok.injEq, Prod.mk.injEq] at h2; cases h2.1
            | some _ => simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h2; exact ⟨h2.2, h2.1.1⟩
        | Return _ =>
            rw [htm] at h1; dsimp only at h1; simp only [lift, bind_ok] at h1
            split at h1
            · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
            · split at h1
              · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
              · rcases ok_bind_elim h1 with ⟨b2, _, h2⟩
                cases b2 with
                | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; cases h2.1
                | true =>
                    simp only [↓reduceIte] at h2
                    rcases ok_bind_elim h2 with ⟨_, _, h3⟩
                    simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h3; exact ⟨h3.2, h3.1.1⟩
        | BrIf _ _ _ _ _ =>
            rw [htm] at h1; dsimp only at h1; simp only [lift, bind_ok] at h1
            split at h1
            · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
            · split at h1
              · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
              · rcases ok_bind_elim h1 with ⟨b2, _, h2⟩
                cases b2 with
                | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; cases h2.1
                | true =>
                    simp +zetaHave only [↓reduceIte] at h2
                    rcases ok_bind_elim h2 with ⟨_, _, h3⟩
                    rcases ok_bind_elim h3 with ⟨o1, _, h4⟩
                    cases o1 with
                    | none => simp only [ok.injEq, Prod.mk.injEq] at h4; cases h4.1
                    | some _ =>
                        simp +zetaHave only at h4
                        rcases ok_bind_elim h4 with ⟨o2, _, h5⟩
                        cases o2 with
                        | none => simp only [ok.injEq, Prod.mk.injEq] at h5; cases h5.1
                        | some _ =>
                            rcases ok_bind_elim h5 with ⟨oc, _, h6⟩
                            cases oc with
                            | some p =>
                                rcases p with ⟨_, _⟩
                                simp +zetaHave only [uncurry_apply_pair] at h6
                                split at h6 <;> (simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h6; exact ⟨h6.2, h6.1.1⟩)
                            | none =>
                                dsimp only at h6
                                split at h6
                                · rcases ok_bind_elim h6 with ⟨b3, _, h7⟩
                                  cases b3 <;> (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h7; exact ⟨h7.2, h7.1.1⟩)
                                · simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h6; exact ⟨h6.2, h6.1.1⟩
      rcases hA1Eq with ⟨rfl, rfl⟩
      have hBiSpec := sym_exec_instrs_at_spec m b.instrs.slice b.instrs.val.length 0#usize a a1 st st1 (by simp) hBound hEffB hbi
      unfold symExecBlockBody
      have hBi' : symExecInstrs (liftModuleV2 m) (liftArena a) (liftBlockV2 b).instrs
          (u32sToNatList st.val_map.val) st.val_defined.val [] =
          some (liftArena a1, u32sToNatList st1.val_map.val, st1.val_defined.val, st1.effects.val.map liftSymEffect) := by
        simpa [liftBlockV2, hEffEmpty] using hBiSpec
      rw [hBi']; dsimp only
      cases htm : b.term with
      | Trap =>
          rw [htm] at h1; simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h1
          rcases h1 with ⟨⟨_, rfl⟩, _⟩; simp [liftBlockV2, htm, liftTermV2, liftCanonTerm]
      | Jump target args =>
          rw [htm] at h1; simp +zetaHave only at h1; simp only [liftBlockV2, htm, liftTermV2]
          rcases ok_bind_elim h1 with ⟨o, ho, h2⟩
          cases o with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h2; cases h2.1
          | some v4 =>
              simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h2; rcases h2 with ⟨⟨_, rfl⟩, _⟩
              rcases map_sym_ids_at_spec st1.val_map.slice st1.val_defined.slice args.slice
                  args.val.length 0#usize (alloc.vec.Vec.new Std.U32) v4 (by simp) ho with ⟨tail, hmap, hEq⟩
              have hnil : u32sToNatList (alloc.vec.Vec.new Std.U32).val = [] := rfl
              rw [hnil, List.nil_append] at hEq
              have hmap' : mapSymIds (u32sToNatList st1.val_map.val) st1.val_defined.val (u32sToNatList args.val) =
                  some (u32sToNatList v4.val) := by simpa [hEq] using hmap
              rw [hmap']; rfl
      | Return val =>
          rw [htm] at h1; simp +zetaHave only [lift, bind_ok] at h1; simp only [liftBlockV2, htm, liftTermV2]
          have hvv : (UScalar.cast .Usize val).val = val.val := u32_cast_usize_val val
          split at h1
          · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
          · split at h1
            · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
            · rcases ok_bind_elim h1 with ⟨b2, hb2, h2⟩
              have ⟨_, hgb2⟩ := vec_index_ok hb2; rw [hvv] at hgb2
              cases b2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; cases h2.1
              | true =>
                  simp only [↓reduceIte] at h2
                  rcases ok_bind_elim h2 with ⟨sv, hsv, h3⟩
                  simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h3; rcases h3 with ⟨⟨_, rfl⟩, _⟩
                  have ⟨_, hgsv⟩ := vec_index_ok hsv; rw [hvv] at hgsv
                  have hvmV : (u32sToNatList st1.val_map.val)[val.val]? = some sv.val := by
                    simp [u32sToNatList, List.getElem?_map, hgsv]
                  rw [hvmV, hgb2]; rfl
      | BrIf cond tt ta et ea =>
          rw [htm] at h1; simp +zetaHave only [lift, bind_ok] at h1; simp only [liftBlockV2, htm, liftTermV2]
          have hcv : (UScalar.cast .Usize cond).val = cond.val := u32_cast_usize_val cond
          split at h1
          · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
          · split at h1
            · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
            · rcases ok_bind_elim h1 with ⟨b2, hb2, h2⟩
              have ⟨_, hgb2⟩ := vec_index_ok hb2; rw [hcv] at hgb2
              cases b2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; cases h2.1
              | true =>
                  simp +zetaHave only [↓reduceIte] at h2
                  rcases ok_bind_elim h2 with ⟨sc, hsc, h3⟩
                  rcases ok_bind_elim h3 with ⟨oTa, hoTa, h4⟩
                  have ⟨_, hgsc⟩ := vec_index_ok hsc; rw [hcv] at hgsc
                  cases oTa with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h4; cases h4.1
                  | some v4 =>
                      simp +zetaHave only at h4
                      rcases ok_bind_elim h4 with ⟨oEa, hoEa, h5⟩
                      cases oEa with
                      | none => simp only [ok.injEq, Prod.mk.injEq] at h5; cases h5.1
                      | some v5 =>
                          rcases ok_bind_elim h5 with ⟨oc, hoc, h6⟩
                          rcases map_sym_ids_at_spec st1.val_map.slice st1.val_defined.slice ta.slice
                              ta.val.length 0#usize (alloc.vec.Vec.new Std.U32) v4 (by simp) hoTa with ⟨tTa, hmTa, hEqTa⟩
                          rcases map_sym_ids_at_spec st1.val_map.slice st1.val_defined.slice ea.slice
                              ea.val.length 0#usize (alloc.vec.Vec.new Std.U32) v5 (by simp) hoEa with ⟨tEa, hmEa, hEqEa⟩
                          have hnil : u32sToNatList (alloc.vec.Vec.new Std.U32).val = [] := rfl
                          rw [hnil, List.nil_append] at hEqTa hEqEa
                          have hmTa' : mapSymIds (u32sToNatList st1.val_map.val) st1.val_defined.val (u32sToNatList ta.val) =
                              some (u32sToNatList v4.val) := by simpa [hEqTa] using hmTa
                          have hmEa' : mapSymIds (u32sToNatList st1.val_map.val) st1.val_defined.val (u32sToNatList ea.val) =
                              some (u32sToNatList v5.val) := by simpa [hEqEa] using hmEa
                          have hvmC : (u32sToNatList st1.val_map.val)[cond.val]? = some sc.val := by
                            simp [u32sToNatList, List.getElem?_map, hgsc]
                          have hocEq := arena_get_const_spec a1 sc oc hoc
                          rw [hvmC, hgb2, hmTa', hmEa']; dsimp only; rw [← hocEq]
                          cases oc with
                          | some pc =>
                              rcases pc with ⟨ct, cv⟩; dsimp only [liftOptConst] at h6 ⊢
                              have hCnz : (cv != 0#u64) = (u64ToUInt64 cv != 0) := by
                                cases hc : (cv == 0#u64) with
                                | true => rw [beq_iff_eq.mp hc]; rfl
                                | false =>
                                    have hne : cv ≠ 0#u64 := fun he => by rw [he] at hc; cases hc
                                    have hne' : u64ToUInt64 cv ≠ 0 := fun he => hne ((u64_eq_zero_iff cv).mpr he)
                                    simp [bne, beq_false_of_ne hne, beq_false_of_ne hne']
                              simp +zetaHave only [uncurry_apply_pair] at h6
                              rw [hCnz] at h6
                              split at h6
                              · rename_i hT; simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h6
                                rcases h6 with ⟨⟨_, rfl⟩, _⟩; simp [hT, liftCanonTerm]
                              · rename_i hF; simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h6
                                rcases h6 with ⟨⟨_, rfl⟩, _⟩; simp [hF, liftCanonTerm]
                          | none =>
                              dsimp only [liftOptConst] at h6 ⊢
                              split at h6
                              · rename_i htt
                                rcases ok_bind_elim h6 with ⟨b3, hb3, h7⟩
                                have hb3Eq := vec_u32_eq_spec v4.slice v5.slice b3 hb3
                                simp only [vec_slice_val] at hb3Eq
                                cases b3 with
                                | true =>
                                    simp only [↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h7
                                    rcases h7 with ⟨⟨_, rfl⟩, _⟩; simp [htt, ← hb3Eq, liftCanonTerm]
                                | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h7
                                    rcases h7 with ⟨⟨_, rfl⟩, _⟩; simp [htt, ← hb3Eq, liftCanonTerm]
                              · rename_i hntt
                                simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h6
                                rcases h6 with ⟨⟨_, rfl⟩, _⟩
                                have hF : (tt.val == et.val) = false :=
                                  beq_false_of_ne (fun he => hntt (UScalar.eq_of_val_eq he))
                                simp [hF, liftCanonTerm]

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
      exact Nat.le_trans hm1 (sym_exec_block_body_mono m b a1 a' _ res h3)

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
      have hMono2 := sym_exec_block_body_mono m b a1 a' _ (some (effs, term)) h3
      have hBpSpec := bind_block_sym_params_at_spec f b.params.slice hPLen b.params.val.length 0#usize a a1 v0.slice s3 v1.slice s4 (by simp) (by omega) hbp
      have hBodySpec := sym_exec_block_body_spec m b a1 a' _ effs term rfl hBound hEffB h3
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
      rw [hBp']; exact hBodySpec

private theorem sym_exec_block_with_args_mono (m : magnetite_ir_v2.ModuleV2) (f : magnetite_ir_v2.FunctionV2)
    (b : magnetite_ir_v2.BlockV2) (arg_sids : Slice Std.U32)
    (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
    (res : Option (alloc.vec.Vec magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymEffect × magnetite_ir_v2.magnetite_v2_validator.ir_opt.CanonTerm))
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_block_with_args a m f b arg_sids = ok (res, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_block_with_args at h
  simp +zetaHave only [] at h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
  · rcases ok_bind_elim h with ⟨_, _, h1⟩; rcases ok_bind_elim h1 with ⟨_, _, h2⟩
    simp only [lift, bind_ok, vec_deref_eq, alloc.vec.Vec.deref_mut, uncurry_apply_pair] at h2
    rcases ok_bind_elim h2 with ⟨⟨bp, _, _⟩, _, h3⟩
    cases bp with
    | false => simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨_, rfl⟩; exact Nat.le_refl _
    | true =>
        simp only [uncurry_apply_pair, ↓reduceIte] at h3
        exact sym_exec_block_body_mono m b a a' _ res h3

private theorem sym_exec_block_with_args_spec (m : magnetite_ir_v2.ModuleV2) (f : magnetite_ir_v2.FunctionV2)
    (b : magnetite_ir_v2.BlockV2) (arg_sids : Slice Std.U32)
    (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
    (effs : alloc.vec.Vec magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymEffect)
    (term : magnetite_ir_v2.magnetite_v2_validator.ir_opt.CanonTerm)
    (hBound : a'.nodes.val.length < 2 ^ 32)
    (hEffB : effs.val.length < 2 ^ 32)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_block_with_args a m f b arg_sids = ok (some (effs, term), a')) :
    symExecBlockWithArgs (liftModuleV2 m) (liftFunctionV2 f) (liftBlockV2 b) (liftArena a) (u32sToNatList arg_sids.val) =
      some (liftArena a', effs.val.map liftSymEffect, liftCanonTerm term) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.sym_exec_block_with_args at h
  unfold symExecBlockWithArgs
  simp +zetaHave only [] at h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h; cases h.1
  · rename_i hLenEq
    have hLenEq' : b.params.val.length = arg_sids.val.length := by
      have := uscalar_bne_false hLenEq; simp at this; exact this
    have hNeF : ((liftBlockV2 b).params.length != (u32sToNatList arg_sids.val).length) = false := by
      simp [liftBlockV2, u32sToNatList, hLenEq']
    simp only [hNeF, Bool.false_eq_true, ↓reduceIte]
    rcases ok_bind_elim h with ⟨v0, hv0, h1⟩
    rcases ok_bind_elim h1 with ⟨v1, hv1, h2⟩
    have hv0v : v0.val = List.replicate f.value_types.val.length 0#u32 :=
      vec_from_elem_ok (cl := core.clone.CloneU32) (x := 0#u32) rfl hv0
    have hv1v : v1.val = List.replicate f.value_types.val.length false :=
      vec_from_elem_ok (cl := core.clone.CloneBool) (x := false) rfl hv1
    simp only [lift, bind_ok, vec_deref_eq, alloc.vec.Vec.deref_mut, uncurry_apply_pair] at h2
    rcases ok_bind_elim h2 with ⟨⟨bp, s3, s4⟩, hbp, h3⟩
    cases bp with
    | false => simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h3; cases h3.1
    | true =>
        simp only [uncurry_apply_pair, ↓reduceIte] at h3
        have hBaSpec := bind_block_sym_args_at_spec b.params.slice arg_sids b.params.val.length 0#usize v0.slice s3 v1.slice s4 (by simp) hbp
        have hBodySpec := sym_exec_block_body_spec m b a a' _ effs term rfl hBound hEffB h3
        have hRep0 : u32sToNatList v0.slice.val = List.replicate (liftFunctionV2 f).valueTypes.length 0 := by
          show u32sToNatList v0.val = _; rw [hv0v]; simp [u32sToNatList, liftFunctionV2]
        have hRepF : v1.slice.val = List.replicate (liftFunctionV2 f).valueTypes.length false := by
          show v1.val = _; rw [hv1v]; simp [liftFunctionV2]
        have hBa' : bindBlockSymArgs (liftBlockV2 b).params (u32sToNatList arg_sids.val)
            (List.replicate (liftFunctionV2 f).valueTypes.length 0) (List.replicate (liftFunctionV2 f).valueTypes.length false) =
            some (u32sToNatList s3.val, s4.val) := by
          rw [← hRep0, ← hRepF]; simpa [liftBlockV2] using hBaSpec
        rw [hBa']; exact hBodySpec

/-! ## 6. Witness-Driven CFG & Jump-Threading Validation Refinement -/

private theorem is_dead_rule_spec (rule : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptBlockRule) :
    magnetite_ir_v2.magnetite_v2_validator.ir_opt.is_dead_rule rule = ok (isDeadRule (liftOptBlockRule rule)) := by
  cases rule <;> rfl

private theorem is_entry_rule_ok_spec (rule : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptBlockRule) :
    magnetite_ir_v2.magnetite_v2_validator.ir_opt.is_entry_rule_ok rule = ok (isEntryRuleOk (liftOptBlockRule rule)) := by
  cases rule with
  | Dead => rfl
  | FoldedTrampoline => rfl
  | Live ob _ _ =>
      unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.is_entry_rule_ok isEntryRuleOk liftOptBlockRule
      simp only [ok.injEq]
      apply Bool.eq_iff_iff.mpr
      simp [beq_iff_eq, uscalar_eq_iff]

private theorem lookup_live_opt_block_spec (fc : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptFuncCert)
    (orig_block : Std.U32) (res : Option Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.lookup_live_opt_block fc orig_block = ok res) :
    res.map (fun x => x.val) = lookupLiveOptBlock (liftOptFuncCert fc) orig_block.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.lookup_live_opt_block at h
  unfold lookupLiveOptBlock liftOptFuncCert
  simp only [lift, bind_ok] at h
  have hbv : (UScalar.cast .Usize orig_block).val = orig_block.val := u32_cast_usize_val orig_block
  split at h
  · rename_i hge
    simp only [ok.injEq] at h; subst h
    have hge' : fc.blocks.val.length ≤ orig_block.val := by
      have : (alloc.vec.Vec.len fc.blocks).val ≤ (UScalar.cast .Usize orig_block).val := hge
      rw [vec_len_val, hbv] at this; exact this
    rw [List.getElem?_eq_none (by simpa using hge')]; rfl
  · rcases ok_bind_elim h with ⟨obr, hobr, h1⟩
    have ⟨_, hgob⟩ := vec_index_ok hobr; rw [hbv] at hgob
    have hGet : (fc.blocks.val.map liftOptBlockRule)[orig_block.val]? = some (liftOptBlockRule obr) := by
      simp [List.getElem?_map, hgob]
    rw [hGet]
    cases obr <;> (simp only [ok.injEq] at h1; subst h1; rfl)

private theorem resolve_edge_hops_at_mono (orig_m : magnetite_ir_v2.ModuleV2)
    (orig_f : magnetite_ir_v2.FunctionV2) (fc : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptFuncCert)
    (hops : Slice Std.U32) :
    ∀ (n : Nat) (hi : Std.Usize) (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
      (target : Std.U32) (sargs : alloc.vec.Vec Std.U32)
      (res : Option (Std.U32 × alloc.vec.Vec Std.U32)),
      hops.val.length - hi.val = n →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.resolve_edge_hops_at a orig_m orig_f fc target sargs hops hi = ok (res, a') →
      a.nodes.val.length ≤ a'.nodes.val.length
  | 0, hi, a, a', target, sargs, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.resolve_edge_hops_at] at h
      have hge : hi ≥ Slice.len hops := by show (Slice.len hops).val ≤ hi.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
  | n + 1, hi, a, a', target, sargs, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.resolve_edge_hops_at] at h
      have hlt : ¬(hi ≥ Slice.len hops) := by show ¬((Slice.len hops).val ≤ hi.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨hop, _, h1⟩
      split at h1
      · simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact Nat.le_refl _
      · simp only [lift, bind_ok] at h1
        split at h1
        · simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact Nat.le_refl _
        · split at h1
          · simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact Nat.le_refl _
          · rcases ok_bind_elim h1 with ⟨obr, _, h2⟩
            rw [is_dead_rule_spec] at h2; simp only [bind_ok] at h2
            cases hDead : isDeadRule (liftOptBlockRule obr) with
            | true => simp only [hDead, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨_, rfl⟩; exact Nat.le_refl _
            | false =>
                simp only [hDead, Bool.false_eq_true, ↓reduceIte] at h2
                rcases ok_bind_elim h2 with ⟨hop_b, _, h3⟩
                rcases ok_bind_elim h3 with ⟨⟨o, a1⟩, ha1, h4⟩
                simp only [uncurry_apply_pair] at h4
                have hm1 := sym_exec_block_with_args_mono orig_m orig_f hop_b _ a a1 o ha1
                cases o with
                | none => simp only [ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨_, rfl⟩; exact hm1
                | some p =>
                    rcases p with ⟨effs, ct⟩
                    simp only [uncurry_apply_pair] at h4
                    cases ct with
                    | BrIf _ _ _ _ _ | Return _ | Trap =>
                        simp only [ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨_, rfl⟩; exact hm1
                    | Jump next_t next_args =>
                        rw [vec_is_empty_spec] at h4; simp only [bind_ok] at h4
                        cases hEmp : effs.val.isEmpty with
                        | false => simp only [hEmp, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨_, rfl⟩; exact hm1
                        | true =>
                            simp only [hEmp, ↓reduceIte] at h4
                            rcases ok_bind_elim h4 with ⟨i3, hi3, hrec⟩
                            have hi3v : i3.val = hi.val + 1 := uscalar_add_ok hi3
                            exact Nat.le_trans hm1 (resolve_edge_hops_at_mono orig_m orig_f fc hops n i3 a1 a' next_t next_args res (by omega) hrec)

private theorem resolve_edge_hops_at_spec (orig_m : magnetite_ir_v2.ModuleV2)
    (orig_f : magnetite_ir_v2.FunctionV2) (fc : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptFuncCert)
    (hops : Slice Std.U32) :
    ∀ (n : Nat) (hi : Std.Usize) (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
      (target dest_orig : Std.U32) (sargs dest_args : alloc.vec.Vec Std.U32),
      hops.val.length - hi.val = n →
      a'.nodes.val.length < 2 ^ 32 →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.resolve_edge_hops_at a orig_m orig_f fc target sargs hops hi =
        ok (some (dest_orig, dest_args), a') →
      resolveEdgeHops (liftModuleV2 orig_m) (liftFunctionV2 orig_f) (liftOptFuncCert fc)
        (liftArena a) target.val (u32sToNatList sargs.val) (u32sToNatList (hops.val.drop hi.val)) =
        some (liftArena a', dest_orig.val, u32sToNatList dest_args.val)
  | 0, hi, a, a', target, dest_orig, sargs, dest_args, hn, _, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.resolve_edge_hops_at] at h
      have hge : hi ≥ Slice.len hops := by show (Slice.len hops).val ≤ hi.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, hi, a, a', target, dest_orig, sargs, dest_args, hn, hBound, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.resolve_edge_hops_at] at h
      have hlt : ¬(hi ≥ Slice.len hops) := by show ¬((Slice.len hops).val ≤ hi.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨hop, hhop, h1⟩
      have ⟨_, hghop⟩ := slice_index_ok hhop
      split at h1
      · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
      · rename_i hTgtEq
        have hTgtEq' : target.val = hop.val := uscalar_bne_false hTgtEq
        simp only [lift, bind_ok] at h1
        have hhv : (UScalar.cast .Usize hop).val = hop.val := u32_cast_usize_val hop
        split at h1
        · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
        · split at h1
          · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
          · rcases ok_bind_elim h1 with ⟨obr, hobr, h2⟩
            have ⟨_, hgob⟩ := vec_index_ok hobr; rw [hhv] at hgob
            rw [is_dead_rule_spec] at h2; simp only [bind_ok] at h2
            cases hDead : isDeadRule (liftOptBlockRule obr) with
            | true => simp only [hDead, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; cases h2.1
            | false =>
                simp only [hDead, Bool.false_eq_true, ↓reduceIte] at h2
                rcases ok_bind_elim h2 with ⟨hop_b, hhopb, h3⟩
                have ⟨_, hghb⟩ := vec_index_ok hhopb; rw [hhv] at hghb
                simp only [vec_deref_eq] at h3
                rcases ok_bind_elim h3 with ⟨⟨o, a1⟩, ha1, h4⟩
                simp only [uncurry_apply_pair] at h4
                cases o with
                | none => simp only [ok.injEq, Prod.mk.injEq] at h4; cases h4.1
                | some p =>
                    rcases p with ⟨effs, ct⟩
                    simp only [uncurry_apply_pair] at h4
                    cases ct with
                    | BrIf _ _ _ _ _ | Return _ | Trap =>
                        simp only [ok.injEq, Prod.mk.injEq] at h4; cases h4.1
                    | Jump next_t next_args =>
                        rw [vec_is_empty_spec] at h4; simp only [bind_ok] at h4
                        cases hEmp : effs.val.isEmpty with
                        | false => simp only [hEmp, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h4; cases h4.1
                        | true =>
                            simp only [hEmp, ↓reduceIte] at h4
                            rcases ok_bind_elim h4 with ⟨i3, hi3, hrec⟩
                            have hi3v : i3.val = hi.val + 1 := uscalar_add_ok hi3
                            have hEffNil : effs.val = [] := List.isEmpty_iff.mp hEmp
                            have hMono2 := resolve_edge_hops_at_mono orig_m orig_f fc hops n i3 a1 a' next_t next_args (some (dest_orig, dest_args)) (by omega) hrec
                            have hSym := sym_exec_block_with_args_spec orig_m orig_f hop_b sargs.slice a a1 effs (.Jump next_t next_args)
                              (by omega) (by rw [hEffNil]; simp) ha1
                            have hih := resolve_edge_hops_at_spec orig_m orig_f fc hops n i3 a1 a' next_t dest_orig next_args dest_args (by omega) hBound hrec
                            rw [list_drop_cons hghop]
                            simp only [u32sToNatList, List.map_cons, resolveEdgeHops]
                            have hNeF : (target.val != hop.val) = false := by simp [hTgtEq']
                            have hBGet : (liftFunctionV2 orig_f).blocks[hop.val]? = some (liftBlockV2 hop_b) := by
                              simp [liftFunctionV2, List.getElem?_map, hghb]
                            have hCGet : (liftOptFuncCert fc).blocks[hop.val]? = some (liftOptBlockRule obr) := by
                              simp [liftOptFuncCert, List.getElem?_map, hgob]
                            simp only [hNeF, Bool.false_eq_true, ↓reduceIte, hBGet, hCGet, hDead]
                            have hSym' : symExecBlockWithArgs (liftModuleV2 orig_m) (liftFunctionV2 orig_f) (liftBlockV2 hop_b)
                                (liftArena a) (u32sToNatList sargs.val) =
                                some (liftArena a1, [], .jump next_t.val (u32sToNatList next_args.val)) := by
                              simpa [hEffNil, liftCanonTerm, vec_slice_val] using hSym
                            simp only [u32sToNatList] at hSym'
                            rw [hSym']; dsimp only
                            simpa [u32sToNatList, hi3v] using hih

private theorem remap_orig_term_mono (orig_m : magnetite_ir_v2.ModuleV2)
    (orig_f : magnetite_ir_v2.FunctionV2) (fc : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptFuncCert)
    (orig_term : magnetite_ir_v2.magnetite_v2_validator.ir_opt.CanonTerm)
    (e1 e2 : Slice Std.U32)
    (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
    (res : Option magnetite_ir_v2.magnetite_v2_validator.ir_opt.CanonTerm)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.remap_orig_term a orig_m orig_f fc orig_term e1 e2 = ok (res, a')) :
    a.nodes.val.length ≤ a'.nodes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.remap_orig_term at h
  cases orig_term with
  | Trap =>
      rw [slice_is_empty_spec e1, slice_is_empty_spec e2] at h; simp only [bind_ok] at h
      split at h
      · split at h <;> (have hEq := ok_eq_elim h; rcases Prod.mk.inj hEq with ⟨_, rfl⟩; exact Nat.le_refl _)
      · have hEq := ok_eq_elim h; rcases Prod.mk.inj hEq with ⟨_, rfl⟩; exact Nat.le_refl _
  | Return _ =>
      rw [slice_is_empty_spec e1, slice_is_empty_spec e2] at h; simp only [bind_ok] at h
      split at h
      · split at h <;> (have hEq := ok_eq_elim h; rcases Prod.mk.inj hEq with ⟨_, rfl⟩; exact Nat.le_refl _)
      · have hEq := ok_eq_elim h; rcases Prod.mk.inj hEq with ⟨_, rfl⟩; exact Nat.le_refl _
  | Jump target args =>
      rw [slice_is_empty_spec] at h; simp only [bind_ok] at h
      cases he2 : e2.val.isEmpty with
      | false => simp only [he2, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
      | true =>
          simp only [he2, ↓reduceIte] at h
          rcases ok_bind_elim h with ⟨⟨o, a1⟩, ha1, h1⟩
          simp only [uncurry_apply_pair] at h1
          have hm1 := resolve_edge_hops_at_mono orig_m orig_f fc e1 e1.val.length 0#usize a a1 target args o (by simp) ha1
          cases o with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact hm1
          | some p =>
              rcases p with ⟨dest_orig, dest_args⟩
              simp only [uncurry_apply_pair] at h1
              rcases ok_bind_elim h1 with ⟨o1, _, h2⟩
              cases o1 <;> (simp only [ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨_, rfl⟩; exact hm1)
  | BrIf cond tt ta et ea =>
      rcases ok_bind_elim h with ⟨⟨o, a1⟩, ha1, h1⟩
      simp only [uncurry_apply_pair] at h1
      have hm1 := resolve_edge_hops_at_mono orig_m orig_f fc e1 e1.val.length 0#usize a a1 tt ta o (by simp) ha1
      cases o with
      | none => simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨_, rfl⟩; exact hm1
      | some p =>
          rcases p with ⟨tt_orig, tt_args⟩
          simp only [uncurry_apply_pair] at h1
          rcases ok_bind_elim h1 with ⟨o1, _, h2⟩
          cases o1 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨_, rfl⟩; exact hm1
          | some b =>
              rcases ok_bind_elim h2 with ⟨⟨o2, a2⟩, ha2, h3⟩
              simp only [uncurry_apply_pair] at h3
              have hm2 := resolve_edge_hops_at_mono orig_m orig_f fc e2 e2.val.length 0#usize a1 a2 et ea o2 (by simp) ha2
              have h12 := Nat.le_trans hm1 hm2
              cases o2 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨_, rfl⟩; exact h12
              | some p2 =>
                  rcases p2 with ⟨et_orig, et_args⟩
                  simp only [uncurry_apply_pair] at h3
                  rcases ok_bind_elim h3 with ⟨o3, _, h4⟩
                  cases o3 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨_, rfl⟩; exact h12
                  | some b1 =>
                      simp +zetaHave only [vec_deref_eq] at h4
                      split at h4
                      · rcases ok_bind_elim h4 with ⟨b2, _, h5⟩
                        cases b2 <;> (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h5; rcases h5 with ⟨_, rfl⟩; exact h12)
                      · simp only [ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨_, rfl⟩; exact h12

private theorem remap_orig_term_spec (orig_m : magnetite_ir_v2.ModuleV2)
    (orig_f : magnetite_ir_v2.FunctionV2) (fc : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptFuncCert)
    (orig_term mapped_term : magnetite_ir_v2.magnetite_v2_validator.ir_opt.CanonTerm)
    (e1 e2 : Slice Std.U32)
    (a a' : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena)
    (hBound : a'.nodes.val.length < 2 ^ 32)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.remap_orig_term a orig_m orig_f fc orig_term e1 e2 = ok (some mapped_term, a')) :
    remapOrigTerm (liftModuleV2 orig_m) (liftFunctionV2 orig_f) (liftOptFuncCert fc)
      (liftArena a) (liftCanonTerm orig_term) (u32sToNatList e1.val) (u32sToNatList e2.val) =
      some (liftArena a', liftCanonTerm mapped_term) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.remap_orig_term at h
  unfold remapOrigTerm
  have hE1Emp : (u32sToNatList e1.val).isEmpty = e1.val.isEmpty := by cases e1.val <;> rfl
  have hE2Emp : (u32sToNatList e2.val).isEmpty = e2.val.isEmpty := by cases e2.val <;> rfl
  cases orig_term with
  | Trap =>
      dsimp only [liftCanonTerm] at h ⊢
      rw [slice_is_empty_spec] at h; simp only [bind_ok] at h
      cases he1 : e1.val.isEmpty with
      | false => simp only [he1, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [he1, ↓reduceIte] at h
          rw [slice_is_empty_spec] at h; simp only [bind_ok] at h
          cases he2 : e2.val.isEmpty with
          | false => simp only [he2, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
          | true =>
              simp only [he2, ↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp [hE1Emp, hE2Emp, he1, he2]
  | Return val =>
      dsimp only [liftCanonTerm] at h ⊢
      rw [slice_is_empty_spec] at h; simp only [bind_ok] at h
      cases he1 : e1.val.isEmpty with
      | false => simp only [he1, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [he1, ↓reduceIte] at h
          rw [slice_is_empty_spec] at h; simp only [bind_ok] at h
          cases he2 : e2.val.isEmpty with
          | false => simp only [he2, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
          | true =>
              simp only [he2, ↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp [hE1Emp, hE2Emp, he1, he2]
  | Jump target args =>
      dsimp only [liftCanonTerm] at h ⊢
      rw [slice_is_empty_spec] at h; simp only [bind_ok] at h
      cases he2 : e2.val.isEmpty with
      | false => simp only [he2, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; cases h.1
      | true =>
          simp only [he2, ↓reduceIte] at h
          simp only [hE2Emp, he2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rcases ok_bind_elim h with ⟨⟨o, a1⟩, ha1, h1⟩
          simp only [uncurry_apply_pair] at h1
          cases o with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
          | some p =>
              rcases p with ⟨dest_orig, dest_args⟩
              simp only [uncurry_apply_pair] at h1
              rcases ok_bind_elim h1 with ⟨o1, ho1, h2⟩
              cases o1 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h2; cases h2.1
              | some b1 =>
                  simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h2
                  rcases h2 with ⟨rfl, rfl⟩
                  have hRes := resolve_edge_hops_at_spec orig_m orig_f fc e1 e1.val.length 0#usize a a1 target dest_orig args dest_args (by simp) hBound ha1
                  have hLook := lookup_live_opt_block_spec fc dest_orig (some b1) ho1
                  have h0u : (0#usize).val = 0 := rfl
                  simp only [h0u, List.drop_zero] at hRes
                  rw [hRes]; dsimp only; rw [← hLook]; rfl
  | BrIf cond tt ta et ea =>
      dsimp only [liftCanonTerm] at h ⊢
      rcases ok_bind_elim h with ⟨⟨o, a1⟩, ha1, h1⟩
      simp only [uncurry_apply_pair] at h1
      cases o with
      | none => simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
      | some p =>
          rcases p with ⟨tt_orig, tt_args⟩
          simp only [uncurry_apply_pair] at h1
          rcases ok_bind_elim h1 with ⟨o1, ho1, h2⟩
          cases o1 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h2; cases h2.1
          | some b =>
              rcases ok_bind_elim h2 with ⟨⟨o2, a2⟩, ha2, h3⟩
              simp only [uncurry_apply_pair] at h3
              have hm2 := resolve_edge_hops_at_mono orig_m orig_f fc e2 e2.val.length 0#usize a1 a2 et ea o2 (by simp) ha2
              cases o2 with
              | none => simp only [ok.injEq, Prod.mk.injEq] at h3; cases h3.1
              | some p2 =>
                  rcases p2 with ⟨et_orig, et_args⟩
                  simp only [uncurry_apply_pair] at h3
                  rcases ok_bind_elim h3 with ⟨o3, ho3, h4⟩
                  cases o3 with
                  | none => simp only [ok.injEq, Prod.mk.injEq] at h4; cases h4.1
                  | some b1 =>
                      simp +zetaHave only [vec_deref_eq] at h4
                      have hA2Eq : a2 = a' := by
                        split at h4
                        · rcases ok_bind_elim h4 with ⟨b2, _, h5⟩
                          cases b2 <;> (simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h5; exact h5.2)
                        · simp only [ok.injEq, Prod.mk.injEq] at h4; exact h4.2
                      subst hA2Eq
                      have hRes1 := resolve_edge_hops_at_spec orig_m orig_f fc e1 e1.val.length 0#usize a a1 tt tt_orig ta tt_args (by simp) (by omega) ha1
                      have hLook1 := lookup_live_opt_block_spec fc tt_orig (some b) ho1
                      have hRes2 := resolve_edge_hops_at_spec orig_m orig_f fc e2 e2.val.length 0#usize a1 a2 et et_orig ea et_args (by simp) hBound ha2
                      have hLook2 := lookup_live_opt_block_spec fc et_orig (some b1) ho3
                      have h0u : (0#usize).val = 0 := rfl
                      simp only [h0u, List.drop_zero] at hRes1 hRes2
                      rw [hRes1]; dsimp only
                      rw [← hLook1]; simp only [Option.map_some]
                      rw [hRes2]; dsimp only
                      rw [← hLook2]; simp only [Option.map_some]
                      split at h4
                      · rename_i hbb
                        rcases ok_bind_elim h4 with ⟨b2, hb2, h5⟩
                        have hb2Eq := vec_u32_eq_spec tt_args.slice et_args.slice b2 hb2
                        simp only [vec_slice_val] at hb2Eq
                        cases b2 with
                        | true =>
                            simp only [↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h5
                            rcases h5 with ⟨rfl, _⟩
                            simp [hbb, ← hb2Eq]
                        | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h5
                            rcases h5 with ⟨rfl, _⟩
                            simp [hbb, ← hb2Eq]
                      · rename_i hnbb
                        simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h4
                        rcases h4 with ⟨rfl, _⟩
                        have hF : (b.val == b1.val) = false := beq_false_of_ne (fun he => hnbb (UScalar.eq_of_val_eq he))
                        simp [hF]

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

private theorem validate_opt_live_block_spec (origM optM : magnetite_ir_v2.ModuleV2)
    (origF optF : magnetite_ir_v2.FunctionV2) (origB : magnetite_ir_v2.BlockV2)
    (fc : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptFuncCert)
    (opt_block : Std.U32) (e1 e2 : Slice Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_opt_live_block origM origF origB optM optF fc opt_block e1 e2 = ok true) :
    validateOptLiveBlock (liftModuleV2 origM) (liftFunctionV2 origF) (liftBlockV2 origB)
      (liftModuleV2 optM) (liftFunctionV2 optF) (liftOptFuncCert fc)
      opt_block.val (u32sToNatList e1.val) (u32sToNatList e2.val) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_opt_live_block at h
  simp +zetaHave only [lift, bind_ok, vec_deref_eq] at h
  have hobv : (UScalar.cast .Usize opt_block).val = opt_block.val := u32_cast_usize_val opt_block
  split at h
  · simp only [ok.injEq] at h; cases h
  · rcases ok_bind_elim h with ⟨optB, hoptB, h1⟩
    have ⟨_, hgob⟩ := vec_index_ok hoptB; rw [hobv] at hgob
    split at h1
    · simp only [ok.injEq] at h1; cases h1
    · rename_i hpEq
      have hpEq' : origB.params.val.length = optB.params.val.length := by
        have := uscalar_bne_false hpEq; simp at this; exact this
      split at h1
      · simp only [ok.injEq] at h1; cases h1
      · rename_i hpSmall
        have hpSmall' : origB.params.val.length < 4294967295 := by
          have : ¬(4294967295 ≤ (alloc.vec.Vec.len origB.params).val) := hpSmall
          simp at this; omega
        rcases ok_bind_elim h1 with ⟨bp, hbp, h2⟩
        cases bp with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h2
        | true =>
            simp only [↓reduceIte] at h2
            rcases ok_bind_elim h2 with ⟨⟨o, arena⟩, hOrig, h3⟩
            simp only [uncurry_apply_pair] at h3
            cases o with
            | none => simp only [ok.injEq, Bool.false_eq_true] at h3
            | some pOrig =>
                rcases pOrig with ⟨origEff, origTerm⟩
                simp only [uncurry_apply_pair] at h3
                rcases ok_bind_elim h3 with ⟨⟨o1, arena1⟩, hRemap, h4⟩
                simp only [uncurry_apply_pair] at h4
                cases o1 with
                | none => simp only [ok.injEq, Bool.false_eq_true] at h4
                | some mappedTerm =>
                    rcases ok_bind_elim h4 with ⟨⟨o2, arena2⟩, hOpt, h5⟩
                    simp only [uncurry_apply_pair] at h5
                    cases o2 with
                    | none => simp only [ok.injEq, Bool.false_eq_true] at h5
                    | some pOpt =>
                        rcases pOpt with ⟨optEff, optTerm⟩
                        simp +zetaHave only [uncurry_apply_pair] at h5
                        split at h5
                        · rename_i hArB
                          have hArB' : arena2.nodes.val.length < 2 ^ 32 := by
                            have : (alloc.vec.Vec.len arena2.nodes).val < 4294967295 := hArB
                            simp at this; omega
                          split at h5
                          · rename_i hEffB
                            have hEffB' : origEff.val.length < 2 ^ 32 := by
                              have : (alloc.vec.Vec.len origEff).val < 4294967295 := hEffB
                              simp at this; omega
                            rcases ok_bind_elim h5 with ⟨b1, hb1, h6⟩
                            cases b1 with
                            | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h6
                            | true =>
                                simp only [↓reduceIte] at h6
                                have hEffEq := sym_effects_eq_spec origEff.slice optEff.slice true hb1
                                simp only [vec_slice_val] at hEffEq
                                have hTermEq := canon_term_eq_spec mappedTerm optTerm true h6
                                have hOptEffLen : optEff.val.length = origEff.val.length := by
                                  have := congrArg List.length (beq_iff_eq.mp hEffEq.symm); simpa using this.symm
                                have hArMono2 := sym_exec_block_mono optM optF optB arena1 arena2 (some (optEff, optTerm)) hOpt
                                have hArMono1 := remap_orig_term_mono origM origF fc origTerm e1 e2 arena arena1 (some mappedTerm) hRemap
                                have hOrigSpec := sym_exec_block_spec origM origF origB
                                  { nodes := alloc.vec.Vec.new _ } arena origEff origTerm
                                  (by omega) (by omega) hEffB' hOrig
                                have hRemapSpec := remap_orig_term_spec origM origF fc origTerm mappedTerm e1 e2 arena arena1 (by omega) hRemap
                                have hOptSpec := sym_exec_block_spec optM optF optB
                                  arena1 arena2 optEff optTerm
                                  (by omega) hArB' (by omega) hOpt
                                have hPm : paramTypesMatch (liftFunctionV2 origF) (liftBlockV2 origB).params
                                    (liftFunctionV2 optF) (liftBlockV2 optB).params = true := by
                                  unfold paramTypesMatch
                                  have hPt := check_param_types_match_at_spec origF optF origB.params.slice optB.params.slice
                                    origB.params.val.length 0#usize (by simp) hpEq' hbp
                                  have h0u : (0#usize).val = 0 := rfl
                                  simp only [h0u, List.drop_zero, vec_slice_val] at hPt
                                  simp only [liftBlockV2, u32sToNatList, List.length_map, hpEq', beq_self_eq_true, Bool.true_and]
                                  exact hPt
                                unfold validateOptLiveBlock
                                have hOptBGet : (liftFunctionV2 optF).blocks[opt_block.val]? = some (liftBlockV2 optB) := by
                                  simp [liftFunctionV2, List.getElem?_map, hgob]
                                rw [hOptBGet]; dsimp only
                                rw [hPm]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                have hNilA : liftArena { nodes := alloc.vec.Vec.new magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode } = [] := rfl
                                rw [hNilA] at hOrigSpec
                                rw [hOrigSpec]; dsimp only
                                rw [hRemapSpec]; dsimp only
                                rw [hOptSpec]; dsimp only
                                exact Bool.and_eq_true_iff.mpr ⟨hEffEq.symm, hTermEq.symm⟩
                          · simp only [ok.injEq] at h5; cases h5
                        · simp only [ok.injEq] at h5; cases h5

private theorem slice_contains_usize_loop_spec (xs : Slice Std.U32) (target : Std.Usize) :
    ∀ (n : Nat) (i : Std.Usize) (res : Bool),
      xs.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.slice_contains_usize_loop xs target i = ok res →
      res = (u32sToNatList (xs.val.drop i.val)).contains target.val
  | 0, i, res, hn, h => by
      unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.slice_contains_usize_loop at h
      rw [loop] at h
      unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.slice_contains_usize_loop.body at h
      have hnot : ¬ (i < Slice.len xs) := by show ¬ (i.val < (Slice.len xs).val); rw [slice_len_val]; omega
      simp only [hnot, ↓reduceIte, bind_ok, ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, res, hn, h => by
      unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.slice_contains_usize_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.slice_contains_usize_loop.body at hcf
      have hlt : i < Slice.len xs := by show i.val < (Slice.len xs).val; rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨i2, hi2, hcf⟩
      simp only [lift, bind_ok] at hcf
      have ⟨_, hgi2⟩ := slice_index_ok hi2
      have hcast : (UScalar.cast .Usize i2).val = i2.val := u32_cast_usize_val i2
      rw [list_drop_cons hgi2]
      simp only [u32sToNatList, List.map_cons, List.contains_cons]
      by_cases heq : UScalar.cast .Usize i2 = target
      · have hval : target.val = i2.val := by rw [← heq, hcast]
        simp only [heq, ↓reduceIte, ok.injEq] at hcf; subst hcf
        simp only [ok.injEq] at hloop; subst hloop
        simp [hval]
      · have hneq : (target.val == i2.val) = false :=
          beq_false_of_ne (fun e => heq (UScalar.eq_of_val_eq (by rw [hcast, e])))
        simp only [heq, ↓reduceIte] at hcf
        rcases ok_bind_elim hcf with ⟨i4, hi4, hcf⟩
        simp only [ok.injEq] at hcf; subst hcf
        dsimp only at hloop
        have hi4v : i4.val = i.val + 1 := uscalar_add_ok hi4
        have hih := slice_contains_usize_loop_spec xs target n i4 res (by omega) hloop
        rw [hih, hi4v, hneq, Bool.false_or]
        rfl

private theorem slice_contains_usize_spec (xs : Slice Std.U32) (target : Std.Usize) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.slice_contains_usize xs target = ok res) :
    res = (u32sToNatList xs.val).contains target.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.slice_contains_usize at h
  have h0u : (0#usize).val = 0 := rfl
  have h1 := slice_contains_usize_loop_spec xs target xs.val.length 0#usize res (by rw [h0u]; omega) h
  simpa [h0u] using h1

private theorem is_hop_referenced_in_live_rules_loop_spec
    (fc : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptFuncCert) (bi : Std.Usize) :
    ∀ (n : Nat) (j : Std.Usize) (res : Bool),
      fc.blocks.val.length - j.val = n →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.is_hop_referenced_in_live_rules_loop fc bi j = ok res →
      res = ((fc.blocks.val.drop j.val).map liftOptBlockRule).any (fun rule =>
        match rule with
        | .live _ h1 h2 => h1.contains bi.val || h2.contains bi.val
        | _ => false)
  | 0, j, res, hn, h => by
      unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.is_hop_referenced_in_live_rules_loop at h
      rw [loop] at h
      unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.is_hop_referenced_in_live_rules_loop.body at h
      have hnot : ¬ (j < alloc.vec.Vec.len fc.blocks) := by
        show ¬ (j.val < (alloc.vec.Vec.len fc.blocks).val); simp; omega
      simp only [hnot, ↓reduceIte, bind_ok, ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, j, res, hn, h => by
      unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.is_hop_referenced_in_live_rules_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.is_hop_referenced_in_live_rules_loop.body at hcf
      have hlt : j < alloc.vec.Vec.len fc.blocks := by
        show j.val < (alloc.vec.Vec.len fc.blocks).val; simp; omega
      simp only [hlt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨obr, hobr, hcf⟩
      have ⟨_, hgob⟩ := vec_index_ok hobr
      rw [list_drop_cons hgob]
      simp only [List.map_cons, List.any_cons]
      cases obr with
      | Dead =>
          rcases ok_bind_elim hcf with ⟨j1, hj1, hcf⟩
          simp only [ok.injEq] at hcf; subst hcf
          dsimp only at hloop
          have hj1v : j1.val = j.val + 1 := uscalar_add_ok hj1
          have hih := is_hop_referenced_in_live_rules_loop_spec fc bi n j1 res (by omega) hloop
          rw [hih, hj1v]; rfl
      | FoldedTrampoline =>
          rcases ok_bind_elim hcf with ⟨j1, hj1, hcf⟩
          simp only [ok.injEq] at hcf; subst hcf
          dsimp only at hloop
          have hj1v : j1.val = j.val + 1 := uscalar_add_ok hj1
          have hih := is_hop_referenced_in_live_rules_loop_spec fc bi n j1 res (by omega) hloop
          rw [hih, hj1v]; rfl
      | Live ob h1 h2 =>
          rcases ok_bind_elim hcf with ⟨b, hb, hcf⟩
          have hbSpec := slice_contains_usize_spec (alloc.vec.Vec.deref h1) bi hb
          have h1d : (alloc.vec.Vec.deref h1).val = h1.val := by rw [vec_deref_eq]; rfl
          rw [h1d] at hbSpec
          cases b with
          | true =>
              simp only [↓reduceIte, ok.injEq] at hcf; subst hcf
              simp only [ok.injEq] at hloop; subst hloop
              simp only [liftOptBlockRule, ← hbSpec, Bool.true_or]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hcf
              rcases ok_bind_elim hcf with ⟨b1, hb1, hcf⟩
              have hb1Spec := slice_contains_usize_spec (alloc.vec.Vec.deref h2) bi hb1
              have h2d : (alloc.vec.Vec.deref h2).val = h2.val := by rw [vec_deref_eq]; rfl
              rw [h2d] at hb1Spec
              cases b1 with
              | true =>
                  simp only [↓reduceIte, ok.injEq] at hcf; subst hcf
                  simp only [ok.injEq] at hloop; subst hloop
                  simp only [liftOptBlockRule, ← hb1Spec, Bool.or_true, Bool.true_or]
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hcf
                  rcases ok_bind_elim hcf with ⟨j1, hj1, hcf⟩
                  simp only [ok.injEq] at hcf; subst hcf
                  dsimp only at hloop
                  have hj1v : j1.val = j.val + 1 := uscalar_add_ok hj1
                  have hih := is_hop_referenced_in_live_rules_loop_spec fc bi n j1 res (by omega) hloop
                  simp only [liftOptBlockRule, ← hbSpec, ← hb1Spec, Bool.false_or, hih, hj1v]

private theorem is_hop_referenced_in_live_rules_spec
    (fc : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptFuncCert) (bi : Std.Usize) {res : Bool}
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.is_hop_referenced_in_live_rules fc bi = ok res) :
    res = isHopReferencedInLiveRules (liftOptFuncCert fc) bi.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.is_hop_referenced_in_live_rules at h
  have h0u : (0#usize).val = 0 := rfl
  have h1 := is_hop_referenced_in_live_rules_loop_spec fc bi fc.blocks.val.length 0#usize res (by rw [h0u]; omega) h
  rw [h0u, List.drop_zero] at h1
  exact h1

private theorem validate_opt_block_rule_spec (origM optM : magnetite_ir_v2.ModuleV2)
    (origF optF : magnetite_ir_v2.FunctionV2) (fc : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptFuncCert)
    (bi : Std.Usize) (rule : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptBlockRule)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_opt_block_rule origM origF optM optF fc bi rule = ok true) :
    validateOptBlockRule (liftModuleV2 origM) (liftFunctionV2 origF)
      (liftModuleV2 optM) (liftFunctionV2 optF) (liftOptFuncCert fc) bi.val (liftOptBlockRule rule) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_opt_block_rule at h
  unfold validateOptBlockRule
  cases rule with
  | Dead =>
      simp only [ok.injEq] at h
      have hgt : 0 < bi.val := by
        have := of_decide_eq_true h
        exact (uscalar_lt_iff 0#usize bi).mp this
      simp [liftOptBlockRule, hgt]
  | FoldedTrampoline =>
      by_cases hgt : bi > 0#usize
      · simp only [hgt, ↓reduceIte] at h
        have hgtNat : 0 < bi.val := (uscalar_lt_iff 0#usize bi).mp hgt
        have hRef := is_hop_referenced_in_live_rules_spec fc bi h
        simp [liftOptBlockRule, hgtNat, ← hRef]
      · simp only [hgt, ↓reduceIte, ok.injEq] at h; cases h
  | Live ob h1 h2 =>
      rcases ok_bind_elim h with ⟨bv, hbv, hLive⟩
      have ⟨_, hgbv⟩ := vec_index_ok hbv
      have hBGet : (liftFunctionV2 origF).blocks[bi.val]? = some (liftBlockV2 bv) := by
        simp [liftFunctionV2, List.getElem?_map, hgbv]
      simp only [liftOptBlockRule, hBGet]
      simp only [vec_deref_eq] at hLive
      exact validate_opt_live_block_spec origM optM origF optF bv fc ob h1.slice h2.slice hLive

private theorem validate_opt_blocks_at_spec (origM optM : magnetite_ir_v2.ModuleV2)
    (origF optF : magnetite_ir_v2.FunctionV2) (fc : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptFuncCert) :
    ∀ (n : Nat) (bi : Std.Usize),
      origF.blocks.val.length - bi.val = n →
      fc.blocks.val.length = origF.blocks.val.length →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_opt_blocks_at origM origF optM optF fc bi = ok true →
      validateOptBlocksAt (liftModuleV2 origM) (liftFunctionV2 origF) (liftModuleV2 optM) (liftFunctionV2 optF)
        (liftOptFuncCert fc) bi.val ((fc.blocks.val.drop bi.val).map liftOptBlockRule) = true
  | 0, bi, hn, hlen, _ => by
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, bi, hn, hlen, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_opt_blocks_at] at h
      have hlt1 : ¬(bi ≥ alloc.vec.Vec.len origF.blocks) := by show ¬((alloc.vec.Vec.len origF.blocks).val ≤ bi.val); simp; omega
      have hlt2 : ¬(bi ≥ alloc.vec.Vec.len fc.blocks) := by show ¬((alloc.vec.Vec.len fc.blocks).val ≤ bi.val); simp; omega
      simp only [hlt1, hlt2, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨obr, hobr, h1⟩
      rcases ok_bind_elim h1 with ⟨b, hb, h2⟩
      have ⟨_, hgob⟩ := vec_index_ok hobr
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h2
      | true =>
          simp only [↓reduceIte] at h2
          rcases ok_bind_elim h2 with ⟨i2, hi2, hrec⟩
          have hi2v : i2.val = bi.val + 1 := uscalar_add_ok hi2
          have hRule := validate_opt_block_rule_spec origM optM origF optF fc bi obr hb
          have hih := validate_opt_blocks_at_spec origM optM origF optF fc n i2 (by omega) hlen hrec
          rw [list_drop_cons hgob]
          simp only [List.map_cons, validateOptBlocksAt, hRule, Bool.true_and]
          rwa [hi2v] at hih

private theorem validate_opt_funcs_at_spec (origM optM : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert) :
    ∀ (n : Nat) (fi : Std.Usize),
      origM.functions.val.length - fi.val = n →
      origM.functions.val.length = optM.functions.val.length →
      cert.funcs.val.length = origM.functions.val.length →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_opt_funcs_at origM optM cert fi = ok true →
      ((((origM.functions.val.drop fi.val).map liftFunctionV2).zip
        ((optM.functions.val.drop fi.val).map liftFunctionV2)).zip
       ((cert.funcs.val.drop fi.val).map liftOptFuncCert)).all (fun ((origF, optF), fcert) =>
        origF.paramCount == optF.paramCount &&
        origF.retTy == optF.retTy &&
        fcert.blocks.length == origF.blocks.length &&
        !origF.blocks.isEmpty &&
        !optF.blocks.isEmpty &&
        (match fcert.blocks[0]? with | some r => isEntryRuleOk r | none => false) &&
        validateOptBlocksAt (liftModuleV2 origM) origF (liftModuleV2 optM) optF fcert 0 fcert.blocks) = true
  | 0, fi, hn, _, _, _ => by
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, fi, hn, hlen1, hlen2, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_opt_funcs_at] at h
      have hlt1 : ¬(fi ≥ alloc.vec.Vec.len origM.functions) := by show ¬((alloc.vec.Vec.len origM.functions).val ≤ fi.val); simp; omega
      have hlt2 : ¬(fi ≥ alloc.vec.Vec.len optM.functions) := by show ¬((alloc.vec.Vec.len optM.functions).val ≤ fi.val); simp; omega
      have hlt3 : ¬(fi ≥ alloc.vec.Vec.len cert.funcs) := by show ¬((alloc.vec.Vec.len cert.funcs).val ≤ fi.val); simp; omega
      simp only [hlt1, hlt2, hlt3, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨origF, horigF, h1⟩
      rcases ok_bind_elim h1 with ⟨optF, hoptF, h2⟩
      rcases ok_bind_elim h2 with ⟨fcert, hfcert, h3⟩
      have ⟨_, hgf1⟩ := vec_index_ok horigF
      have ⟨_, hgf2⟩ := vec_index_ok hoptF
      have ⟨_, hgfc⟩ := vec_index_ok hfcert
      split at h3
      · simp only [ok.injEq] at h3; cases h3
      · rename_i hpcEq
        have hpcEq' : origF.param_count.val = optF.param_count.val := uscalar_bne_false hpcEq
        rw [intTy_ne_spec] at h3; simp only [bind_ok] at h3
        cases hrt : (liftIntTy origF.ret_ty == liftIntTy optF.ret_ty) with
        | false =>
            have hT : (liftIntTy origF.ret_ty != liftIntTy optF.ret_ty) = true := by simp [bne, hrt]
            simp only [hT, ↓reduceIte, ok.injEq] at h3; cases h3
        | true =>
            have hF : (liftIntTy origF.ret_ty != liftIntTy optF.ret_ty) = false := by simp [bne, hrt]
            simp only [hF, Bool.false_eq_true, ↓reduceIte] at h3
            split at h3
            · simp only [ok.injEq] at h3; cases h3
            · rename_i hblEq
              have hblEq' : fcert.blocks.val.length = origF.blocks.val.length := by
                have := uscalar_bne_false hblEq; simp at this; exact this
              rw [vec_is_empty_spec] at h3; simp only [bind_ok] at h3
              cases he1 : origF.blocks.val.isEmpty with
              | true => simp only [he1, ↓reduceIte, ok.injEq] at h3; cases h3
              | false =>
                  simp only [he1, Bool.false_eq_true, ↓reduceIte] at h3
                  rw [vec_is_empty_spec] at h3; simp only [bind_ok] at h3
                  cases he2 : optF.blocks.val.isEmpty with
                  | true => simp only [he2, ↓reduceIte, ok.injEq] at h3; cases h3
                  | false =>
                      simp only [he2, Bool.false_eq_true, ↓reduceIte] at h3
                      rcases ok_bind_elim h3 with ⟨obr0, hobr0, h4⟩
                      have ⟨_, hgob0⟩ := vec_index_ok hobr0
                      rw [is_entry_rule_ok_spec] at h4; simp only [bind_ok] at h4
                      cases hent : isEntryRuleOk (liftOptBlockRule obr0) with
                      | false => simp only [hent, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h4
                      | true =>
                          simp only [hent, ↓reduceIte] at h4
                          rcases ok_bind_elim h4 with ⟨b4, hb4, h5⟩
                          cases b4 with
                          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h5
                          | true =>
                              simp only [↓reduceIte] at h5
                              rcases ok_bind_elim h5 with ⟨i5, hi5, hrec⟩
                              have hi5v : i5.val = fi.val + 1 := uscalar_add_ok hi5
                              have hBlks := validate_opt_blocks_at_spec origM optM origF optF fcert origF.blocks.val.length 0#usize (by simp) hblEq' hb4
                              have hih := validate_opt_funcs_at_spec origM optM cert n i5 (by omega) hlen1 hlen2 hrec
                              rw [list_drop_cons hgf1, list_drop_cons hgf2, list_drop_cons hgfc]
                              simp only [List.map_cons, List.zip_cons_cons, List.all_cons]
                              have hF1 : (liftFunctionV2 origF).paramCount = origF.param_count.val := rfl
                              have hF2 : (liftFunctionV2 optF).paramCount = optF.param_count.val := rfl
                              have hR1 : (liftFunctionV2 origF).retTy = liftIntTy origF.ret_ty := rfl
                              have hR2 : (liftFunctionV2 optF).retTy = liftIntTy optF.ret_ty := rfl
                              have hB1 : (liftFunctionV2 origF).blocks = origF.blocks.val.map liftBlockV2 := rfl
                              have hB2 : (liftFunctionV2 optF).blocks = optF.blocks.val.map liftBlockV2 := rfl
                              have hFC : (liftOptFuncCert fcert).blocks = fcert.blocks.val.map liftOptBlockRule := rfl
                              have hEmp1 : (origF.blocks.val.map liftBlockV2).isEmpty = false := by
                                cases h : origF.blocks.val with | nil => simp [h] at he1 | cons _ _ => rfl
                              have hEmp2 : (optF.blocks.val.map liftBlockV2).isEmpty = false := by
                                cases h : optF.blocks.val with | nil => simp [h] at he2 | cons _ _ => rfl
                              have h0u : (0#usize).val = 0 := rfl
                              rw [h0u] at hgob0
                              have hEnt0 : (fcert.blocks.val.map liftOptBlockRule)[0]? = some (liftOptBlockRule obr0) := by
                                simp [List.getElem?_map, hgob0]
                              simp only [hF1, hF2, hR1, hR2, hB1, hB2, hFC, List.length_map, hpcEq', hrt, hblEq',
                                hEmp1, hEmp2, hEnt0, hent, beq_self_eq_true, Bool.not_false, Bool.true_and]
                              have hBlks' : validateOptBlocksAt (liftModuleV2 origM) (liftFunctionV2 origF)
                                  (liftModuleV2 optM) (liftFunctionV2 optF) (liftOptFuncCert fcert) 0
                                  (fcert.blocks.val.map liftOptBlockRule) = true := by
                                simpa using hBlks
                              rw [hBlks', Bool.true_and]
                              rwa [hi5v] at hih

/--
  **Gate 1 Aeneas Implementation Refinement Theorem (`validate_ir_opt_refines`).**

  Whenever the Charon+Aeneas-extracted Rust validator
  `magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_ir_opt` returns `ok true` on
  `(orig, opt, cert)`, the Lean 4 specification `validateIrOpt` holds on
  `(liftModuleV2 orig, liftModuleV2 opt, liftOptCert cert)`.
-/
theorem validate_ir_opt_refines (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.validate_ir_opt orig opt cert = ok true) :
    validateIrOpt (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert) = true := by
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
                split at h2
                · simp only [ok.injEq] at h2; cases h2
                · rename_i hcfEq
                  have hcfEq' : cert.funcs.val.length = orig.functions.val.length := by
                    have := uscalar_bne_false hcfEq; simp at this; exact this
                  have hVorig := validate_v2_module_spec orig true hb
                  have hVopt := validate_v2_module_spec opt true hb1
                  have hFuncs := validate_opt_funcs_at_spec orig opt cert orig.functions.val.length 0#usize (by simp) hfnEq' hcfEq' h2
                  unfold validateIrOpt
                  rw [← hVorig, ← hVopt]
                  have hm1 : (liftModuleV2 orig).memSize = orig.mem_size.val := rfl
                  have hm2 : (liftModuleV2 opt).memSize = opt.mem_size.val := rfl
                  have he1 : (liftModuleV2 orig).entryFunc = orig.entry_func.val := rfl
                  have he2 : (liftModuleV2 opt).entryFunc = opt.entry_func.val := rfl
                  have hf1 : (liftModuleV2 orig).functions = orig.functions.val.map liftFunctionV2 := rfl
                  have hf2 : (liftModuleV2 opt).functions = opt.functions.val.map liftFunctionV2 := rfl
                  have hfc : (liftOptCert cert).funcs = cert.funcs.val.map liftOptFuncCert := rfl
                  simp only [hm1, hm2, he1, he2, hf1, hf2, hfc, List.length_map, hmsEq', hefEq', hfnEq', hcfEq',
                    beq_self_eq_true, Bool.true_and]
                  have h0u : (0#usize).val = 0 := rfl
                  simp only [h0u, List.drop_zero] at hFuncs
                  exact hFuncs

/-! ## 7. Target-Independent Gate 1 Branch Provenance Extraction Refinement -/

private theorem is_brif_term_spec (term : magnetite_ir_v2.TermV2) :
    magnetite_ir_v2.magnetite_v2_validator.ir_opt.is_brif_term term = ok (isBrIfTerm (liftTermV2 term)) := by
  cases term <;> rfl

private theorem classify_orig_brif_cond_spec (origM : magnetite_ir_v2.ModuleV2)
    (origF : magnetite_ir_v2.FunctionV2) (origB : magnetite_ir_v2.BlockV2)
    (res : magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrBranchOutcome)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.classify_orig_brif_cond origM origF origB = ok (some res)) :
    classifyOrigBrIfCond (liftModuleV2 origM) (liftFunctionV2 origF) (liftBlockV2 origB) =
      some (liftIrBranchOutcome res) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.classify_orig_brif_cond at h
  unfold classifyOrigBrIfCond
  cases htm : origB.term with
  | Jump _ _ => rw [htm] at h; simp only [ok.injEq] at h; cases h
  | Trap => rw [htm] at h; simp only [ok.injEq] at h; cases h
  | Return _ => rw [htm] at h; simp only [ok.injEq] at h; cases h
  | BrIf cond tt ta et ea =>
      rw [htm] at h; simp only [liftBlockV2, htm, liftTermV2]
      rcases ok_bind_elim h with ⟨v0, hv0, h1⟩
      rcases ok_bind_elim h1 with ⟨v1, hv1, h2⟩
      have hv0v : v0.val = List.replicate origF.value_types.val.length 0#u32 :=
        vec_from_elem_ok (cl := core.clone.CloneU32) (x := 0#u32) rfl hv0
      have hv1v : v1.val = List.replicate origF.value_types.val.length false :=
        vec_from_elem_ok (cl := core.clone.CloneBool) (x := false) rfl hv1
      simp only [lift, bind_ok, vec_deref_eq, alloc.vec.Vec.deref_mut, uncurry_apply_pair] at h2
      rcases ok_bind_elim h2 with ⟨⟨bp, arena, s3, s4⟩, hbp, h3⟩
      cases bp with
      | false => simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h3; cases h3
      | true =>
          simp only [uncurry_apply_pair, ↓reduceIte] at h3
          rcases ok_bind_elim h3 with ⟨⟨b1, arena1, st⟩, hbi, h4⟩
          cases b1 with
          | false => simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h4; cases h4
          | true =>
              simp +zetaHave only [uncurry_apply_pair, ↓reduceIte] at h4
              have hcv : (UScalar.cast .Usize cond).val = cond.val := u32_cast_usize_val cond
              split at h4
              · simp only [ok.injEq] at h4; cases h4
              · split at h4
                · simp only [ok.injEq] at h4; cases h4
                · rcases ok_bind_elim h4 with ⟨b2, hb2, h5⟩
                  have ⟨_, hgb2⟩ := vec_index_ok hb2; rw [hcv] at hgb2
                  cases b2 with
                  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h5; cases h5
                  | true =>
                      simp +zetaHave only [↓reduceIte] at h5
                      rcases ok_bind_elim h5 with ⟨sc, hsc, h6⟩
                      rcases ok_bind_elim h6 with ⟨oTa, hoTa, h7⟩
                      have ⟨_, hgsc⟩ := vec_index_ok hsc; rw [hcv] at hgsc
                      cases oTa with
                      | none => simp only [ok.injEq] at h7; cases h7
                      | some v4 =>
                          simp +zetaHave only at h7
                          rcases ok_bind_elim h7 with ⟨oEa, hoEa, h8⟩
                          cases oEa with
                          | none => simp only [ok.injEq] at h8; cases h8
                          | some v5 =>
                              simp +zetaHave only [] at h8
                              split at h8
                              · simp only [ok.injEq] at h8; cases h8
                              · rename_i hArB
                                have hArB' : arena1.nodes.val.length < 4294967295 := by
                                  have : ¬(4294967295 ≤ (alloc.vec.Vec.len arena1.nodes).val) := hArB
                                  simp at this; omega
                                split at h8
                                · simp only [ok.injEq] at h8; cases h8
                                · rename_i hEffB
                                  have hEffB' : st.effects.val.length < 4294967295 := by
                                    have : ¬(4294967295 ≤ (alloc.vec.Vec.len st.effects).val) := hEffB
                                    simp at this; omega
                                  have hMono2 := (sym_exec_instrs_at_mono origM origB.instrs.slice origB.instrs.val.length 0#usize arena arena1 _ st true (by simp) hbi).1
                                  have hPLen : origB.params.val.length < 2 ^ 32 := by
                                    have hGe := bind_block_sym_params_at_len_ge origF origB.params.slice
                                      (min origB.params.val.length 4294967295) 0#usize
                                      { nodes := alloc.vec.Vec.new _ } arena v0.slice s3 v1.slice s4
                                      (by simp) (by simp) (fun _ hmem => by cases hmem) hbp
                                    have h0len : ({ nodes := alloc.vec.Vec.new magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode } : magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymArena).nodes.val.length = 0 := rfl
                                    rw [h0len] at hGe; omega
                                  have hBpSpec := bind_block_sym_params_at_spec origF origB.params.slice hPLen
                                    origB.params.val.length 0#usize { nodes := alloc.vec.Vec.new _ } arena v0.slice s3 v1.slice s4
                                    (by simp) (by omega) hbp
                                  have hBiSpec := sym_exec_instrs_at_spec origM origB.instrs.slice
                                    origB.instrs.val.length 0#usize arena arena1 _ st (by simp) (by omega) (by omega) hbi
                                  have hRep0 : u32sToNatList v0.slice.val = List.replicate (liftFunctionV2 origF).valueTypes.length 0 := by
                                    show u32sToNatList v0.val = _; rw [hv0v]; simp [u32sToNatList, liftFunctionV2]
                                  have hRepF : v1.slice.val = List.replicate (liftFunctionV2 origF).valueTypes.length false := by
                                    show v1.val = _; rw [hv1v]; simp [liftFunctionV2]
                                  have hNilA : liftArena { nodes := alloc.vec.Vec.new magnetite_ir_v2.magnetite_v2_validator.ir_opt.SymNode } = [] := rfl
                                  have h0u : (0#usize).val = 0 := rfl
                                  have hBp' : bindBlockSymParams (liftFunctionV2 origF) [] (u32sToNatList origB.params.val) 0
                                      (List.replicate (liftFunctionV2 origF).valueTypes.length 0) (List.replicate (liftFunctionV2 origF).valueTypes.length false) =
                                      some (liftArena arena, u32sToNatList s3.val, s4.val) := by
                                    rw [← hRep0, ← hRepF, ← hNilA]; simpa [h0u] using hBpSpec
                                  rw [hBp']; dsimp only
                                  have hBi' : symExecInstrs (liftModuleV2 origM) (liftArena arena) (origB.instrs.val.map liftInstrV2)
                                      (u32sToNatList s3.val) s4.val [] =
                                      some (liftArena arena1, u32sToNatList st.val_map.val, st.val_defined.val, st.effects.val.map liftSymEffect) := by
                                    simp only [h0u, List.drop_zero] at hBiSpec
                                    exact hBiSpec
                                  rw [hBi']; dsimp only
                                  rcases map_sym_ids_at_spec st.val_map.slice st.val_defined.slice ta.slice
                                      ta.val.length 0#usize (alloc.vec.Vec.new Std.U32) v4 (by simp) hoTa with ⟨_, hmTa, hEqTa⟩
                                  rcases map_sym_ids_at_spec st.val_map.slice st.val_defined.slice ea.slice
                                      ea.val.length 0#usize (alloc.vec.Vec.new Std.U32) v5 (by simp) hoEa with ⟨_, hmEa, hEqEa⟩
                                  have hnil : u32sToNatList (alloc.vec.Vec.new Std.U32).val = [] := rfl
                                  rw [hnil, List.nil_append] at hEqTa hEqEa
                                  have hmTa' : mapSymIds (u32sToNatList st.val_map.val) st.val_defined.val (u32sToNatList ta.val) =
                                      some (u32sToNatList v4.val) := by simpa [hEqTa] using hmTa
                                  have hmEa' : mapSymIds (u32sToNatList st.val_map.val) st.val_defined.val (u32sToNatList ea.val) =
                                      some (u32sToNatList v5.val) := by simpa [hEqEa] using hmEa
                                  have hvmC : (u32sToNatList st.val_map.val)[cond.val]? = some sc.val := by
                                    simp [u32sToNatList, List.getElem?_map, hgsc]
                                  rw [hvmC, hgb2, hmTa', hmEa']; dsimp only
                                  rcases ok_bind_elim h8 with ⟨oc, hoc, h9⟩
                                  have hocEq := arena_get_const_spec arena1 sc oc hoc
                                  rw [← hocEq]
                                  cases oc with
                                  | some pc =>
                                      rcases pc with ⟨ct, cv⟩
                                      simp only [liftOptConst, uncurry_apply_pair] at h9 ⊢
                                      have hCnz : (cv != 0#u64) = (u64ToUInt64 cv != 0) := by
                                        cases hc : (cv == 0#u64) with
                                        | true => rw [beq_iff_eq.mp hc]; rfl
                                        | false =>
                                            have hne : cv ≠ 0#u64 := fun he => by rw [he] at hc; cases hc
                                            have hne' : u64ToUInt64 cv ≠ 0 := fun he => hne ((u64_eq_zero_iff cv).mpr he)
                                            simp [bne, beq_false_of_ne hne, beq_false_of_ne hne']
                                      have h9' := ok_eq_elim h9
                                      injection h9' with hRes
                                      rw [← hRes, liftIrBranchOutcome, hCnz]
                                  | none =>
                                      simp +zetaHave only [liftOptConst] at h9 ⊢
                                      split at h9
                                      · rename_i htt
                                        rcases ok_bind_elim h9 with ⟨b3, hb3, h10⟩
                                        have hb3Eq := vec_u32_eq_spec v4.slice v5.slice b3 hb3
                                        simp only [vec_slice_val] at hb3Eq
                                        cases b3 with
                                        | true =>
                                            simp only [↓reduceIte, ok.injEq, Option.some.injEq] at h10; subst h10
                                            simp [htt, ← hb3Eq, liftIrBranchOutcome]
                                        | false =>
                                            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Option.some.injEq] at h10; subst h10
                                            simp [htt, ← hb3Eq, liftIrBranchOutcome]
                                      · rename_i hntt
                                        simp only [ok.injEq, Option.some.injEq] at h9; subst h9
                                        have hF : (tt.val == et.val) = false :=
                                          beq_false_of_ne (fun he => hntt (UScalar.eq_of_val_eq he))
                                        simp [hF, liftIrBranchOutcome]

private theorem classify_block_brif_rule_spec (orig : magnetite_ir_v2.ModuleV2)
    (origF : magnetite_ir_v2.FunctionV2) (origB : magnetite_ir_v2.BlockV2)
    (optF : magnetite_ir_v2.FunctionV2) (rule : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptBlockRule)
    (res : magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrBranchOutcome)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.classify_block_brif_rule orig origF origB optF rule = ok (some res)) :
    classifyBlockBrIfRule (liftModuleV2 orig) (liftFunctionV2 origF) (liftBlockV2 origB)
      (liftFunctionV2 optF) (liftOptBlockRule rule) = some (liftIrBranchOutcome res) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.classify_block_brif_rule at h
  unfold classifyBlockBrIfRule
  cases rule with
  | Dead => simp only [ok.injEq, Option.some.injEq] at h; subst h; rfl
  | FoldedTrampoline => exact classify_orig_brif_cond_spec orig origF origB res h
  | Live ob _ _ =>
      dsimp only [liftOptBlockRule]
      simp only [lift, bind_ok] at h
      have hobv : (UScalar.cast .Usize ob).val = ob.val := u32_cast_usize_val ob
      split at h
      · simp only [ok.injEq] at h; cases h
      · rcases ok_bind_elim h with ⟨bv, hbv, h1⟩
        have ⟨_, hgbv⟩ := vec_index_ok hbv; rw [hobv] at hgbv
        have hOptBGet : (liftFunctionV2 optF).blocks[ob.val]? = some (liftBlockV2 bv) := by
          simp [liftFunctionV2, List.getElem?_map, hgbv]
        rw [hOptBGet]; dsimp only
        rw [is_brif_term_spec] at h1; simp only [bind_ok] at h1
        have hTrm : (liftBlockV2 bv).term = liftTermV2 bv.term := rfl
        rw [hTrm]
        cases hbr : isBrIfTerm (liftTermV2 bv.term) with
        | true =>
            simp only [hbr, ↓reduceIte, ok.injEq, Option.some.injEq] at h1 ⊢; subst h1; rfl
        | false =>
            simp only [hbr, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            rcases ok_bind_elim h1 with ⟨o, ho, h2⟩
            cases o with
            | none => simp only [ok.injEq] at h2; cases h2
            | some ibo =>
                have hCl := classify_orig_brif_cond_spec orig origF origB ibo ho
                rw [hCl]
                cases ibo <;> (simp only [ok.injEq, Option.some.injEq] at h2; subst h2; rfl)

private theorem extract_ir_branches_blocks_at_spec (orig opt : magnetite_ir_v2.ModuleV2)
    (origF optF : magnetite_ir_v2.FunctionV2) (fc : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptFuncCert)
    (fi : Std.Usize) (hFiBound : fi.val < 2 ^ 32)
    (hOF : orig.functions.val[fi.val]? = some origF)
    (hPF : opt.functions.val[fi.val]? = some optF) :
    ∀ (n : Nat) (bi : Std.Usize)
      (out res : alloc.vec.Vec magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrBranchProvenance),
      origF.blocks.val.length - bi.val = n →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.extract_ir_branches_blocks_at orig opt fc fi bi out = ok (some res) →
      ∃ tail, extractIrBranchesBlocksAux (liftModuleV2 orig) (liftFunctionV2 origF) (liftFunctionV2 optF)
          (liftOptFuncCert fc) fi.val bi.val ((origF.blocks.val.drop bi.val).map liftBlockV2) = some tail ∧
        res.val.map liftIrBranchProvenance = out.val.map liftIrBranchProvenance ++ tail
  | 0, bi, out, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.extract_ir_branches_blocks_at] at h
      rcases ok_bind_elim h with ⟨f1, hf1, h1⟩
      rcases ok_bind_elim h1 with ⟨f2, hf2, h2⟩
      have ⟨_, hgf1⟩ := vec_index_ok hf1; rw [hOF] at hgf1; cases hgf1
      have ⟨_, hgf2⟩ := vec_index_ok hf2; rw [hPF] at hgf2; cases hgf2
      simp +zetaHave only [] at h2
      split at h2
      · simp only [ok.injEq] at h2; cases h2
      · have hge : bi ≥ alloc.vec.Vec.len origF.blocks := by show (alloc.vec.Vec.len origF.blocks).val ≤ bi.val; simp; omega
        simp only [hge, ↓reduceIte, ok.injEq, Option.some.injEq] at h2; subst h2
        rw [List.drop_eq_nil_of_le (by omega)]
        exact ⟨[], rfl, by simp⟩
  | n + 1, bi, out, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.extract_ir_branches_blocks_at] at h
      rcases ok_bind_elim h with ⟨f1, hf1, h1⟩
      rcases ok_bind_elim h1 with ⟨f2, hf2, h2⟩
      have ⟨_, hgf1⟩ := vec_index_ok hf1; rw [hOF] at hgf1; cases hgf1
      have ⟨_, hgf2⟩ := vec_index_ok hf2; rw [hPF] at hgf2; cases hgf2
      simp +zetaHave only [] at h2
      split at h2
      · simp only [ok.injEq] at h2; cases h2
      · rename_i hLenSmall
        have hLenSmall' : origF.blocks.val.length < 4294967295 := by
          have : ¬(4294967295 ≤ (alloc.vec.Vec.len origF.blocks).val) := hLenSmall
          simp at this; omega
        have hlt : ¬(bi ≥ alloc.vec.Vec.len origF.blocks) := by show ¬((alloc.vec.Vec.len origF.blocks).val ≤ bi.val); simp; omega
        simp only [hlt, ↓reduceIte] at h2
        rcases ok_bind_elim h2 with ⟨origB, horigB, h3⟩
        have ⟨_, hgob⟩ := vec_index_ok horigB
        rw [is_brif_term_spec] at h3; simp only [bind_ok] at h3
        rw [list_drop_cons hgob]
        simp only [List.map_cons, extractIrBranchesBlocksAux]
        have hTrm : (liftBlockV2 origB).term = liftTermV2 origB.term := rfl
        rw [hTrm]
        cases hbr : isBrIfTerm (liftTermV2 origB.term) with
        | false =>
            simp only [hbr, Bool.false_eq_true, Bool.not_false, ↓reduceIte] at h3 ⊢
            rcases ok_bind_elim h3 with ⟨i2, hi2, hrec⟩
            have hi2v : i2.val = bi.val + 1 := uscalar_add_ok hi2
            have hih := extract_ir_branches_blocks_at_spec orig opt origF optF fc fi hFiBound hOF hPF n i2 out res (by omega) hrec
            simpa [hi2v] using hih
        | true =>
            simp only [hbr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
            split at h3
            · simp only [ok.injEq] at h3; cases h3
            · rcases ok_bind_elim h3 with ⟨obr, hobr, h4⟩
              have ⟨_, hgobr⟩ := vec_index_ok hobr
              rcases ok_bind_elim h4 with ⟨o, ho, h5⟩
              cases o with
              | none => simp only [ok.injEq] at h5; cases h5
              | some outcome =>
                  simp only [lift, bind_ok] at h5
                  rcases ok_bind_elim h5 with ⟨out1, hout1, h6⟩
                  rcases ok_bind_elim h6 with ⟨i5, hi5, hrec⟩
                  have hi5v : i5.val = bi.val + 1 := uscalar_add_ok hi5
                  have hout1v := vec_push_ok hout1
                  have hCl := classify_block_brif_rule_spec orig origF origB optF obr outcome ho
                  rcases extract_ir_branches_blocks_at_spec orig opt origF optF fc fi hFiBound hOF hPF n i5 out1 res (by omega) hrec with ⟨tail, hTail, hResEq⟩
                  have hFcGet : (liftOptFuncCert fc).blocks[bi.val]? = some (liftOptBlockRule obr) := by
                    simp [liftOptFuncCert, List.getElem?_map, hgobr]
                  rw [hFcGet]; dsimp only; rw [hCl]; dsimp only
                  have hTail' : extractIrBranchesBlocksAux (liftModuleV2 orig) (liftFunctionV2 origF) (liftFunctionV2 optF)
                      (liftOptFuncCert fc) fi.val (bi.val + 1) ((origF.blocks.val.drop (bi.val + 1)).map liftBlockV2) = some tail := by
                    simpa [hi5v] using hTail
                  rw [hTail']; dsimp only
                  have hFiC : (UScalar.cast .U32 fi).val = fi.val := usize_cast_u32_val hFiBound
                  have hBiC : (UScalar.cast .U32 bi).val = bi.val := usize_cast_u32_val (by omega)
                  refine ⟨{ funcIdx := fi.val, origBlock := bi.val, outcome := liftIrBranchOutcome outcome } :: tail, rfl, ?_⟩
                  rw [hResEq, hout1v, List.map_append]; simp [liftIrBranchProvenance, hFiC, hBiC]

private theorem extract_ir_branches_funcs_at_spec (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (hLenBound : orig.functions.val.length < 2 ^ 32) :
    ∀ (n : Nat) (fi : Std.Usize)
      (out res : alloc.vec.Vec magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrBranchProvenance),
      orig.functions.val.length - fi.val = n →
      magnetite_ir_v2.magnetite_v2_validator.ir_opt.extract_ir_branches_funcs_at orig opt cert fi out = ok (some res) →
      ∃ tail, extractIrBranchesFuncsAux (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert)
          fi.val ((orig.functions.val.drop fi.val).map liftFunctionV2) = some tail ∧
        res.val.map liftIrBranchProvenance = out.val.map liftIrBranchProvenance ++ tail
  | 0, fi, out, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.extract_ir_branches_funcs_at] at h
      have hge : fi ≥ alloc.vec.Vec.len orig.functions := by show (alloc.vec.Vec.len orig.functions).val ≤ fi.val; simp; omega
      simp only [hge, ↓reduceIte, ok.injEq, Option.some.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨[], rfl, by simp⟩
  | n + 1, fi, out, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.ir_opt.extract_ir_branches_funcs_at] at h
      have hlt : ¬(fi ≥ alloc.vec.Vec.len orig.functions) := by show ¬((alloc.vec.Vec.len orig.functions).val ≤ fi.val); simp; omega
      simp only [hlt, ↓reduceIte] at h
      split at h
      · simp only [ok.injEq] at h; cases h
      · rename_i hltOpt
        split at h
        · simp only [ok.injEq] at h; cases h
        · rcases ok_bind_elim h with ⟨ofc, hofc, h1⟩
          rcases ok_bind_elim h1 with ⟨o, ho, h2⟩
          cases o with
          | none => simp only [ok.injEq] at h2; cases h2
          | some next_out =>
              rcases ok_bind_elim h2 with ⟨i3, hi3, hrec⟩
              have hi3v : i3.val = fi.val + 1 := uscalar_add_ok hi3
              have ⟨_, hgofc⟩ := vec_index_ok hofc
              have hFiLt1 : fi.val < orig.functions.val.length := by omega
              have hFiLt2 : fi.val < opt.functions.val.length := by
                have : ¬((alloc.vec.Vec.len opt.functions).val ≤ fi.val) := hltOpt
                simp at this; omega
              have hOF : orig.functions.val[fi.val]? = some orig.functions.val[fi.val] := List.getElem?_eq_getElem hFiLt1
              have hPF : opt.functions.val[fi.val]? = some opt.functions.val[fi.val] := List.getElem?_eq_getElem hFiLt2
              rcases extract_ir_branches_blocks_at_spec orig opt orig.functions.val[fi.val] opt.functions.val[fi.val]
                  ofc fi (by omega) hOF hPF orig.functions.val[fi.val].blocks.val.length 0#usize out next_out (by simp) ho with
                ⟨head, hHead, hNextEq⟩
              rcases extract_ir_branches_funcs_at_spec orig opt cert hLenBound n i3 next_out res (by omega) hrec with
                ⟨tail, hTail, hResEq⟩
              rw [list_drop_cons hOF]
              simp only [List.map_cons, extractIrBranchesFuncsAux]
              have hOptGet : (liftModuleV2 opt).functions[fi.val]? = some (liftFunctionV2 opt.functions.val[fi.val]) := by
                simp [liftModuleV2, List.getElem?_map, hPF]
              have hCertGet : (liftOptCert cert).funcs[fi.val]? = some (liftOptFuncCert ofc) := by
                simp [liftOptCert, List.getElem?_map, hgofc]
              rw [hOptGet, hCertGet]; dsimp only
              have hHead' : extractIrBranchesBlocksAux (liftModuleV2 orig) (liftFunctionV2 orig.functions.val[fi.val])
                  (liftFunctionV2 opt.functions.val[fi.val]) (liftOptFuncCert ofc) fi.val 0
                  (liftFunctionV2 orig.functions.val[fi.val]).blocks = some head := by
                simpa [liftFunctionV2] using hHead
              have hTail' : extractIrBranchesFuncsAux (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert)
                  (fi.val + 1) ((orig.functions.val.drop (fi.val + 1)).map liftFunctionV2) = some tail := by
                simpa [hi3v] using hTail
              rw [hHead']; dsimp only; rw [hTail']; dsimp only
              refine ⟨head ++ tail, rfl, ?_⟩
              rw [hResEq, hNextEq, List.append_assoc]

/--
  **Gate 1 Branch Provenance Extraction Aeneas Refinement Theorem (`extract_ir_branch_provenance_refines`).**

  Whenever the Charon+Aeneas-extracted Rust extractor
  `magnetite_ir_v2.magnetite_v2_validator.ir_opt.extract_ir_branch_provenance` returns
  `ok (some prov)` on `(orig, opt, cert)`, the Lean 4 specification
  `extractIrBranchProvenance` returns `some (prov.val.map liftIrBranchProvenance)`.
-/
theorem extract_ir_branch_provenance_refines (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (prov : alloc.vec.Vec magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrBranchProvenance)
    (h : magnetite_ir_v2.magnetite_v2_validator.ir_opt.extract_ir_branch_provenance orig opt cert = ok (some prov)) :
    extractIrBranchProvenance (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert) =
      some (prov.val.map liftIrBranchProvenance) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.ir_opt.extract_ir_branch_provenance at h
  rcases ok_bind_elim h with ⟨b, hb, h1⟩
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1; cases h1
  | true =>
      simp only [↓reduceIte] at h1
      split at h1
      · simp only [ok.injEq] at h1; cases h1
      · rename_i hLenSmall
        have hLenSmall' : orig.functions.val.length < 2 ^ 32 := by
          have : ¬(4294967295 ≤ (alloc.vec.Vec.len orig.functions).val) := hLenSmall
          simp at this; omega
        have hVal := validate_ir_opt_refines orig opt cert hb
        rcases extract_ir_branches_funcs_at_spec orig opt cert hLenSmall' orig.functions.val.length 0#usize
            (alloc.vec.Vec.new _) prov (by simp) h1 with ⟨tail, hTail, hResEq⟩
        have hNil : (alloc.vec.Vec.new magnetite_ir_v2.magnetite_v2_validator.ir_opt.IrBranchProvenance).val.map liftIrBranchProvenance = [] := rfl
        rw [hNil, List.nil_append] at hResEq
        unfold extractIrBranchProvenance
        rw [hVal]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simpa [liftModuleV2, hResEq] using hTail

end Magnetite.Proofs.V2IrOptRefinement
