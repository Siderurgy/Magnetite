import Magnetite.MiniIRv2.OptValidatorSpec

/-!
# Gate 1 Soundness — Verified MiniIR v2 IR Optimization Translation Validator

Proves `validateIrOpt_sound`: if `validateIrOpt orig opt = true`, then for every
function index, argument list, initial linear memory, and execution fuel budget,
`evalModuleV2 opt` produces the **exact same** outcome (including return value,
final linear memory, or exact error) as `evalModuleV2 orig`.

Zero `sorry`, zero custom axioms.
-/

namespace Magnetite.Proofs.V2OptValidator

open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator

/-! ## Section 1: Bit-level & Algebraic Properties of `MiniIR v2` Operations -/

private theorem u64_ext {a b : UInt64} (h : a.toBitVec = b.toBitVec) : a = b :=
  UInt64.eq_of_toBitVec_eq h

private theorem u32_ext {a b : UInt32} (h : a.toBitVec = b.toBitVec) : a = b :=
  UInt32.eq_of_toBitVec_eq h

private theorem maskVal_idem (ty : IntTy) (v : UInt64) :
    maskVal ty (maskVal ty v) = maskVal ty v := by
  unfold maskVal
  cases ty <;> apply u64_ext <;> simp [IntTy.mask, UInt64.toBitVec_and, BitVec.and_assoc]

private theorem maskVal_zero (ty : IntTy) : maskVal ty 0 = 0 := by
  unfold maskVal
  cases ty <;> rfl

private theorem maskVal_mask (ty : IntTy) : maskVal ty ty.mask = ty.mask := by
  unfold maskVal
  cases ty <;> rfl

private theorem maskVal_one_u32 : maskVal .u32 1 = 1 := rfl

private theorem lt_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp h).1

private theorem ite_some_eq_some {α : Type} {c : Bool} {a b : α}
    (h : (if c = true then some a else none) = some b) : c = true ∧ a = b := by
  cases c <;> simp at h
  exact ⟨rfl, h⟩

private theorem evalBinOpV2_masked (op : BinOpV2) (opTy : IntTy) (a b : UInt64) :
    maskVal (op.resultTy opTy) (evalBinOpV2 op opTy a b) = evalBinOpV2 op opTy a b := by
  unfold evalBinOpV2 BinOpV2.resultTy BinOpV2.isComparison
  cases op with
  | add => exact maskVal_idem opTy _
  | sub => exact maskVal_idem opTy _
  | and =>
      simp only [Bool.false_eq_true, ↓reduceIte, maskVal]
      apply u64_ext; ext i
      simp only [UInt64.toBitVec_and, BitVec.getElem_and]
      cases opTy.mask.toBitVec[i] <;> simp
  | or =>
      simp only [Bool.false_eq_true, ↓reduceIte, maskVal]
      apply u64_ext; ext i
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
      cases opTy.mask.toBitVec[i] <;> simp
  | xor =>
      simp only [Bool.false_eq_true, ↓reduceIte, maskVal]
      apply u64_ext; ext i
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getElem_and, BitVec.getElem_xor]
      cases opTy.mask.toBitVec[i] <;> simp
  | shl => exact maskVal_idem opTy _
  | shrU => exact maskVal_idem opTy _
  | shrS =>
      simp only [Bool.false_eq_true, ↓reduceIte, shrSVal]
      split
      · exact maskVal_idem opTy _
      · split
        · exact maskVal_idem opTy _
        · exact maskVal_idem opTy _
  | eq | ne | ltU | leU | gtU | geU | ltS | leS | gtS | geS =>
      simp only [↓reduceIte]
      split <;> rfl

private theorem evalCastV2_masked (op : CastOp) (srcTy dstTy : IntTy) (v : UInt64) :
    maskVal dstTy (evalCastV2 op srcTy dstTy v) = evalCastV2 op srcTy dstTy v := by
  cases op <;> exact maskVal_idem dstTy _

private theorem evalBinOpV2_comm (op : BinOpV2) (opTy : IntTy) (a b : UInt64)
    (hComm : isCommBinOp op = true) :
    evalBinOpV2 op opTy a b = evalBinOpV2 op opTy b a := by
  cases op <;> simp [isCommBinOp] at hComm
  · simp [evalBinOpV2, UInt64.add_comm]
  · simp only [evalBinOpV2]; apply u64_ext; simp [UInt64.toBitVec_and, BitVec.and_comm]
  · simp only [evalBinOpV2]; apply u64_ext; simp [UInt64.toBitVec_or, BitVec.or_comm]
  · simp only [evalBinOpV2]; apply u64_ext; simp [UInt64.toBitVec_xor, BitVec.xor_comm]
  · simp only [evalBinOpV2]
    by_cases h : maskVal opTy a = maskVal opTy b
    · simp [h]
    · have h' : maskVal opTy b ≠ maskVal opTy a := Ne.symm h
      simp [h, h']
  · simp only [evalBinOpV2]
    by_cases h : maskVal opTy a = maskVal opTy b
    · simp [h]
    · have h' : maskVal opTy b ≠ maskVal opTy a := Ne.symm h
      simp [h, h']

private theorem signedLt_irrefl (ty : IntTy) (a : UInt64) : signedLt ty a a = false := by
  unfold signedLt
  simp

private theorem evalBinOpV2_self_sub (opTy : IntTy) (a : UInt64) :
    evalBinOpV2 .sub opTy a a = 0 := by
  simp only [evalBinOpV2]
  have h0 : maskVal opTy a - maskVal opTy a = 0 := by
    apply u64_ext; simp
  rw [h0, maskVal_zero]

private theorem evalBinOpV2_self_xor (opTy : IntTy) (a : UInt64) :
    evalBinOpV2 .xor opTy a a = 0 := by
  simp only [evalBinOpV2]
  apply u64_ext
  simp

private theorem evalBinOpV2_self_and (opTy : IntTy) (a : UInt64) (ha : maskVal opTy a = a) :
    evalBinOpV2 .and opTy a a = a := by
  simp only [evalBinOpV2, ha]
  apply u64_ext
  simp

private theorem evalBinOpV2_self_or (opTy : IntTy) (a : UInt64) (ha : maskVal opTy a = a) :
    evalBinOpV2 .or opTy a a = a := by
  simp only [evalBinOpV2, ha]
  apply u64_ext
  simp

private theorem evalBinOpV2_add_zero (opTy : IntTy) (a b : UInt64)
    (ha : maskVal opTy a = a) (hb : maskVal opTy b = 0) :
    evalBinOpV2 .add opTy a b = a := by
  simp only [evalBinOpV2, hb, UInt64.add_zero, ha]

private theorem evalBinOpV2_sub_zero (opTy : IntTy) (a b : UInt64)
    (ha : maskVal opTy a = a) (hb : maskVal opTy b = 0) :
    evalBinOpV2 .sub opTy a b = a := by
  simp only [evalBinOpV2, hb, UInt64.sub_zero, ha]

private theorem evalBinOpV2_xor_zero (opTy : IntTy) (a b : UInt64)
    (ha : maskVal opTy a = a) (hb : maskVal opTy b = 0) :
    evalBinOpV2 .xor opTy a b = a := by
  simp only [evalBinOpV2, ha, hb]
  apply u64_ext
  simp

private theorem evalBinOpV2_or_zero (opTy : IntTy) (a b : UInt64)
    (ha : maskVal opTy a = a) (hb : maskVal opTy b = 0) :
    evalBinOpV2 .or opTy a b = a := by
  simp only [evalBinOpV2, ha, hb]
  apply u64_ext
  simp

private theorem evalBinOpV2_or_mask (opTy : IntTy) (a b : UInt64)
    (hb : maskVal opTy b = opTy.mask) :
    evalBinOpV2 .or opTy a b = opTy.mask := by
  unfold evalBinOpV2
  dsimp only
  rw [hb]
  unfold maskVal
  apply u64_ext; ext i
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
  cases opTy.mask.toBitVec[i] <;> simp

private theorem evalBinOpV2_and_zero (opTy : IntTy) (a b : UInt64)
    (hb : maskVal opTy b = 0) :
    evalBinOpV2 .and opTy a b = 0 := by
  simp only [evalBinOpV2, hb]
  apply u64_ext
  simp

private theorem evalBinOpV2_and_mask (opTy : IntTy) (a b : UInt64)
    (ha : maskVal opTy a = a) (hb : maskVal opTy b = opTy.mask) :
    evalBinOpV2 .and opTy a b = a := by
  simp only [evalBinOpV2, ha, hb]
  exact ha

private theorem evalBinOpV2_shl_zero_shift (opTy : IntTy) (a b : UInt64)
    (ha : maskVal opTy a = a) (hsh : (maskVal opTy b).toUInt32 &&& opTy.shiftMask = 0) :
    evalBinOpV2 .shl opTy a b = a := by
  simp only [evalBinOpV2, ha, hsh]
  have h0 : (0 : UInt32).toUInt64 = 0 := rfl
  rw [h0]
  have hs0 : a <<< (0 : UInt64) = a := by apply u64_ext; simp
  rw [hs0, ha]

private theorem evalBinOpV2_shrU_zero_shift (opTy : IntTy) (a b : UInt64)
    (ha : maskVal opTy a = a) (hsh : (maskVal opTy b).toUInt32 &&& opTy.shiftMask = 0) :
    evalBinOpV2 .shrU opTy a b = a := by
  simp only [evalBinOpV2, ha, hsh]
  have h0 : (0 : UInt32).toUInt64 = 0 := rfl
  rw [h0]
  have hs0 : a >>> (0 : UInt64) = a := by apply u64_ext; simp
  rw [hs0, ha]

private theorem sextToU64_mask (opTy : IntTy) (a : UInt64) :
    maskVal opTy (sextToU64 opTy a) = maskVal opTy a := by
  unfold sextToU64 maskVal
  dsimp only
  split
  · apply u64_ext; ext i
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_not,
      BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
    cases opTy.mask.toBitVec[i] <;> simp
  · exact maskVal_idem opTy a

private theorem evalBinOpV2_shrS_zero_shift (opTy : IntTy) (a b : UInt64)
    (ha : maskVal opTy a = a) (hsh : (maskVal opTy b).toUInt32 &&& opTy.shiftMask = 0) :
    evalBinOpV2 .shrS opTy a b = a := by
  unfold evalBinOpV2 shrSVal
  dsimp only
  rw [ha, hsh]
  have h0 : (0 : UInt32).toUInt64 = 0 := rfl
  rw [h0]
  simp only [beq_self_eq_true, ↓reduceIte]
  have h := sextToU64_mask opTy a
  unfold maskVal at h
  exact h.trans ha

private theorem evalBinOpV2_zero_shl (opTy : IntTy) (a b : UInt64)
    (ha : maskVal opTy a = 0) :
    evalBinOpV2 .shl opTy a b = 0 := by
  simp only [evalBinOpV2, ha]
  have h0 : (0 : UInt64) <<< ((maskVal opTy b).toUInt32 &&& opTy.shiftMask).toUInt64 = 0 := by
    apply u64_ext; simp
  rw [h0, maskVal_zero]

private theorem evalBinOpV2_zero_shrU (opTy : IntTy) (a b : UInt64)
    (ha : maskVal opTy a = 0) :
    evalBinOpV2 .shrU opTy a b = 0 := by
  simp only [evalBinOpV2, ha]
  have h0 : (0 : UInt64) >>> ((maskVal opTy b).toUInt32 &&& opTy.shiftMask).toUInt64 = 0 := by
    apply u64_ext; simp
  rw [h0, maskVal_zero]

private theorem sextToU64_zero (opTy : IntTy) : sextToU64 opTy 0 = 0 := by
  cases opTy <;> rfl

private theorem evalBinOpV2_zero_shrS (opTy : IntTy) (a b : UInt64)
    (ha : maskVal opTy a = 0) :
    evalBinOpV2 .shrS opTy a b = 0 := by
  simp only [evalBinOpV2, shrSVal, ha, sextToU64_zero]
  split
  · exact maskVal_zero opTy
  · have hns : ((0 : UInt64) &&& 0x8000000000000000 != 0) = false := rfl
    rw [hns]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : (0 : UInt64) >>> ((maskVal opTy b).toUInt32 &&& opTy.shiftMask).toUInt64 = 0 := by
      apply u64_ext; simp
    rw [h0]
    exact maskVal_zero opTy

private theorem mask_subset_of_lt (srcTy midTy : IntTy) (h : srcTy.bitWidth < midTy.bitWidth) :
    midTy.mask &&& srcTy.mask = srcTy.mask := by
  cases srcTy <;> cases midTy <;> simp [IntTy.bitWidth] at h <;> rfl

private theorem evalCastV2_trunc_ext (innerOp : CastOp) (innerSrcTy midTy : IntTy) (v : UInt64)
    (hOp : innerOp = .zext ∨ innerOp = .sext)
    (hValid : castOpValid innerOp innerSrcTy midTy = true)
    (hv : maskVal innerSrcTy v = v) :
    evalCastV2 .trunc midTy innerSrcTy (evalCastV2 innerOp innerSrcTy midTy v) = v := by
  have hLt : innerSrcTy.bitWidth < midTy.bitWidth := by
    rcases hOp with rfl | rfl <;> simpa [castOpValid] using hValid
  have hSub := mask_subset_of_lt innerSrcTy midTy hLt
  have hSubBV : midTy.mask.toBitVec &&& innerSrcTy.mask.toBitVec = innerSrcTy.mask.toBitVec := by
    simpa [UInt64.toBitVec_and] using congrArg UInt64.toBitVec hSub
  rcases hOp with rfl | rfl
  · simp only [evalCastV2, maskVal]
    have h1 : (v &&& innerSrcTy.mask) &&& midTy.mask &&& innerSrcTy.mask = v &&& innerSrcTy.mask := by
      apply u64_ext
      simp only [UInt64.toBitVec_and, BitVec.and_assoc, hSubBV, BitVec.and_self]
    rw [h1]; exact hv
  · simp only [evalCastV2, maskVal]
    have h1 : (sextToU64 innerSrcTy v &&& midTy.mask) &&& innerSrcTy.mask =
        sextToU64 innerSrcTy v &&& innerSrcTy.mask := by
      apply u64_ext
      simp only [UInt64.toBitVec_and, BitVec.and_assoc, hSubBV]
    rw [h1]
    have h2 := sextToU64_mask innerSrcTy v
    unfold maskVal at h2
    rw [h2]; exact hv

/-! ## Section 2: Symbolic Arena Invariants & Evaluation -/

/-- Exact static type of a symbolic node. -/
def symNodeTy : SymNode → IntTy
  | .const ty _ => ty
  | .param _ ty => ty
  | .effectVal _ ty => ty
  | .binary op opTy _ _ => op.resultTy opTy
  | .cast _ _ dstTy _ => dstTy

/-- Single-node well-formedness relative to prefix `nodes` up to index `bound`. -/
def SymNodeWF (nodes : List SymNode) (bound : Nat) (node : SymNode) : Prop :=
  match node with
  | .const ty val => maskVal ty val = val
  | .param _ _ => True
  | .effectVal _ _ => True
  | .binary _ opTy l r =>
      l < bound ∧ r < bound ∧
      (∃ nl, nodes[l]? = some nl ∧ symNodeTy nl = opTy) ∧
      (∃ nr, nodes[r]? = some nr ∧ symNodeTy nr = opTy)
  | .cast op srcTy dstTy s =>
      s < bound ∧ castOpValid op srcTy dstTy = true ∧
      (∃ ns, nodes[s]? = some ns ∧ symNodeTy ns = srcTy)

/-- Every node in the arena is a well-typed DAG referencing only strictly earlier indices. -/
def ArenaWF (nodes : List SymNode) : Prop :=
  ∀ i node, nodes[i]? = some node → SymNodeWF nodes i node

/-- Prefix preservation of arena extensions. -/
def ArenaExt (a b : List SymNode) : Prop :=
  a.length ≤ b.length ∧ ∀ i, i < a.length → b[i]? = a[i]?

private theorem ArenaExt.refl (a : List SymNode) : ArenaExt a a :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem ArenaExt.trans {a b c : List SymNode} (h1 : ArenaExt a b) (h2 : ArenaExt b c) :
    ArenaExt a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => by rw [h2.2 i (Nat.lt_of_lt_of_le hi h1.1), h1.2 i hi]⟩

private theorem findSymNodeAt_some {nodes : List SymNode} {target : SymNode} {i idx : Nat}
    (h : findSymNodeAt nodes target i = some idx) :
    idx < nodes.length ∧ nodes[idx]? = some target := by
  rw [findSymNodeAt_eq] at h
  split at h
  · rename_i hi
    split at h
    · rename_i heq
      cases h
      have heq' : nodes[i] = target := beq_iff_eq.mp heq
      exact ⟨hi, by simp [hi, heq']⟩
    · exact findSymNodeAt_some h
  · cases h
termination_by nodes.length - i

private theorem SymNodeWF_mono {a b : List SymNode} {bound : Nat} {node : SymNode}
    (hExt : ArenaExt a b) (hBound : bound ≤ a.length) (hWF : SymNodeWF a bound node) :
    SymNodeWF b bound node := by
  cases node with
  | const _ _ | param _ _ | effectVal _ _ => exact hWF
  | binary op opTy l r =>
      rcases hWF with ⟨hl, hr, ⟨nl, hnl, htl⟩, ⟨nr, hnr, htr⟩⟩
      exact ⟨hl, hr,
        ⟨nl, by rw [hExt.2 l (Nat.lt_of_lt_of_le hl hBound)]; exact hnl, htl⟩,
        ⟨nr, by rw [hExt.2 r (Nat.lt_of_lt_of_le hr hBound)]; exact hnr, htr⟩⟩
  | cast op srcTy dstTy s =>
      rcases hWF with ⟨hs, hval, ⟨ns, hns, hts⟩⟩
      exact ⟨hs, hval, ⟨ns, by rw [hExt.2 s (Nat.lt_of_lt_of_le hs hBound)]; exact hns, hts⟩⟩

private theorem arenaIntern_spec {nodes : List SymNode} {node : SymNode}
    (hWF : ArenaWF nodes) (hNode : SymNodeWF nodes nodes.length node) :
    let res := arenaIntern nodes node
    ArenaExt nodes res.1 ∧ ArenaWF res.1 ∧
    res.2 < res.1.length ∧ res.1[res.2]? = some node := by
  unfold arenaIntern
  cases hf : findSymNodeAt nodes node 0 with
  | some idx =>
      rcases findSymNodeAt_some hf with ⟨hLt, hGet⟩
      exact ⟨ArenaExt.refl nodes, hWF, hLt, hGet⟩
  | none =>
      have hExt : ArenaExt nodes (nodes ++ [node]) := by
        refine ⟨by simp, fun i hi => ?_⟩
        simp [List.getElem?_append_left hi]
      refine ⟨hExt, ?_, by simp, by simp⟩
      intro i nd hnd
      by_cases hi : i < nodes.length
      · rw [List.getElem?_append_left hi] at hnd
        exact SymNodeWF_mono hExt (Nat.le_of_lt hi) (hWF i nd hnd)
      · have heq : i = nodes.length := by
          have hlt := lt_of_getElem?_some hnd
          simp at hlt; omega
        subst heq
        simp at hnd
        subst hnd
        exact SymNodeWF_mono hExt (Nat.le_refl _) hNode

/-- Fuel-indexed evaluation of a symbolic node in `nodes`. -/
def evalSymNodeGas (nodes : List SymNode) (params effVals : List UInt64) :
    Nat → Nat → Option UInt64
  | 0, _ => none
  | g + 1, id =>
      match nodes[id]? with
      | none => none
      | some (.const _ val) => some val
      | some (.param idx _) => params[idx]?
      | some (.effectVal effIdx _) => effVals[effIdx]?
      | some (.binary op opTy l r) =>
          match evalSymNodeGas nodes params effVals g l, evalSymNodeGas nodes params effVals g r with
          | some lv, some rv => some (evalBinOpV2 op opTy lv rv)
          | _, _ => none
      | some (.cast op srcTy dstTy s) =>
          match evalSymNodeGas nodes params effVals g s with
          | some sv => some (evalCastV2 op srcTy dstTy sv)
          | none => none

/-- Canonical evaluation of symbolic node `id` (uses gas `id + 1`). -/
def evalSym (nodes : List SymNode) (params effVals : List UInt64) (id : Nat) : Option UInt64 :=
  evalSymNodeGas nodes params effVals (id + 1) id

private theorem evalSymNodeGas_ge (nodes : List SymNode) (params effVals : List UInt64)
    (hWF : ArenaWF nodes) :
    ∀ g1 g2 id, id < g1 → id < g2 →
      evalSymNodeGas nodes params effVals g1 id = evalSymNodeGas nodes params effVals g2 id := by
  intro g1
  induction g1 with
  | zero => intro _ _ h; omega
  | succ g1 ih =>
      intro g2 id h1 h2
      cases g2 with
      | zero => omega
      | succ g2 =>
          simp only [evalSymNodeGas]
          cases hnd : nodes[id]? with
          | none => simp
          | some nd =>
              have hnw := hWF id nd hnd
              cases nd with
              | const _ _ | param _ _ | effectVal _ _ => simp
              | binary op opTy l r =>
                  rcases hnw with ⟨hl, hr, _, _⟩
                  simp only
                  rw [ih g2 l (by omega) (by omega), ih g2 r (by omega) (by omega)]
              | cast op srcTy dstTy s =>
                  rcases hnw with ⟨hs, _, _⟩
                  simp only
                  rw [ih g2 s (by omega) (by omega)]

private theorem evalSym_const {nodes : List SymNode} {params effVals : List UInt64}
    {id : Nat} {ty : IntTy} {val : UInt64}
    (hGet : nodes[id]? = some (.const ty val)) :
    evalSym nodes params effVals id = some val := by
  simp [evalSym, evalSymNodeGas, hGet]

private theorem evalSym_param {nodes : List SymNode} {params effVals : List UInt64}
    {id idx : Nat} {ty : IntTy}
    (hGet : nodes[id]? = some (.param idx ty)) :
    evalSym nodes params effVals id = params[idx]? := by
  simp [evalSym, evalSymNodeGas, hGet]

private theorem evalSym_effectVal {nodes : List SymNode} {params effVals : List UInt64}
    {id effIdx : Nat} {ty : IntTy}
    (hGet : nodes[id]? = some (.effectVal effIdx ty)) :
    evalSym nodes params effVals id = effVals[effIdx]? := by
  simp [evalSym, evalSymNodeGas, hGet]

private theorem evalSym_binary {nodes : List SymNode} {params effVals : List UInt64}
    {id l r : Nat} {op : BinOpV2} {opTy : IntTy}
    (hWF : ArenaWF nodes) (hGet : nodes[id]? = some (.binary op opTy l r)) :
    evalSym nodes params effVals id =
      match evalSym nodes params effVals l, evalSym nodes params effVals r with
      | some lv, some rv => some (evalBinOpV2 op opTy lv rv)
      | _, _ => none := by
  rcases hWF id _ hGet with ⟨hl, hr, _, _⟩
  simp only [evalSym, evalSymNodeGas, hGet]
  rw [evalSymNodeGas_ge nodes params effVals hWF id (l + 1) l hl (by omega),
      evalSymNodeGas_ge nodes params effVals hWF id (r + 1) r hr (by omega)]
  rfl

private theorem evalSym_cast {nodes : List SymNode} {params effVals : List UInt64}
    {id s : Nat} {op : CastOp} {srcTy dstTy : IntTy}
    (hWF : ArenaWF nodes) (hGet : nodes[id]? = some (.cast op srcTy dstTy s)) :
    evalSym nodes params effVals id =
      match evalSym nodes params effVals s with
      | some sv => some (evalCastV2 op srcTy dstTy sv)
      | none => none := by
  rcases hWF id _ hGet with ⟨hs, _, _⟩
  simp only [evalSym, evalSymNodeGas, hGet]
  rw [evalSymNodeGas_ge nodes params effVals hWF id (s + 1) s hs (by omega)]
  rfl

private theorem evalSymNodeGas_ext {a b : List SymNode} {params effVals : List UInt64}
    (hWFa : ArenaWF a) (hExt : ArenaExt a b) :
    ∀ g id, id < a.length →
      evalSymNodeGas b params effVals g id = evalSymNodeGas a params effVals g id := by
  intro g
  induction g with
  | zero => intro _ _; rfl
  | succ g ih =>
      intro id hid
      simp only [evalSymNodeGas, hExt.2 id hid]
      cases hnd : a[id]? with
      | none => simp
      | some nd =>
          have hnw := hWFa id nd hnd
          cases nd with
          | const _ _ | param _ _ | effectVal _ _ => simp
          | binary op opTy l r =>
              rcases hnw with ⟨hl, hr, _, _⟩
              simp only
              rw [ih l (Nat.lt_trans hl hid), ih r (Nat.lt_trans hr hid)]
          | cast op srcTy dstTy s =>
              rcases hnw with ⟨hs, _, _⟩
              simp only
              rw [ih s (Nat.lt_trans hs hid)]

private theorem evalSym_ext {a b : List SymNode} {params effVals : List UInt64}
    (hWFa : ArenaWF a) (hExt : ArenaExt a b) {id : Nat} (hid : id < a.length) :
    evalSym b params effVals id = evalSym a params effVals id :=
  evalSymNodeGas_ext hWFa hExt (id + 1) id hid

/-- Every node that evaluates under `evalSym` (given properly masked params/effects) yields
    a canonically masked value matching `symNodeTy`. -/
private theorem evalSym_masked {nodes : List SymNode} {params effVals : List UInt64}
    (hWF : ArenaWF nodes) :
    ∀ g id nd v, nodes[id]? = some nd →
      (∀ (idx : Nat) ty w, params[idx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.param idx ty)) → maskVal ty w = w) →
      (∀ (eidx : Nat) ty w, effVals[eidx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.effectVal eidx ty)) → maskVal ty w = w) →
      evalSymNodeGas nodes params effVals g id = some v →
      maskVal (symNodeTy nd) v = v := by
  intro g
  induction g with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ g ih =>
      intro id nd v hnd hp he hv
      simp only [evalSymNodeGas, hnd] at hv
      have hnw := hWF id nd hnd
      cases nd with
      | const ty val =>
          cases hv; exact hnw
      | param idx ty =>
          exact hp idx ty v hv ⟨id, hnd⟩
      | effectVal eidx ty =>
          exact he eidx ty v hv ⟨id, hnd⟩
      | binary op opTy l r =>
          dsimp only at hv
          cases hl : evalSymNodeGas nodes params effVals g l with
          | none => rw [hl] at hv; cases hv
          | some lv =>
              cases hr : evalSymNodeGas nodes params effVals g r with
              | none => rw [hl, hr] at hv; cases hv
              | some rv =>
                  rw [hl, hr] at hv; cases hv
                  exact evalBinOpV2_masked op opTy lv rv
      | cast op srcTy dstTy s =>
          dsimp only at hv
          cases hs : evalSymNodeGas nodes params effVals g s with
          | none => rw [hs] at hv; cases hv
          | some sv =>
              rw [hs] at hv; cases hv
              exact evalCastV2_masked op srcTy dstTy sv

/-- Evaluation of symbolic nodes only depends on the prefix of `effVals` already produced. -/
private theorem evalSymNodeGas_effVals_append {nodes : List SymNode} {params effVals extra : List UInt64}
    (_hWF : ArenaWF nodes) :
    ∀ g id v, evalSymNodeGas nodes params effVals g id = some v →
      evalSymNodeGas nodes params (effVals ++ extra) g id = some v := by
  intro g
  induction g with
  | zero => intro _ _ h; cases h
  | succ g ih =>
      intro id v hv
      simp only [evalSymNodeGas] at hv ⊢
      cases hnd : nodes[id]? with
      | none => rw [hnd] at hv; cases hv
      | some nd =>
          simp only [hnd] at hv ⊢
          cases nd with
          | const _ _ | param _ _ => exact hv
          | effectVal eidx _ =>
              dsimp only at hv ⊢
              have hlt := lt_of_getElem?_some hv
              rw [List.getElem?_append_left hlt]; exact hv
          | binary op opTy l r =>
              dsimp only at hv ⊢
              cases hl : evalSymNodeGas nodes params effVals g l with
              | none => rw [hl] at hv; cases hv
              | some lv =>
                  cases hr : evalSymNodeGas nodes params effVals g r with
                  | none => rw [hl, hr] at hv; cases hv
                  | some rv =>
                      rw [hl, hr] at hv; cases hv
                      simp only [ih l lv hl, ih r rv hr]
          | cast op srcTy dstTy s =>
              dsimp only at hv ⊢
              cases hs : evalSymNodeGas nodes params effVals g s with
              | none => rw [hs] at hv; cases hv
              | some sv =>
                  rw [hs] at hv; cases hv
                  simp only [ih s sv hs]

private theorem evalSym_effVals_append {nodes : List SymNode} {params effVals extra : List UInt64}
    {id : Nat} {v : UInt64} (hWF : ArenaWF nodes)
    (hv : evalSym nodes params effVals id = some v) :
    evalSym nodes params (effVals ++ extra) id = some v :=
  evalSymNodeGas_effVals_append hWF (id + 1) id v hv

/-! ## Section 3: Soundness of `mkSymBinary` and `mkSymCast` -/

private theorem arenaGetConst_some {nodes : List SymNode} {id : Nat} {ty : IntTy} {val : UInt64}
    (h : arenaGetConst nodes id = some (ty, val)) :
    nodes[id]? = some (.const ty val) := by
  unfold arenaGetConst at h
  cases hnd : nodes[id]? with
  | none => rw [hnd] at h; cases h
  | some nd =>
      rw [hnd] at h
      cases nd with
      | const t v => cases h; rfl
      | _ => cases h

private def SymBinPlanOK (nodes : List SymNode) (params effVals : List UInt64)
    (op : BinOpV2) (opTy : IntTy) (lv rv : UInt64) : SymBinPlan → Prop
  | .existing id =>
      id < nodes.length ∧
      (∃ nd, nodes[id]? = some nd ∧ symNodeTy nd = op.resultTy opTy) ∧
      evalSym nodes params effVals id = some (evalBinOpV2 op opTy lv rv)
  | .const ty val =>
      maskVal ty val = val ∧ ty = op.resultTy opTy ∧ val = evalBinOpV2 op opTy lv rv
  | .node op' opTy' nl nr =>
      op' = op ∧ opTy' = opTy ∧
      nl < nodes.length ∧ nr < nodes.length ∧
      (∃ n, nodes[nl]? = some n ∧ symNodeTy n = opTy) ∧
      (∃ n, nodes[nr]? = some n ∧ symNodeTy n = opTy) ∧
      (match evalSym nodes params effVals nl, evalSym nodes params effVals nr with
       | some a, some b => some (evalBinOpV2 op opTy a b)
       | _, _ => none) = some (evalBinOpV2 op opTy lv rv)

private theorem planSymBinary_spec {nodes : List SymNode} {params effVals : List UInt64}
    {op : BinOpV2} {opTy : IntTy} {lhs rhs : Nat} {lv rv : UInt64}
    (hlLt : lhs < nodes.length) (hrLt : rhs < nodes.length)
    (hlTy : ∃ nl, nodes[lhs]? = some nl ∧ symNodeTy nl = opTy)
    (hrTy : ∃ nr, nodes[rhs]? = some nr ∧ symNodeTy nr = opTy)
    (hlv : evalSym nodes params effVals lhs = some lv)
    (hrv : evalSym nodes params effVals rhs = some rv)
    (hlMask : maskVal opTy lv = lv) (hrMask : maskVal opTy rv = rv) :
    SymBinPlanOK nodes params effVals op opTy lv rv (planSymBinary nodes op opTy lhs rhs) := by
  have hNodeLR : SymBinPlanOK nodes params effVals op opTy lv rv (.node op opTy lhs rhs) :=
    ⟨rfl, rfl, hlLt, hrLt, hlTy, hrTy, by rw [hlv, hrv]⟩
  have hNodeRL : isCommBinOp op = true →
      SymBinPlanOK nodes params effVals op opTy lv rv (.node op opTy rhs lhs) := fun hcomm =>
    ⟨rfl, rfl, hrLt, hlLt, hrTy, hlTy, by rw [hrv, hlv, evalBinOpV2_comm op opTy lv rv hcomm]⟩
  have hExistL : op.resultTy opTy = opTy → lv = evalBinOpV2 op opTy lv rv →
      SymBinPlanOK nodes params effVals op opTy lv rv (.existing lhs) := by
    intro hTy hEq; rcases hlTy with ⟨nl, hnl, htl⟩
    exact ⟨hlLt, ⟨nl, hnl, by rw [htl, hTy]⟩, by rw [hlv, ← hEq]⟩
  have hExistR : op.resultTy opTy = opTy → rv = evalBinOpV2 op opTy lv rv →
      SymBinPlanOK nodes params effVals op opTy lv rv (.existing rhs) := by
    intro hTy hEq; rcases hrTy with ⟨nr, hnr, htr⟩
    exact ⟨hrLt, ⟨nr, hnr, by rw [htr, hTy]⟩, by rw [hrv, ← hEq]⟩
  unfold planSymBinary
  dsimp only
  cases hlc : arenaGetConst nodes lhs with
  | some p =>
      rcases p with ⟨lty, a⟩
      have hva : lv = a := by rw [evalSym_const (arenaGetConst_some hlc)] at hlv; cases hlv; rfl
      cases hrc : arenaGetConst nodes rhs with
      | some q =>
          rcases q with ⟨rty, b⟩
          have hvb : rv = b := by rw [evalSym_const (arenaGetConst_some hrc)] at hrv; cases hrv; rfl
          exact ⟨maskVal_idem _ _, rfl, by rw [evalBinOpV2_masked, hva, hvb]⟩
      | none =>
          dsimp only
          by_cases hlrB : (lhs == rhs) = true
          · have hlr : lhs = rhs := beq_iff_eq.mp hlrB
            subst hlr; rw [hlc] at hrc; cases hrc
          · have hlrF : (lhs == rhs) = false := Bool.eq_false_iff.mpr hlrB
            rw [hlrF]; simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome, Option.isNone, Bool.and_true]
            cases hcomm : isCommBinOp op with
            | true =>
                simp only [↓reduceIte]
                have hCommEq := evalBinOpV2_comm op opTy lv rv hcomm
                cases op with
                | add =>
                    dsimp only; split
                    · rename_i hc0; exact hExistR rfl (by rw [hCommEq, evalBinOpV2_add_zero opTy rv lv hrMask (by rw [hva]; exact beq_iff_eq.mp hc0)])
                    · exact hNodeRL hcomm
                | xor =>
                    dsimp only; split
                    · rename_i hc0; exact hExistR rfl (by rw [hCommEq, evalBinOpV2_xor_zero opTy rv lv hrMask (by rw [hva]; exact beq_iff_eq.mp hc0)])
                    · exact hNodeRL hcomm
                | or =>
                    dsimp only; split
                    · rename_i hc0; exact hExistR rfl (by rw [hCommEq, evalBinOpV2_or_zero opTy rv lv hrMask (by rw [hva]; exact beq_iff_eq.mp hc0)])
                    · split
                      · rename_i hcm; exact ⟨maskVal_mask opTy, rfl, by rw [hCommEq, evalBinOpV2_or_mask opTy rv lv (by rw [hva]; exact beq_iff_eq.mp hcm)]⟩
                      · exact hNodeRL hcomm
                | and =>
                    dsimp only; split
                    · rename_i hc0; exact ⟨maskVal_zero opTy, rfl, by rw [hCommEq, evalBinOpV2_and_zero opTy rv lv (by rw [hva]; exact beq_iff_eq.mp hc0)]⟩
                    · split
                      · rename_i hcm; exact hExistR rfl (by rw [hCommEq, evalBinOpV2_and_mask opTy rv lv hrMask (by rw [hva]; exact beq_iff_eq.mp hcm)])
                      · exact hNodeRL hcomm
                | eq | ne => exact hNodeRL hcomm
                | _ => simp [isCommBinOp] at hcomm
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                split
                · rename_i hc0
                  have hma : maskVal opTy lv = 0 := by rw [hva]; exact beq_iff_eq.mp hc0
                  cases op with
                  | shl => exact ⟨maskVal_zero opTy, rfl, by rw [evalBinOpV2_zero_shl opTy lv rv hma]⟩
                  | shrU => exact ⟨maskVal_zero opTy, rfl, by rw [evalBinOpV2_zero_shrU opTy lv rv hma]⟩
                  | shrS => exact ⟨maskVal_zero opTy, rfl, by rw [evalBinOpV2_zero_shrS opTy lv rv hma]⟩
                  | _ => exact hNodeLR
                · exact hNodeLR
  | none =>
      dsimp only
      by_cases hlrB : (lhs == rhs) = true
      · rw [hlrB]; simp only [↓reduceIte]
        have hlr : lhs = rhs := beq_iff_eq.mp hlrB
        subst hlr
        have hvEq : lv = rv := by rw [hlv] at hrv; cases hrv; rfl
        subst hvEq
        cases op with
        | sub => exact ⟨maskVal_zero opTy, rfl, (evalBinOpV2_self_sub opTy lv).symm⟩
        | xor => exact ⟨maskVal_zero opTy, rfl, (evalBinOpV2_self_xor opTy lv).symm⟩
        | and => exact hExistL rfl (evalBinOpV2_self_and opTy lv hlMask).symm
        | or => exact hExistL rfl (evalBinOpV2_self_or opTy lv hlMask).symm
        | eq => exact ⟨maskVal_one_u32, rfl, by simp [evalBinOpV2]⟩
        | leU => exact ⟨maskVal_one_u32, rfl, by simp [evalBinOpV2]⟩
        | geU => exact ⟨maskVal_one_u32, rfl, by simp [evalBinOpV2]⟩
        | leS => exact ⟨maskVal_one_u32, rfl, by simp [evalBinOpV2, signedLt_irrefl]⟩
        | geS => exact ⟨maskVal_one_u32, rfl, by simp [evalBinOpV2, signedLt_irrefl]⟩
        | ne => exact ⟨maskVal_zero .u32, rfl, by simp [evalBinOpV2]⟩
        | ltU => exact ⟨maskVal_zero .u32, rfl, by simp [evalBinOpV2]⟩
        | gtU => exact ⟨maskVal_zero .u32, rfl, by simp [evalBinOpV2]⟩
        | ltS => exact ⟨maskVal_zero .u32, rfl, by simp [evalBinOpV2, signedLt_irrefl]⟩
        | gtS => exact ⟨maskVal_zero .u32, rfl, by simp [evalBinOpV2, signedLt_irrefl]⟩
        | add | shl | shrU | shrS =>
            simp only [Option.isSome, Bool.and_false, Bool.false_and]
            exact hNodeLR
      · have hlrF : (lhs == rhs) = false := Bool.eq_false_iff.mpr hlrB
        rw [hlrF]; simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome, Bool.and_false, Bool.false_and]
        cases hrc : arenaGetConst nodes rhs with
        | none => exact hNodeLR
        | some q =>
            rcases q with ⟨rty, b⟩
            have hvb : rv = b := by rw [evalSym_const (arenaGetConst_some hrc)] at hrv; cases hrv; rfl
            dsimp only
            cases op with
            | add =>
                dsimp only; split
                · rename_i hc0; exact hExistL rfl (evalBinOpV2_add_zero opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hc0)).symm
                · exact hNodeLR
            | sub =>
                dsimp only; split
                · rename_i hc0; exact hExistL rfl (evalBinOpV2_sub_zero opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hc0)).symm
                · exact hNodeLR
            | xor =>
                dsimp only; split
                · rename_i hc0; exact hExistL rfl (evalBinOpV2_xor_zero opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hc0)).symm
                · exact hNodeLR
            | or =>
                dsimp only; split
                · rename_i hc0; exact hExistL rfl (evalBinOpV2_or_zero opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hc0)).symm
                · split
                  · rename_i hcm; exact ⟨maskVal_mask opTy, rfl, (evalBinOpV2_or_mask opTy lv rv (by rw [hvb]; exact beq_iff_eq.mp hcm)).symm⟩
                  · exact hNodeLR
            | and =>
                dsimp only; split
                · rename_i hc0; exact ⟨maskVal_zero opTy, rfl, (evalBinOpV2_and_zero opTy lv rv (by rw [hvb]; exact beq_iff_eq.mp hc0)).symm⟩
                · split
                  · rename_i hcm; exact hExistL rfl (evalBinOpV2_and_mask opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hcm)).symm
                  · exact hNodeLR
            | shl =>
                dsimp only; split
                · rename_i hsh0; exact hExistL rfl (evalBinOpV2_shl_zero_shift opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hsh0)).symm
                · exact hNodeLR
            | shrU =>
                dsimp only; split
                · rename_i hsh0; exact hExistL rfl (evalBinOpV2_shrU_zero_shift opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hsh0)).symm
                · exact hNodeLR
            | shrS =>
                dsimp only; split
                · rename_i hsh0; exact hExistL rfl (evalBinOpV2_shrS_zero_shift opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hsh0)).symm
                · exact hNodeLR
            | eq | ne | ltU | leU | gtU | geU | ltS | leS | gtS | geS => exact hNodeLR

private theorem mkSymBinary_spec {nodes : List SymNode} {params effVals : List UInt64}
    {op : BinOpV2} {opTy : IntTy} {lhs rhs : Nat} {lv rv : UInt64}
    (hWF : ArenaWF nodes)
    (hlLt : lhs < nodes.length) (hrLt : rhs < nodes.length)
    (hlTy : ∃ nl, nodes[lhs]? = some nl ∧ symNodeTy nl = opTy)
    (hrTy : ∃ nr, nodes[rhs]? = some nr ∧ symNodeTy nr = opTy)
    (hlv : evalSym nodes params effVals lhs = some lv)
    (hrv : evalSym nodes params effVals rhs = some rv)
    (hlMask : maskVal opTy lv = lv) (hrMask : maskVal opTy rv = rv) :
    let res := mkSymBinary nodes op opTy lhs rhs
    ArenaExt nodes res.1 ∧ ArenaWF res.1 ∧ res.2 < res.1.length ∧
    (∃ nd, res.1[res.2]? = some nd ∧ symNodeTy nd = op.resultTy opTy) ∧
    evalSym res.1 params effVals res.2 = some (evalBinOpV2 op opTy lv rv) := by
  have hP := planSymBinary_spec (op := op) (opTy := opTy) hlLt hrLt hlTy hrTy hlv hrv hlMask hrMask
  unfold mkSymBinary
  cases hp : planSymBinary nodes op opTy lhs rhs with
  | existing id =>
      rw [hp] at hP
      rcases hP with ⟨hlt, hty, hev⟩
      exact ⟨ArenaExt.refl nodes, hWF, hlt, hty, hev⟩
  | const ty val =>
      rw [hp] at hP
      rcases hP with ⟨hM, hTy, hVal⟩
      rcases arenaIntern_spec hWF (node := .const ty val) hM with ⟨hExt, hWF', hLt, hGet⟩
      exact ⟨hExt, hWF', hLt, ⟨.const ty val, hGet, hTy⟩, by rw [evalSym_const hGet, hVal]⟩
  | node op' opTy' nl nr =>
      rw [hp] at hP
      rcases hP with ⟨hOpEq, hTyEq, hnl, hnr, htnl, htnr, hEv⟩
      subst hOpEq; subst hTyEq
      rcases arenaIntern_spec hWF (node := .binary op' opTy' nl nr) ⟨hnl, hnr, htnl, htnr⟩ with ⟨hExt, hWF', hLt, hGet⟩
      refine ⟨hExt, hWF', hLt, ⟨.binary op' opTy' nl nr, hGet, rfl⟩, ?_⟩
      rw [evalSym_binary hWF' hGet, evalSym_ext hWF hExt hnl, evalSym_ext hWF hExt hnr]
      exact hEv

private theorem mkSymCast_spec {nodes : List SymNode} {params effVals : List UInt64}
    {op : CastOp} {srcTy dstTy : IntTy} {src : Nat} {sv : UInt64}
    (hWF : ArenaWF nodes)
    (hValid : castOpValid op srcTy dstTy = true)
    (hsLt : src < nodes.length)
    (hsTy : ∃ ns, nodes[src]? = some ns ∧ symNodeTy ns = srcTy)
    (hsv : evalSym nodes params effVals src = some sv)
    (hsMask : maskVal srcTy sv = sv)
    (hParamMask : ∀ (idx : Nat) ty w, params[idx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.param idx ty)) → maskVal ty w = w)
    (hEffMask : ∀ (eidx : Nat) ty w, effVals[eidx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.effectVal eidx ty)) → maskVal ty w = w) :
    let res := mkSymCast nodes op srcTy dstTy src
    ArenaExt nodes res.1 ∧ ArenaWF res.1 ∧ res.2 < res.1.length ∧
    (∃ nd, res.1[res.2]? = some nd ∧ symNodeTy nd = dstTy) ∧
    evalSym res.1 params effVals res.2 = some (evalCastV2 op srcTy dstTy sv) := by
  have hInternCast :
      let res := arenaIntern nodes (.cast op srcTy dstTy src)
      ArenaExt nodes res.1 ∧ ArenaWF res.1 ∧ res.2 < res.1.length ∧
      (∃ nd, res.1[res.2]? = some nd ∧ symNodeTy nd = dstTy) ∧
      evalSym res.1 params effVals res.2 = some (evalCastV2 op srcTy dstTy sv) := by
    have hI := arenaIntern_spec hWF (node := .cast op srcTy dstTy src) ⟨hsLt, hValid, hsTy⟩
    rcases hI with ⟨hExt, hWF', hLt, hGet⟩
    refine ⟨hExt, hWF', hLt, ⟨.cast op srcTy dstTy src, hGet, rfl⟩, ?_⟩
    rw [evalSym_cast hWF' hGet, evalSym_ext hWF hExt hsLt, hsv]
  unfold mkSymCast
  cases hsc : arenaGetConst nodes src with
  | some p =>
      rcases p with ⟨sty, v⟩
      have hgs := arenaGetConst_some hsc
      have hv : sv = v := by rw [evalSym_const hgs] at hsv; cases hsv; rfl
      have hI := arenaIntern_spec hWF (node := .const dstTy (maskVal dstTy (evalCastV2 op srcTy dstTy v)))
        (maskVal_idem dstTy _)
      rcases hI with ⟨hExt, hWF', hLt, hGet⟩
      refine ⟨hExt, hWF', hLt, ⟨_, hGet, rfl⟩, ?_⟩
      rw [evalSym_const hGet, evalCastV2_masked, hv]
  | none =>
      dsimp only
      split
      · rename_i hbc
        simp only [Bool.and_eq_true, beq_iff_eq] at hbc
        rcases hbc with ⟨rfl, rfl⟩
        rcases hsTy with ⟨ns, hns, hts⟩
        refine ⟨ArenaExt.refl nodes, hWF, hsLt, ⟨ns, hns, hts⟩, ?_⟩
        rw [hsv]; simp [evalCastV2, hsMask]
      · split
        · rename_i htr
          have hop : op = .trunc := beq_iff_eq.mp htr
          subst hop
          cases hns : nodes[src]? with
          | none => exact hInternCast
          | some nd =>
              cases nd with
              | cast innerOp innerSrcTy midTy innerSrc =>
                  dsimp only
                  split
                  · rename_i hcond
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
                    rcases hcond with ⟨hInnerOp, rfl⟩
                    rcases hsTy with ⟨ns0, hns0, hts0⟩
                    rw [hns] at hns0; cases hns0
                    simp only [symNodeTy] at hts0
                    subst hts0
                    rcases hWF src _ hns with ⟨hInnerLt, hInnerValid, ⟨nin, hnin, htin⟩⟩
                    rw [evalSym_cast hWF hns] at hsv
                    cases hinEv : evalSym nodes params effVals innerSrc with
                    | none => rw [hinEv] at hsv; cases hsv
                    | some inv =>
                        rw [hinEv] at hsv; cases hsv
                        have hInvMask : maskVal innerSrcTy inv = inv := by
                          have hm := evalSym_masked hWF (innerSrc + 1) innerSrc nin inv hnin hParamMask hEffMask hinEv
                          rw [htin] at hm; exact hm
                        have hCancel := evalCastV2_trunc_ext innerOp innerSrcTy midTy inv hInnerOp hInnerValid hInvMask
                        refine ⟨ArenaExt.refl nodes, hWF, Nat.lt_trans hInnerLt hsLt, ⟨nin, hnin, htin⟩, ?_⟩
                        rw [hCancel]
                  · exact hInternCast
              | _ => exact hInternCast
        · exact hInternCast

/-! ## Section 4: Factoring `evalV2Core` through `(List SymEffect, CanonTerm)` -/

/-- Helper: evaluate a list of symbolic IDs into concrete `UInt64` arguments. -/
def evalSymList (nodes : List SymNode) (params effVals : List UInt64) :
    List Nat → Option (List UInt64)
  | [] => some []
  | sid :: rest =>
      match evalSym nodes params effVals sid, evalSymList nodes params effVals rest with
      | some v, some vs => some (v :: vs)
      | _, _ => none

private theorem evalSymList_ext {a b : List SymNode} {params effVals : List UInt64}
    (hWFa : ArenaWF a) (hExt : ArenaExt a b) :
    ∀ ids, (∀ id ∈ ids, id < a.length) →
      evalSymList b params effVals ids = evalSymList a params effVals ids
  | [], _ => rfl
  | id :: rest, h => by
      simp only [evalSymList]
      rw [evalSym_ext hWFa hExt (h id (by simp)),
          evalSymList_ext hWFa hExt rest (fun x hx => h x (by simp [hx]))]

private theorem evalSymList_effVals_append {nodes : List SymNode} {params effVals extra : List UInt64}
    (hWF : ArenaWF nodes) :
    ∀ ids vs, evalSymList nodes params effVals ids = some vs →
      evalSymList nodes params (effVals ++ extra) ids = some vs
  | [], _, h => h
  | id :: rest, _, h => by
      simp only [evalSymList] at h ⊢
      cases h1 : evalSym nodes params effVals id with
      | none => rw [h1] at h; cases h
      | some v =>
          cases h2 : evalSymList nodes params effVals rest with
          | none => rw [h1, h2] at h; cases h
          | some vs =>
              rw [h1, h2] at h; cases h
              rw [evalSym_effVals_append hWF h1,
                  evalSymList_effVals_append hWF rest vs h2]

/-- Execute a canonicalized block (sequence of symbolic side effects + canonical terminator)
    directly against `evalV2Core`. Structurally recursive on `remEffs`. -/
def runSymBlock (m : ModuleV2) (f : FunctionV2) (funcIdx : Nat)
    (nodes : List SymNode) (params : List UInt64) (term : CanonTerm) :
    Nat → List UInt8 → List UInt64 → List SymEffect →
    Except EvalErrorV2 (UInt64 × List UInt8 × Nat)
  | fuel, mem, effVals, [] =>
      match term with
      | .ret sv =>
          match evalSym nodes params effVals sv with
          | some v => .ok (maskVal f.retTy v, mem, fuel)
          | none => .error .internalInvariant
      | .jump target sargs =>
          match fuel with
          | 0 => .error .outOfFuel
          | fuel' + 1 =>
              match f.blocks[target]? with
              | none => .error .internalInvariant
              | some tb =>
                  match evalSymList nodes params effVals sargs with
                  | none => .error .internalInvariant
                  | some nextArgs =>
                      match bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                      | .error e => .error e
                      | .ok nextEnv => evalV2Core m fuel' mem (.block funcIdx target nextEnv)
      | .brIf sc tt sta et ea =>
          match fuel with
          | 0 => .error .outOfFuel
          | fuel' + 1 =>
              match evalSym nodes params effVals sc with
              | none => .error .internalInvariant
              | some cv =>
                  let (target, edgeSargs) := if cv != 0 then (tt, sta) else (et, ea)
                  match f.blocks[target]? with
                  | none => .error .internalInvariant
                  | some tb =>
                      match evalSymList nodes params effVals edgeSargs with
                      | none => .error .internalInvariant
                      | some nextArgs =>
                          match bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                          | .error e => .error e
                          | .ok nextEnv => evalV2Core m fuel' mem (.block funcIdx target nextEnv)
  | fuel, mem, effVals, eff :: rest =>
      match eff with
      | .load width signed dstTy asid =>
          match evalSym nodes params effVals asid with
          | none => .error .internalInvariant
          | some av =>
              match memLoadLE mem av.toUInt32 width with
              | .error e => .error e
              | .ok raw =>
                  let loaded := if signed then maskVal dstTy (sextToU64 width.asIntTy raw) else maskVal dstTy raw
                  runSymBlock m f funcIdx nodes params term fuel mem (effVals ++ [loaded]) rest
      | .store width asid vsid =>
          match evalSym nodes params effVals asid, evalSym nodes params effVals vsid with
          | some av, some vv =>
              match memStoreLE mem av.toUInt32 width vv with
              | .error e => .error e
              | .ok mem' =>
                  runSymBlock m f funcIdx nodes params term fuel mem' (effVals ++ [0]) rest
          | _, _ => .error .internalInvariant
      | .call callee sargs =>
          match evalSymList nodes params effVals sargs with
          | none => .error .internalInvariant
          | some callArgs =>
              match fuel with
              | 0 => .error .outOfFuel
              | fuel' + 1 =>
                  match m.functions[callee]? with
                  | none => .error .invalidFuncIndex
                  | some cf =>
                      match cf.blocks[0]? with
                      | none => .error .invalidModule
                      | some cb0 =>
                          match bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                          | .error e => .error e
                          | .ok cenv =>
                              match evalV2Core m fuel' mem (.block callee 0 cenv) with
                              | .error e => .error e
                              | .ok (retVal, mem2, remFuel) =>
                                  runSymBlock m f funcIdx nodes params term (min remFuel fuel') mem2 (effVals ++ [retVal]) rest

/-- Exact peak active call-stack weight of executing a canonicalized block against `evalV2CorePeak`. -/
def runSymBlockPeak (w : Nat → Nat) (m : ModuleV2) (f : FunctionV2) (funcIdx : Nat)
    (nodes : List SymNode) (params : List UInt64) (term : CanonTerm) :
    Nat → List UInt8 → List UInt64 → List SymEffect → Nat
  | fuel, mem, effVals, [] =>
      match term with
      | .ret _ => 0
      | .jump target sargs =>
          match fuel with
          | 0 => 0
          | fuel' + 1 =>
              match f.blocks[target]? with
              | none => 0
              | some tb =>
                  match evalSymList nodes params effVals sargs with
                  | none => 0
                  | some nextArgs =>
                      match bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                      | .error _ => 0
                      | .ok nextEnv => evalV2CorePeak w m fuel' mem (.block funcIdx target nextEnv)
      | .brIf sc tt sta et ea =>
          match fuel with
          | 0 => 0
          | fuel' + 1 =>
              match evalSym nodes params effVals sc with
              | none => 0
              | some cv =>
                  let (target, edgeSargs) := if cv != 0 then (tt, sta) else (et, ea)
                  match f.blocks[target]? with
                  | none => 0
                  | some tb =>
                      match evalSymList nodes params effVals edgeSargs with
                      | none => 0
                      | some nextArgs =>
                          match bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                          | .error _ => 0
                          | .ok nextEnv => evalV2CorePeak w m fuel' mem (.block funcIdx target nextEnv)
  | fuel, mem, effVals, eff :: rest =>
      match eff with
      | .load width signed dstTy asid =>
          match evalSym nodes params effVals asid with
          | none => 0
          | some av =>
              match memLoadLE mem av.toUInt32 width with
              | .error _ => 0
              | .ok raw =>
                  let loaded := if signed then maskVal dstTy (sextToU64 width.asIntTy raw) else maskVal dstTy raw
                  runSymBlockPeak w m f funcIdx nodes params term fuel mem (effVals ++ [loaded]) rest
      | .store width asid vsid =>
          match evalSym nodes params effVals asid, evalSym nodes params effVals vsid with
          | some av, some vv =>
              match memStoreLE mem av.toUInt32 width vv with
              | .error _ => 0
              | .ok mem' =>
                  runSymBlockPeak w m f funcIdx nodes params term fuel mem' (effVals ++ [0]) rest
          | _, _ => 0
      | .call callee sargs =>
          match evalSymList nodes params effVals sargs with
          | none => 0
          | some callArgs =>
              match fuel with
              | 0 => 0
              | fuel' + 1 =>
                  match m.functions[callee]? with
                  | none => 0
                  | some cf =>
                      match cf.blocks[0]? with
                      | none => 0
                      | some cb0 =>
                          match bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                          | .error _ => 0
                          | .ok cenv =>
                              match evalV2Core m fuel' mem (.block callee 0 cenv) with
                              | .error _ => 0
                              | .ok (retVal, mem2, remFuel) =>
                                  max (w callee + evalV2CorePeak w m fuel' mem (.block callee 0 cenv))
                                      (runSymBlockPeak w m f funcIdx nodes params term (min remFuel fuel') mem2 (effVals ++ [retVal]) rest)

/-- Every successful `evalV2Core` execution returns a value canonically masked to the callee's `retTy`. -/
private theorem evalV2Core_result_masked (m : ModuleV2) :
    ∀ fuel mem t v mem' rem f,
      evalV2Core m fuel mem t = .ok (v, mem', rem) →
      (match t with | .block fi _ _ => m.functions[fi]? | .instrs fi _ _ _ => m.functions[fi]?) = some f →
      maskVal f.retTy v = v := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ihFuel =>
      have hInstrs : ∀ fi bi remInstrs env mem v mem' rem f,
          evalV2Core m fuel mem (.instrs fi bi remInstrs env) = .ok (v, mem', rem) →
          m.functions[fi]? = some f →
          maskVal f.retTy v = v := by
        intro fi bi remInstrs
        induction remInstrs with
        | nil =>
            intro env mem v mem' rem f hev hf
            unfold evalV2Core at hev
            simp only [hf] at hev
            cases hb : f.blocks[bi]? with
            | none => simp only [hb] at hev; cases hev
            | some b =>
                simp only [hb] at hev
                cases hterm : b.term with
                | ret val =>
                    simp only [hterm] at hev
                    cases hval : env[val]? with
                    | none => rw [hval] at hev; cases hev
                    | some rv => rw [hval] at hev; cases hev; exact maskVal_idem f.retTy rv
                | jump target args =>
                    simp only [hterm] at hev
                    cases fuel with
                    | zero => cases hev
                    | succ fuel' =>
                        dsimp only at hev
                        cases htb : f.blocks[target]? with
                        | none => simp only [htb] at hev; cases hev
                        | some tb =>
                            simp only [htb] at hev
                            cases hg : gatherArgs env args with
                            | error _ => simp only [hg] at hev; cases hev
                            | ok na =>
                                simp only [hg] at hev
                                cases hbp : bindParams f.valueTypes.length f.valueTypes tb.params na with
                                | error _ => simp only [hbp] at hev; cases hev
                                | ok ne =>
                                    simp only [hbp] at hev
                                    exact ihFuel fuel' (Nat.lt_succ_self _) mem (.block fi target ne) v mem' rem f hev hf
                | brIf cond tt ta et ea =>
                    simp only [hterm] at hev
                    cases fuel with
                    | zero => cases hev
                    | succ fuel' =>
                        dsimp only at hev
                        cases hc : env[cond]? with
                        | none => simp only [hc] at hev; cases hev
                        | some cv =>
                            simp only [hc] at hev
                            by_cases hcv : (cv != 0) = true
                            · simp only [hcv, ↓reduceIte] at hev
                              cases htb : f.blocks[tt]? with
                              | none => simp only [htb] at hev; cases hev
                              | some tb =>
                                  simp only [htb] at hev
                                  cases hg : gatherArgs env ta with
                                  | error _ => simp only [hg] at hev; cases hev
                                  | ok na =>
                                      simp only [hg] at hev
                                      cases hbp : bindParams f.valueTypes.length f.valueTypes tb.params na with
                                      | error _ => simp only [hbp] at hev; cases hev
                                      | ok ne =>
                                          simp only [hbp] at hev
                                          exact ihFuel fuel' (Nat.lt_succ_self _) mem (.block fi tt ne) v mem' rem f hev hf
                            · have hcvF : (cv != 0) = false := Bool.eq_false_iff.mpr hcv
                              simp only [hcvF, Bool.false_eq_true, ↓reduceIte] at hev
                              cases htb : f.blocks[et]? with
                              | none => simp only [htb] at hev; cases hev
                              | some tb =>
                                  simp only [htb] at hev
                                  cases hg : gatherArgs env ea with
                                  | error _ => simp only [hg] at hev; cases hev
                                  | ok na =>
                                      simp only [hg] at hev
                                      cases hbp : bindParams f.valueTypes.length f.valueTypes tb.params na with
                                      | error _ => simp only [hbp] at hev; cases hev
                                      | ok ne =>
                                          simp only [hbp] at hev
                                          exact ihFuel fuel' (Nat.lt_succ_self _) mem (.block fi et ne) v mem' rem f hev hf
        | cons instr rest ihRest =>
            intro env mem v mem' rem f hev hf
            unfold evalV2Core at hev
            cases instr with
            | const dst ty val =>
                dsimp only at hev
                split at hev
                · exact ihRest _ _ _ _ _ _ hev hf
                · cases hev
            | copy dst src =>
                dsimp only at hev
                cases h1 : env[src]? with
                | none => simp only [h1] at hev; cases hev
                | some _ =>
                    simp only [h1] at hev
                    split at hev
                    · exact ihRest _ _ _ _ _ _ hev hf
                    · cases hev
            | binary dst op opTy l r =>
                dsimp only at hev
                cases h1 : env[l]? with
                | none => simp only [h1] at hev; cases hev
                | some _ =>
                    cases h2 : env[r]? with
                    | none => simp only [h1, h2] at hev; cases hev
                    | some _ =>
                        simp only [h1, h2] at hev
                        split at hev
                        · exact ihRest _ _ _ _ _ _ hev hf
                        · cases hev
            | cast dst op sTy dTy src =>
                dsimp only at hev
                cases h1 : env[src]? with
                | none => simp only [h1] at hev; cases hev
                | some _ =>
                    simp only [h1] at hev
                    split at hev
                    · exact ihRest _ _ _ _ _ _ hev hf
                    · cases hev
            | load dst width signed dstTy addr =>
                dsimp only at hev
                cases h1 : env[addr]? with
                | none => simp only [h1] at hev; cases hev
                | some av =>
                    simp only [h1] at hev
                    split at hev
                    · cases h2 : memLoadLE mem av.toUInt32 width with
                      | error _ => simp only [h2] at hev; cases hev
                      | ok _ => simp only [h2] at hev; exact ihRest _ _ _ _ _ _ hev hf
                    · cases hev
            | store width addr val =>
                dsimp only at hev
                cases h1 : env[addr]? with
                | none => simp only [h1] at hev; cases hev
                | some av =>
                    cases h2 : env[val]? with
                    | none => simp only [h1, h2] at hev; cases hev
                    | some vv =>
                        simp only [h1, h2] at hev
                        cases h3 : memStoreLE mem av.toUInt32 width vv with
                        | error _ => simp only [h3] at hev; cases hev
                        | ok mem2 => simp only [h3] at hev; exact ihRest _ _ _ _ _ _ hev hf
            | call dst callee args =>
                dsimp only at hev
                split at hev
                · cases hg : gatherArgs env args with
                  | error _ => simp only [hg] at hev; cases hev
                  | ok callArgs =>
                      simp only [hg] at hev
                      cases fuel with
                      | zero => cases hev
                      | succ fuel' =>
                          dsimp only at hev
                          cases hcf : m.functions[callee]? with
                          | none => simp only [hcf] at hev; cases hev
                          | some cf =>
                              simp only [hcf] at hev
                              cases hcb : cf.blocks[0]? with
                              | none => simp only [hcb] at hev; cases hev
                              | some cb0 =>
                                  simp only [hcb] at hev
                                  cases hbp : bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                                  | error _ => simp only [hbp] at hev; cases hev
                                  | ok cenv =>
                                      simp only [hbp] at hev
                                      cases hcal : evalV2Core m fuel' mem (.block callee 0 cenv) with
                                      | error _ => simp only [hcal] at hev; cases hev
                                      | ok res =>
                                          rcases res with ⟨rv, mem2, remF⟩
                                          simp only [hcal] at hev
                                          exact ihFuel (min remF fuel') (Nat.lt_succ_of_le (Nat.min_le_right _ _))
                                            mem2 (.instrs fi bi rest (env.set dst rv)) v mem' rem f hev hf
                · cases hev
      intro mem t v mem' rem f hev hf
      cases t with
      | block fi bi env =>
          dsimp only at hf
          unfold evalV2Core at hev
          simp only [hf] at hev
          cases hb : f.blocks[bi]? with
          | none => simp only [hb] at hev; cases hev
          | some b =>
              simp only [hb] at hev
              exact hInstrs fi bi b.instrs env mem v mem' rem f hev hf
      | instrs fi bi remInstrs env =>
          dsimp only at hf
          exact hInstrs fi bi remInstrs env mem v mem' rem f hev hf

/-! ### Relating `vm`/`vd` (symbolic state) to `env` (concrete state) -/

private theorem arenaIntern_ext (nodes : List SymNode) (node : SymNode) :
    ArenaExt nodes (arenaIntern nodes node).1 := by
  unfold arenaIntern
  cases findSymNodeAt nodes node 0 with
  | some _ => exact ArenaExt.refl nodes
  | none =>
      refine ⟨by simp, fun i hi => ?_⟩
      simp [List.getElem?_append_left hi]

/-- Typing discipline on `.param` and `.effectVal` nodes in an arena relative to fixed
    block parameter types `paramTys` and block effect result types `effTys`. -/
def ArenaTyped (paramTys : List IntTy) (effTys : List (Option IntTy)) (nodes : List SymNode) : Prop :=
  (∀ (j idx : Nat) (ty : IntTy), nodes[j]? = some (SymNode.param idx ty) → paramTys[idx]? = some ty) ∧
  (∀ (j eidx : Nat) (ty : IntTy), nodes[j]? = some (SymNode.effectVal eidx ty) → effTys[eidx]? = some (some ty))

private theorem arenaIntern_typed {paramTys : List IntTy} {effTys : List (Option IntTy)}
    {nodes : List SymNode} {node : SymNode}
    (hT : ArenaTyped paramTys effTys nodes)
    (hNew : (∀ (idx : Nat) (ty : IntTy), node = SymNode.param idx ty → paramTys[idx]? = some ty) ∧
            (∀ (eidx : Nat) (ty : IntTy), node = SymNode.effectVal eidx ty → effTys[eidx]? = some (some ty))) :
    ArenaTyped paramTys effTys (arenaIntern nodes node).1 := by
  have hExt := arenaIntern_ext nodes node
  have hOnlyOld : ∀ (j : Nat) (nd : SymNode), (arenaIntern nodes node).1[j]? = some nd →
      j < nodes.length ∨ nd = node := by
    intro j nd hj
    by_cases hlt : j < nodes.length
    · exact Or.inl hlt
    · unfold arenaIntern at hj
      cases hf : findSymNodeAt nodes node 0 with
      | some _ =>
          rw [hf] at hj; dsimp only at hj
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hj; cases hj
      | none =>
          rw [hf] at hj; dsimp only at hj
          have hjeq : j = nodes.length := by
            have hlen := lt_of_getElem?_some hj
            simp at hlen; omega
          subst hjeq; simp at hj; exact Or.inr hj.symm
  refine ⟨?_, ?_⟩
  · intro j idx ty hj
    rcases hOnlyOld j _ hj with hlt | heq
    · rw [hExt.2 j hlt] at hj; exact hT.1 j idx ty hj
    · exact hNew.1 idx ty heq.symm
  · intro j eidx ty hj
    rcases hOnlyOld j _ hj with hlt | heq
    · rw [hExt.2 j hlt] at hj; exact hT.2 j eidx ty hj
    · exact hNew.2 eidx ty heq.symm

def symEffectResultTy (m : ModuleV2) : SymEffect → Option IntTy
  | .load _ _ dstTy _ => some dstTy
  | .store _ _ _ => none
  | .call callee _ => (m.functions[callee]?).map (·.retTy)

def blockParamTys (f : FunctionV2) (params : List Nat) : List IntTy :=
  params.map (fun p => f.valueTypes.getD p .u32)

/-- Symbolic-concrete correspondence invariant for a block in progress. -/
structure SymEnvRel (f : FunctionV2) (paramTys : List IntTy) (effTys : List (Option IntTy))
    (nodes : List SymNode) (params effVals : List UInt64)
    (vm : List Nat) (vd : List Bool) (env : List UInt64) (defB : List Bool) : Prop where
  len_vm  : vm.length = f.valueTypes.length
  len_vd  : vd.length = f.valueTypes.length
  len_env : env.length = f.valueTypes.length
  len_db  : defB.length = f.valueTypes.length
  wf      : ArenaWF nodes
  typed   : ArenaTyped paramTys effTys nodes
  paramM  : ∀ (idx : Nat) (ty : IntTy) (w : UInt64), paramTys[idx]? = some ty → params[idx]? = some w → maskVal ty w = w
  effM    : ∀ (eidx : Nat) (ty : IntTy) (w : UInt64), effTys[eidx]? = some (some ty) → effVals[eidx]? = some w → maskVal ty w = w
  agree   : ∀ (v : Nat), defB[v]? = some true →
      vd[v]? = some true ∧
      ∃ sid ty val nd,
        vm[v]? = some sid ∧ sid < nodes.length ∧
        f.valueTypes[v]? = some ty ∧
        nodes[sid]? = some nd ∧ symNodeTy nd = ty ∧
        env[v]? = some val ∧ maskVal ty val = val ∧
        evalSym nodes params effVals sid = some val

private theorem SymEnvRel.paramMask {f : FunctionV2} {paramTys : List IntTy} {effTys : List (Option IntTy)}
    {nodes : List SymNode} {params effVals : List UInt64} {vm : List Nat} {vd : List Bool}
    {env : List UInt64} {defB : List Bool}
    (hRel : SymEnvRel f paramTys effTys nodes params effVals vm vd env defB) :
    ∀ (idx : Nat) (ty : IntTy) (w : UInt64), params[idx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.param idx ty)) → maskVal ty w = w :=
  fun idx ty w hw ⟨j, hj⟩ => hRel.paramM idx ty w (hRel.typed.1 j idx ty hj) hw

private theorem SymEnvRel.effMask {f : FunctionV2} {paramTys : List IntTy} {effTys : List (Option IntTy)}
    {nodes : List SymNode} {params effVals : List UInt64} {vm : List Nat} {vd : List Bool}
    {env : List UInt64} {defB : List Bool}
    (hRel : SymEnvRel f paramTys effTys nodes params effVals vm vd env defB) :
    ∀ (eidx : Nat) (ty : IntTy) (w : UInt64), effVals[eidx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.effectVal eidx ty)) → maskVal ty w = w :=
  fun eidx ty w hw ⟨j, hj⟩ => hRel.effM eidx ty w (hRel.typed.2 j eidx ty hj) hw

private theorem mapSymIds_gatherArgs {f : FunctionV2} {paramTys : List IntTy} {effTys : List (Option IntTy)}
    {nodes : List SymNode} {params effVals : List UInt64} {vm : List Nat} {vd : List Bool}
    {env : List UInt64} {defB : List Bool}
    (hRel : SymEnvRel f paramTys effTys nodes params effVals vm vd env defB) :
    ∀ ids sids,
      (∀ id ∈ ids, defB[id]? = some true) →
      mapSymIds vm vd ids = some sids →
      (∀ s ∈ sids, s < nodes.length) ∧
      ∃ vs, gatherArgs env ids = .ok vs ∧ evalSymList nodes params effVals sids = some vs := by
  intro ids
  induction ids with
  | nil =>
      intro sids _ hmap
      simp [mapSymIds] at hmap; subst hmap
      exact ⟨fun _ h => (by cases h), [], rfl, rfl⟩
  | cons id rest ih =>
      intro sids hDef hmap
      have h1 := hRel.agree id (hDef id (by simp))
      rcases h1 with ⟨hvd, sid, ty, val, nd, hvm, hLt, _, _, _, henv, _, hev⟩
      simp only [mapSymIds, hvm, hvd] at hmap
      cases hrest : mapSymIds vm vd rest with
      | none => rw [hrest] at hmap; cases hmap
      | some srest =>
          rw [hrest] at hmap; cases hmap
          rcases ih srest (fun x hx => hDef x (by simp [hx])) hrest with ⟨hRestLt, vs, hga, hevl⟩
          refine ⟨fun s hs => ?_, val :: vs, ?_, ?_⟩
          · simp at hs; rcases hs with rfl | hsr; exact hLt; exact hRestLt s hsr
          · simp [gatherArgs, henv, hga]
          · simp [evalSymList, hev, hevl]

private theorem bindBlockSymParams_spec (f : FunctionV2) (paramTys : List IntTy) (effTys : List (Option IntTy)) :
    ∀ params vals idx nodes vm vd env defG defB,
      params.length = vals.length →
      vm.length = f.valueTypes.length →
      vd.length = f.valueTypes.length →
      env.length = f.valueTypes.length →
      defG.length = f.valueTypes.length →
      defB.length = f.valueTypes.length →
      ArenaWF nodes →
      ArenaTyped paramTys effTys nodes →
      (∀ k p, params[k]? = some p → ∃ ty, f.valueTypes[p]? = some ty ∧ paramTys[idx + k]? = some ty) →
      ∀ nodes' vm' vd' env' defG' defB',
        validateBlockParams f.valueTypes.length params defG defB = some (defG', defB') →
        bindBlockSymParams f nodes params idx vm vd = some (nodes', vm', vd') →
        bindParams.go f.valueTypes params vals env = .ok env' →
        (∀ allParams : List UInt64,
          (∀ k p v ty, k < params.length → params[k]? = some p → vals[k]? = some v →
            f.valueTypes[p]? = some ty → allParams[idx + k]? = some (maskVal ty v)) →
          (∀ (i : Nat) (ty : IntTy) (w : UInt64), paramTys[i]? = some ty → allParams[i]? = some w → maskVal ty w = w) →
          (∀ (v : Nat), defB[v]? = some true →
            vd[v]? = some true ∧
            ∃ (sid : Nat) (ty : IntTy) (val : UInt64) (nd : SymNode),
              vm[v]? = some sid ∧ sid < nodes.length ∧
              f.valueTypes[v]? = some ty ∧
              nodes[sid]? = some nd ∧ symNodeTy nd = ty ∧
              env[v]? = some val ∧ maskVal ty val = val ∧
              evalSym nodes allParams [] sid = some val) →
          ArenaExt nodes nodes' ∧
          SymEnvRel f paramTys effTys nodes' allParams [] vm' vd' env' defB') := by
  intro params
  induction params with
  | nil =>
      intro vals idx nodes vm vd env defG defB hLen hvm hvd henv hdg hdb hWF hTyped _
            nodes' vm' vd' env' defG' defB' hVal hSym hBind allParams _ hPM hAgr
      cases vals with
      | cons _ _ => simp at hLen
      | nil =>
          simp [validateBlockParams] at hVal; rcases hVal with ⟨rfl, rfl⟩
          simp [bindBlockSymParams] at hSym; rcases hSym with ⟨rfl, rfl, rfl⟩
          simp [bindParams.go] at hBind; cases hBind
          exact ⟨ArenaExt.refl nodes, ⟨hvm, hvd, henv, hdb, hWF, hTyped, hPM,
            fun _ _ _ _ h => (by cases h), hAgr⟩⟩
  | cons p ps ih =>
      intro vals idx nodes vm vd env defG defB hLen hvm hvd henv hdg hdb hWF hTyped hPTys
            nodes' vm' vd' env' defG' defB' hVal hSym hBind allParams hAllP hPM hAgr
      cases vals with
      | nil => simp at hLen
      | cons v vs =>
          simp only [validateBlockParams, hdg, hdb, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hVal
          cases hgp : defG[p]? with
          | none => rw [hgp] at hVal; cases hVal
          | some b =>
              cases b with
              | true => rw [hgp] at hVal; cases hVal
              | false =>
                  rw [hgp] at hVal
                  have hpLt : p < f.valueTypes.length := by
                    rw [← hdg]; exact lt_of_getElem?_some hgp
                  simp only [bindBlockSymParams, hvm, hvd, hpLt, decide_true, Bool.and_self, ↓reduceIte] at hSym
                  rcases hPTys 0 p rfl with ⟨ty, hty, hpt0⟩
                  simp only [Nat.add_zero] at hpt0
                  rw [hty] at hSym
                  simp only [bindParams.go, henv, hpLt, ↓reduceIte, hty] at hBind
                  have hI := arenaIntern_spec hWF (node := .param idx ty) trivial
                  rcases hI with ⟨hExt1, hWF1, hSidLt, hSidGet⟩
                  let res := arenaIntern nodes (.param idx ty)
                  have hTyped1 : ArenaTyped paramTys effTys res.1 :=
                    arenaIntern_typed hTyped ⟨fun i t heq => by cases heq; exact hpt0, fun _ _ heq => by cases heq⟩
                  have hAgr1 : ∀ (u : Nat), (defB.set p true)[u]? = some true →
                      (vd.set p true)[u]? = some true ∧
                      ∃ (sid : Nat) (ty' : IntTy) (val : UInt64) (nd : SymNode),
                        (vm.set p res.2)[u]? = some sid ∧ sid < res.1.length ∧
                        f.valueTypes[u]? = some ty' ∧
                        res.1[sid]? = some nd ∧ symNodeTy nd = ty' ∧
                        (env.set p (maskVal ty v))[u]? = some val ∧ maskVal ty' val = val ∧
                        evalSym res.1 allParams [] sid = some val := by
                    intro u hu
                    by_cases hup : u = p
                    · subst u
                      refine ⟨by rw [List.getElem?_set_self (by omega)],
                        res.2, ty, maskVal ty v, .param idx ty,
                        by rw [List.getElem?_set_self (by omega)], hSidLt,
                        hty, hSidGet, rfl,
                        by rw [List.getElem?_set_self (by omega)], maskVal_idem ty v, ?_⟩
                      rw [evalSym_param hSidGet]
                      have hap := hAllP 0 p v ty (by simp) rfl rfl hty
                      simpa using hap
                    · rw [List.getElem?_set_ne (Ne.symm hup)] at hu
                      rcases hAgr u hu with ⟨hvdu, sid, ty', val, nd, hvmu, hlt, htyu, hndu, htynd, henvu, hmval, hevu⟩
                      refine ⟨by rw [List.getElem?_set_ne (Ne.symm hup)]; exact hvdu,
                        sid, ty', val, nd,
                        by rw [List.getElem?_set_ne (Ne.symm hup)]; exact hvmu,
                        Nat.lt_of_lt_of_le hlt hExt1.1,
                        htyu,
                        by rw [hExt1.2 sid hlt]; exact hndu, htynd,
                        by rw [List.getElem?_set_ne (Ne.symm hup)]; exact henvu, hmval,
                        by rw [evalSym_ext hWF hExt1 hlt]; exact hevu⟩
                  have hRec := ih vs (idx + 1) res.1 (vm.set p res.2) (vd.set p true)
                    (env.set p (maskVal ty v)) (defG.set p true) (defB.set p true)
                    (by simp at hLen; exact hLen)
                    (by simp [hvm]) (by simp [hvd]) (by simp [henv]) (by simp [hdg]) (by simp [hdb])
                    hWF1 hTyped1
                    (fun k q hq => by
                      rcases hPTys (k + 1) q hq with ⟨t, ht1, ht2⟩
                      exact ⟨t, ht1, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using ht2⟩)
                    nodes' vm' vd' env' defG' defB' hVal hSym hBind
                    allParams
                    (fun k q w t hk hq hw ht => by
                      have := hAllP (k + 1) q w t (by simp; omega) hq hw ht
                      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
                    hPM hAgr1
                  exact ⟨ArenaExt.trans hExt1 hRec.1, hRec.2⟩

/-- Helper: `symExecOneInstr` only appends to `effs` (0 or 1 element), extends `nodes`,
    and preserves `SymEnvRel` across `evalV2Core`. -/
private theorem symExecInstrs_append_effs (m : ModuleV2) :
    ∀ instrs nodes vm vd effs nodes' vm' vd' effs',
      symExecInstrs m nodes instrs vm vd effs = some (nodes', vm', vd', effs') →
      ∃ added, effs' = effs ++ added := by
  intro instrs
  induction instrs with
  | nil =>
      intro nodes vm vd effs nodes' vm' vd' effs' h
      simp [symExecInstrs] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨[], by simp⟩
  | cons instr rest ih =>
      intro nodes vm vd effs nodes' vm' vd' effs' h
      simp only [symExecInstrs] at h
      cases h1 : symExecOneInstr m nodes instr vm vd effs with
      | none => rw [h1] at h; cases h
      | some st1 =>
          rcases st1 with ⟨n1, vm1, vd1, effs1⟩
          rw [h1] at h
          have hStep : ∃ a1, effs1 = effs ++ a1 := by
            cases instr <;> simp only [symExecOneInstr] at h1
            · split at h1
              · cases h1; exact ⟨[], by simp⟩
              · cases h1
            · split at h1
              · split at h1 <;> cases h1; exact ⟨[], by simp⟩
              · cases h1
            · split at h1
              · split at h1 <;> cases h1; exact ⟨[], by simp⟩
              · cases h1
            · split at h1
              · split at h1 <;> cases h1; exact ⟨[], by simp⟩
              · cases h1
            · split at h1
              · split at h1 <;> cases h1; exact ⟨[_], rfl⟩
              · cases h1
            · split at h1 <;> cases h1; exact ⟨[_], rfl⟩
            · split at h1
              · split at h1 <;> cases h1; exact ⟨[_], rfl⟩
              · cases h1
          rcases hStep with ⟨a1, rfl⟩
          rcases ih n1 vm1 vd1 (effs ++ a1) nodes' vm' vd' effs' h with ⟨a2, rfl⟩
          exact ⟨a1 ++ a2, by simp [List.append_assoc]⟩

private theorem mkSymBinary_typed {paramTys : List IntTy} {effTys : List (Option IntTy)}
    {nodes : List SymNode} {op : BinOpV2} {opTy : IntTy} {l r : Nat}
    (hT : ArenaTyped paramTys effTys nodes) :
    ArenaTyped paramTys effTys (mkSymBinary nodes op opTy l r).1 := by
  unfold mkSymBinary
  cases planSymBinary nodes op opTy l r with
  | existing _ => exact hT
  | const _ _ => exact arenaIntern_typed hT ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | node _ _ _ _ => exact arenaIntern_typed hT ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem mkSymCast_typed {paramTys : List IntTy} {effTys : List (Option IntTy)}
    {nodes : List SymNode} {op : CastOp} {sTy dTy : IntTy} {s : Nat}
    (hT : ArenaTyped paramTys effTys nodes) :
    ArenaTyped paramTys effTys (mkSymCast nodes op sTy dTy s).1 := by
  unfold mkSymCast
  cases hgc : arenaGetConst nodes s with
  | some p =>
      rcases p with ⟨_, _⟩
      exact arenaIntern_typed hT ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | none =>
      dsimp only
      split
      · exact hT
      · split
        · cases hns : nodes[s]? with
          | none => exact arenaIntern_typed hT ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
          | some nd =>
              cases nd with
              | cast _ _ _ _ =>
                  dsimp only; split
                  · exact hT
                  · exact arenaIntern_typed hT ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
              | _ => exact arenaIntern_typed hT ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact arenaIntern_typed hT ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem symExecOneInstr_ext {m : ModuleV2} {nodes : List SymNode} {instr : InstrV2}
    {vm : List Nat} {vd : List Bool} {effs : List SymEffect}
    {nodes' : List SymNode} {vm' : List Nat} {vd' : List Bool} {effs' : List SymEffect}
    (h : symExecOneInstr m nodes instr vm vd effs = some (nodes', vm', vd', effs')) :
    ArenaExt nodes nodes' := by
  cases instr with
  | const _ _ _ =>
      simp only [symExecOneInstr] at h
      split at h
      · cases h; exact arenaIntern_ext nodes _
      · cases h
  | copy _ _ =>
      simp only [symExecOneInstr] at h
      split at h
      · split at h <;> cases h; exact ArenaExt.refl nodes
      · cases h
  | binary _ _ _ _ _ =>
      simp only [symExecOneInstr] at h
      split at h
      · split at h <;> cases h
        unfold mkSymBinary
        cases planSymBinary nodes _ _ _ _
        · exact ArenaExt.refl nodes
        · exact arenaIntern_ext nodes _
        · exact arenaIntern_ext nodes _
      · cases h
  | cast dst op sTy dTy src =>
      simp only [symExecOneInstr] at h
      split at h
      · cases hvm : vm[src]? with
        | none => simp only [hvm] at h; cases h
        | some ssid =>
            cases hvd : vd[src]? with
            | none => simp only [hvm, hvd] at h; cases h
            | some b =>
                cases b with
                | false => simp only [hvm, hvd] at h; cases h
                | true =>
                    simp only [hvm, hvd] at h; cases h
                    unfold mkSymCast
                    cases hgc : arenaGetConst nodes ssid with
                    | some _ => exact arenaIntern_ext nodes _
                    | none =>
                        dsimp only
                        split
                        · exact ArenaExt.refl nodes
                        · split
                          · cases hns : nodes[ssid]? with
                            | none => exact arenaIntern_ext nodes _
                            | some nd =>
                                cases nd with
                                | cast _ _ _ _ =>
                                    dsimp only; split
                                    · exact ArenaExt.refl nodes
                                    · exact arenaIntern_ext nodes _
                                | _ => exact arenaIntern_ext nodes _
                          · exact arenaIntern_ext nodes _
      · cases h
  | load _ _ _ _ _ =>
      simp only [symExecOneInstr] at h
      split at h
      · split at h <;> cases h; exact arenaIntern_ext nodes _
      · cases h
  | store _ _ _ =>
      simp only [symExecOneInstr] at h
      split at h <;> cases h; exact ArenaExt.refl nodes
  | call _ _ _ =>
      simp only [symExecOneInstr] at h
      split at h
      · split at h <;> cases h; exact arenaIntern_ext nodes _
      · cases h

private theorem symExecInstrs_ext (m : ModuleV2) :
    ∀ instrs nodes vm vd effs nodes' vm' vd' effs',
      symExecInstrs m nodes instrs vm vd effs = some (nodes', vm', vd', effs') →
      ArenaExt nodes nodes'
  | [], _, _, _, _, _, _, _, _, h => by
      simp [symExecInstrs] at h; rcases h with ⟨rfl, _, _, _⟩; exact ArenaExt.refl _
  | instr :: rest, nodes, vm, vd, effs, nodes', vm', vd', effs', h => by
      simp only [symExecInstrs] at h
      cases h1 : symExecOneInstr m nodes instr vm vd effs with
      | none => rw [h1] at h; cases h
      | some st1 =>
          rcases st1 with ⟨n1, vm1, vd1, e1⟩
          rw [h1] at h
          exact ArenaExt.trans (symExecOneInstr_ext h1) (symExecInstrs_ext m rest n1 vm1 vd1 e1 nodes' vm' vd' effs' h)

private def checkBlockTerm (f : FunctionV2) (defB : List Bool) (t : TermV2) : Bool :=
  match t with
  | .jump target args => checkEdgeArgs f defB target args
  | .brIf c tt ta et ea =>
      defB[c]? == some true && checkEdgeArgs f defB tt ta && checkEdgeArgs f defB et ea
  | .ret v => defB[v]? == some true && f.valueTypes[v]? == some f.retTy

private def symExecTerm (nodes : List SymNode) (vm : List Nat) (vd : List Bool) (t : TermV2) :
    Option CanonTerm :=
  match t with
  | .jump target args =>
      match mapSymIds vm vd args with
      | some sargs => some (.jump target sargs)
      | none => none
  | .brIf cond tt ta et ea =>
      match vm[cond]?, vd[cond]?, mapSymIds vm vd ta, mapSymIds vm vd ea with
      | some sc, some true, some sta, some sea =>
          match arenaGetConst nodes sc with
          | some (_, cv) =>
              if cv != 0 then some (.jump tt sta) else some (.jump et sea)
          | none =>
              if tt == et && sta == sea then some (.jump tt sta)
              else some (.brIf sc tt sta et sea)
      | _, _, _, _ => none
  | .ret val =>
      match vm[val]?, vd[val]? with
      | some sv, some true => some (.ret sv)
      | _, _ => none

/-- Main instruction-sequence factorization lemma: running `evalV2Core` on the suffix `remInstrs`
    of a validated block gives the EXACT same result as `runSymBlock` on the remaining effects
    and canonicalized terminator, evaluated in any final extended arena `nodesFinal`. -/
private theorem evalInstrs_eq_runSymBlock (w : Nat → Nat) (m : ModuleV2) (f : FunctionV2) (b : BlockV2)
    (fi bi : Nat) (paramTys : List IntTy) (effTys : List (Option IntTy))
    (hf : m.functions[fi]? = some f)
    (hb : f.blocks[bi]? = some b)
    (_hModVal : validateModuleV2 m = true) :
    ∀ remInstrs nodes nodes2 vm vd vm2 vd2 env defG defB defG2 defB2 effsDone remEffs
      params effVals fuel mem term nodesFinal,
      effsDone.length = effVals.length →
      (∀ (k : Nat) (e : SymEffect), (effsDone ++ remEffs)[k]? = some e → effTys[k]? = some (symEffectResultTy m e)) →
      validateBlockInstrs m f remInstrs defG defB = some (defG2, defB2) →
      checkBlockTerm f defB2 b.term = true →
      symExecInstrs m nodes remInstrs vm vd effsDone = some (nodes2, vm2, vd2, effsDone ++ remEffs) →
      symExecTerm nodes2 vm2 vd2 b.term = some term →
      SymEnvRel f paramTys effTys nodes params effVals vm vd env defB →
      ArenaExt nodes2 nodesFinal →
      ArenaWF nodesFinal →
      evalV2Core m fuel mem (.instrs fi bi remInstrs env) =
        runSymBlock m f fi nodesFinal params term fuel mem effVals remEffs ∧
      evalV2CorePeak w m fuel mem (.instrs fi bi remInstrs env) =
        runSymBlockPeak w m f fi nodesFinal params term fuel mem effVals remEffs := by
  intro remInstrs
  induction remInstrs with
  | nil =>
      intro nodes nodes2 vm vd vm2 vd2 env defG defB defG2 defB2 effsDone remEffs
            params effVals fuel mem term nodesFinal _ _ hValI hTermOk hSymI hTermSym hRel hExtF _
      simp [validateBlockInstrs] at hValI; rcases hValI with ⟨rfl, rfl⟩
      simp [symExecInstrs] at hSymI; rcases hSymI with ⟨rfl, rfl, rfl, hEffEq⟩
      have hRemNil : remEffs = [] := by
        simpa using hEffEq.symm
      subst hRemNil
      unfold evalV2Core evalV2CorePeak
      simp only [hf, hb]
      cases hbt : b.term with
      | ret val =>
          simp only [checkBlockTerm, symExecTerm, hbt] at hTermOk hTermSym
          simp only [Bool.and_eq_true, beq_iff_eq] at hTermOk
          rcases hRel.agree val hTermOk.1 with ⟨hvd, sv, ty, v, nd, hvm, hLt, _, _, _, henv, _, hev⟩
          simp only [hvm, hvd] at hTermSym; cases hTermSym
          simp only [runSymBlock, runSymBlockPeak, henv, evalSym_ext hRel.wf hExtF hLt, hev, and_self]
      | jump target args =>
          simp only [checkBlockTerm, symExecTerm, hbt] at hTermOk hTermSym
          cases hms : mapSymIds vm vd args with
          | none => simp only [hms] at hTermSym; cases hTermSym
          | some sargs =>
              simp only [hms] at hTermSym; cases hTermSym
              have hDefArgs : ∀ a ∈ args, defB[a]? = some true := by
                unfold checkEdgeArgs at hTermOk
                cases htb : f.blocks[target]? with
                | none => rw [htb] at hTermOk; cases hTermOk
                | some tb =>
                    rw [htb] at hTermOk
                    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hTermOk
                    intro a ha
                    rcases List.getElem_of_mem ha with ⟨k, hk, rfl⟩
                    have hkp : k < tb.params.length := by omega
                    have hmem : (args[k], tb.params[k]) ∈ args.zip tb.params := by
                      rw [List.mem_iff_getElem]
                      exact ⟨k, by simp; omega, by simp⟩
                    have hall := hTermOk.2 _ hmem
                    cases hd : defB[args[k]]? with
                    | none => rw [hd] at hall; cases hall
                    | some bb =>
                        cases bb with
                        | false => rw [hd] at hall; cases hall
                        | true => rfl
              rcases mapSymIds_gatherArgs hRel args sargs hDefArgs hms with ⟨hSLt, vs, hga, hevl⟩
              simp only [runSymBlock, runSymBlockPeak]
              cases fuel with
              | zero => exact ⟨rfl, rfl⟩
              | succ fuel' =>
                  dsimp only
                  cases htb : f.blocks[target]? with
                  | none => simp only [and_self]
                  | some tb =>
                      simp only [hga, evalSymList_ext hRel.wf hExtF sargs hSLt, hevl]
                      cases bindParams f.valueTypes.length f.valueTypes tb.params vs <;> exact ⟨rfl, rfl⟩
      | brIf cond tt ta et ea =>
          simp only [checkBlockTerm, symExecTerm, hbt] at hTermOk hTermSym
          simp only [Bool.and_eq_true, beq_iff_eq] at hTermOk
          rcases hTermOk with ⟨⟨hDefC, hEdgeT⟩, hEdgeE⟩
          rcases hRel.agree cond hDefC with ⟨hvdc, sc, cty, cv, cnd, hvmc, hScLt, _, _, _, henvc, _, hevc⟩
          have hDefOfEdge : ∀ tgt eargs, checkEdgeArgs f defB tgt eargs = true → ∀ a ∈ eargs, defB[a]? = some true := by
            intro tgt eargs hE
            unfold checkEdgeArgs at hE
            cases htb : f.blocks[tgt]? with
            | none => rw [htb] at hE; cases hE
            | some tb =>
                rw [htb] at hE
                simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hE
                intro a ha
                rcases List.getElem_of_mem ha with ⟨k, hk, rfl⟩
                have hkp : k < tb.params.length := by omega
                have hmem : (eargs[k], tb.params[k]) ∈ eargs.zip tb.params := by
                  rw [List.mem_iff_getElem]
                  exact ⟨k, by simp; omega, by simp⟩
                have hall := hE.2 _ hmem
                cases hd : defB[eargs[k]]? with
                | none => rw [hd] at hall; cases hall
                | some bb =>
                    cases bb with
                    | false => rw [hd] at hall; cases hall
                    | true => rfl
          simp only [hvmc, hvdc] at hTermSym
          cases hmta : mapSymIds vm vd ta with
          | none => simp only [hmta] at hTermSym; cases hTermSym
          | some sta =>
              cases hmea : mapSymIds vm vd ea with
              | none => simp only [hmta, hmea] at hTermSym; cases hTermSym
              | some sea =>
                  simp only [hmta, hmea] at hTermSym
                  rcases mapSymIds_gatherArgs hRel ta sta (hDefOfEdge tt ta hEdgeT) hmta with ⟨hTLt, tvs, hgat, hevlt⟩
                  rcases mapSymIds_gatherArgs hRel ea sea (hDefOfEdge et ea hEdgeE) hmea with ⟨hELt, evs, hgae, hevle⟩
                  cases hcc : arenaGetConst nodes sc with
                  | some p =>
                      rcases p with ⟨_, cvConst⟩
                      have hgsc := arenaGetConst_some hcc
                      have hcvEq : cv = cvConst := by rw [evalSym_const hgsc] at hevc; cases hevc; rfl
                      simp only [hcc] at hTermSym
                      by_cases hnz : (cvConst != 0) = true
                      · rw [hnz] at hTermSym; simp only [↓reduceIte] at hTermSym; cases hTermSym
                        cases fuel with
                        | zero => exact ⟨rfl, rfl⟩
                        | succ fuel' =>
                            simp only [runSymBlock, runSymBlockPeak, henvc, hcvEq, hnz, ↓reduceIte]
                            cases htb : f.blocks[tt]? with
                            | none => simp only [and_self]
                            | some tb =>
                                simp only [hgat, evalSymList_ext hRel.wf hExtF sta hTLt, hevlt]
                                cases bindParams f.valueTypes.length f.valueTypes tb.params tvs <;> exact ⟨rfl, rfl⟩
                      · have hnzF : (cvConst != 0) = false := Bool.eq_false_iff.mpr hnz
                        rw [hnzF] at hTermSym; simp only [Bool.false_eq_true, ↓reduceIte] at hTermSym; cases hTermSym
                        cases fuel with
                        | zero => exact ⟨rfl, rfl⟩
                        | succ fuel' =>
                            simp only [runSymBlock, runSymBlockPeak, henvc, hcvEq, hnzF, Bool.false_eq_true, ↓reduceIte]
                            cases htb : f.blocks[et]? with
                            | none => simp only [and_self]
                            | some tb =>
                                simp only [hgae, evalSymList_ext hRel.wf hExtF sea hELt, hevle]
                                cases bindParams f.valueTypes.length f.valueTypes tb.params evs <;> exact ⟨rfl, rfl⟩
                  | none =>
                      simp only [hcc] at hTermSym
                      split at hTermSym
                      · rename_i hSame
                        cases hTermSym
                        simp only [Bool.and_eq_true, beq_iff_eq] at hSame
                        rcases hSame with ⟨rfl, rfl⟩
                        have hArgsEq : evs = tvs := by
                          rw [hevlt] at hevle; cases hevle; rfl
                        cases fuel with
                        | zero => exact ⟨rfl, rfl⟩
                        | succ fuel' =>
                            simp only [runSymBlock, runSymBlockPeak, henvc]
                            by_cases hcv : (cv != 0) = true
                            · simp only [hcv, ↓reduceIte]
                              cases htb : f.blocks[tt]? with
                              | none => simp only [and_self]
                              | some tb =>
                                  simp only [hgat, evalSymList_ext hRel.wf hExtF sta hTLt, hevlt]
                                  cases bindParams f.valueTypes.length f.valueTypes tb.params tvs <;> exact ⟨rfl, rfl⟩
                            · have hcvF : (cv != 0) = false := Bool.eq_false_iff.mpr hcv
                              simp only [hcvF, Bool.false_eq_true, ↓reduceIte]
                              cases htb : f.blocks[tt]? with
                              | none => simp only [and_self]
                              | some tb =>
                                  simp only [hgae, hArgsEq, evalSymList_ext hRel.wf hExtF sta hTLt, hevlt]
                                  cases bindParams f.valueTypes.length f.valueTypes tb.params tvs <;> exact ⟨rfl, rfl⟩
                      · cases hTermSym
                        cases fuel with
                        | zero => exact ⟨rfl, rfl⟩
                        | succ fuel' =>
                            simp only [runSymBlock, runSymBlockPeak, henvc, evalSym_ext hRel.wf hExtF hScLt, hevc]
                            by_cases hcv : (cv != 0) = true
                            · simp only [hcv, ↓reduceIte]
                              cases htb : f.blocks[tt]? with
                              | none => simp only [and_self]
                              | some tb =>
                                  simp only [hgat, evalSymList_ext hRel.wf hExtF sta hTLt, hevlt]
                                  cases bindParams f.valueTypes.length f.valueTypes tb.params tvs <;> exact ⟨rfl, rfl⟩
                            · have hcvF : (cv != 0) = false := Bool.eq_false_iff.mpr hcv
                              simp only [hcvF, Bool.false_eq_true, ↓reduceIte]
                              cases htb : f.blocks[et]? with
                              | none => simp only [and_self]
                              | some tb =>
                                  simp only [hgae, evalSymList_ext hRel.wf hExtF sea hELt, hevle]
                                  cases bindParams f.valueTypes.length f.valueTypes tb.params evs <;> exact ⟨rfl, rfl⟩
  | cons instr rest ih =>
      intro nodes nodes2 vm vd vm2 vd2 env defG defB defG2 defB2 effsDone remEffs
            params effVals fuel mem term nodesFinal hEffLen hEffTys hValI hTermOk hSymI hTermSym hRel hExtF hWFF
      simp only [symExecInstrs] at hSymI
      cases h1 : symExecOneInstr m nodes instr vm vd effsDone with
      | none => rw [h1] at hSymI; cases hSymI
      | some st1 =>
          rcases st1 with ⟨nodes1, vm1, vd1, effs1⟩
          rw [h1] at hSymI
          have hLenCheck : (defG.length != f.valueTypes.length || defB.length != f.valueTypes.length) = false := by
            simp only [validateBlockInstrs] at hValI
            cases hc : (defG.length != f.valueTypes.length || defB.length != f.valueTypes.length)
            · rfl
            · rw [hc] at hValI; simp at hValI
          simp only [validateBlockInstrs, hLenCheck, Bool.false_eq_true, ↓reduceIte] at hValI
          have hPureStep : ∀ (dst : Nat) (ty : IntTy) (val : UInt64) (sid : Nat) (nd : SymNode),
              effs1 = effsDone →
              vm1 = vm.set dst sid →
              vd1 = vd.set dst true →
              dst < f.valueTypes.length →
              f.valueTypes[dst]? = some ty →
              validateBlockInstrs m f rest (defG.set dst true) (defB.set dst true) = some (defG2, defB2) →
              ArenaExt nodes nodes1 →
              ArenaWF nodes1 →
              ArenaTyped paramTys effTys nodes1 →
              sid < nodes1.length →
              nodes1[sid]? = some nd →
              symNodeTy nd = ty →
              maskVal ty val = val →
              evalSym nodes1 params effVals sid = some val →
              evalV2Core m fuel mem (.instrs fi bi rest (env.set dst val)) =
                runSymBlock m f fi nodesFinal params term fuel mem effVals remEffs ∧
              evalV2CorePeak w m fuel mem (.instrs fi bi rest (env.set dst val)) =
                runSymBlockPeak w m f fi nodesFinal params term fuel mem effVals remEffs := by
            intro dst ty val sid nd hEff1 hVm1 hVd1 hDstLt hDstTy hValRest hExt1 hWF1 hTyped1 hSidLt hSidGet hNdTy hValM hEv
            subst hEff1 hVm1 hVd1
            have hRel1 : SymEnvRel f paramTys effTys nodes1 params effVals (vm.set dst sid) (vd.set dst true) (env.set dst val) (defB.set dst true) := by
              refine ⟨by simp [hRel.len_vm], by simp [hRel.len_vd], by simp [hRel.len_env], by simp [hRel.len_db],
                hWF1, hTyped1, hRel.paramM, hRel.effM, ?_⟩
              intro v hv
              by_cases hvd : v = dst
              · subst hvd
                exact ⟨by rw [List.getElem?_set_self (by rw [hRel.len_vd]; exact hDstLt)],
                  sid, ty, val, nd,
                  by rw [List.getElem?_set_self (by rw [hRel.len_vm]; exact hDstLt)], hSidLt,
                  hDstTy, hSidGet, hNdTy,
                  by rw [List.getElem?_set_self (by rw [hRel.len_env]; exact hDstLt)], hValM, hEv⟩
              · rw [List.getElem?_set_ne (Ne.symm hvd)] at hv
                rcases hRel.agree v hv with ⟨hvdu, sid0, ty0, val0, nd0, hvm0, hlt0, hty0, hnd0, htynd0, henv0, hmval0, hev0⟩
                exact ⟨by rw [List.getElem?_set_ne (Ne.symm hvd)]; exact hvdu,
                  sid0, ty0, val0, nd0,
                  by rw [List.getElem?_set_ne (Ne.symm hvd)]; exact hvm0,
                  Nat.lt_of_lt_of_le hlt0 hExt1.1, hty0,
                  by rw [hExt1.2 sid0 hlt0]; exact hnd0, htynd0,
                  by rw [List.getElem?_set_ne (Ne.symm hvd)]; exact henv0, hmval0,
                  by rw [evalSym_ext hRel.wf hExt1 hlt0]; exact hev0⟩
            exact ih nodes1 nodes2 (vm.set dst sid) (vd.set dst true) vm2 vd2 (env.set dst val)
              (defG.set dst true) (defB.set dst true) defG2 defB2 effs1 remEffs
              params effVals fuel mem term nodesFinal hEffLen hEffTys hValRest hTermOk hSymI hTermSym hRel1 hExtF hWFF
          -- Now dispatch on `instr`
          unfold evalV2Core evalV2CorePeak
          cases instr with
          | const dst ty val =>
              dsimp only at hValI h1 ⊢
              cases hgd : defG[dst]? with
              | none => simp only [hgd] at hValI; cases hValI
              | some bb =>
                  cases bb with
                  | true => simp only [hgd] at hValI; cases hValI
                  | false =>
                      cases hdt : f.valueTypes[dst]? with
                      | none => simp only [hgd, hdt] at hValI; cases hValI
                      | some dt =>
                          simp only [hgd, hdt] at hValI
                          split at hValI
                          · rename_i hEqTy
                            have hty : dt = ty := beq_iff_eq.mp hEqTy; subst hty
                            have hDstLt : dst < f.valueTypes.length := lt_of_getElem?_some hdt
                            simp only [symExecOneInstr, hRel.len_vm, hRel.len_vd, hDstLt, decide_true, Bool.and_self, ↓reduceIte] at h1
                            cases h1
                            have hI := arenaIntern_spec hRel.wf (node := .const dt (maskVal dt val)) (maskVal_idem dt val)
                            rcases hI with ⟨hExt1, hWF1, hSidLt, hSidGet⟩
                            have hT1 := arenaIntern_typed hRel.typed (node := .const dt (maskVal dt val)) ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
                            simp only [hRel.len_env, hDstLt, ↓reduceIte]
                            exact hPureStep dst dt (maskVal dt val) _ (.const dt (maskVal dt val))
                              rfl rfl rfl hDstLt hdt hValI hExt1 hWF1 hT1 hSidLt hSidGet rfl
                              (maskVal_idem dt val) (evalSym_const hSidGet)
                          · cases hValI
          | copy dst src =>
              dsimp only at hValI h1 ⊢
              cases hgd : defG[dst]? with
              | none => simp only [hgd] at hValI; cases hValI
              | some bb =>
                  cases bb with
                  | true => simp only [hgd] at hValI; cases hValI
                  | false =>
                      cases hds : defB[src]? with
                      | none => simp only [hgd, hds] at hValI; cases hValI
                      | some bs =>
                          cases bs with
                          | false => simp only [hgd, hds] at hValI; cases hValI
                          | true =>
                              cases hdt : f.valueTypes[dst]? with
                              | none => simp only [hgd, hds, hdt] at hValI; cases hValI
                              | some dt =>
                                  cases hst : f.valueTypes[src]? with
                                  | none => simp only [hgd, hds, hdt, hst] at hValI; cases hValI
                                  | some st =>
                                      simp only [hgd, hds, hdt, hst] at hValI
                                      split at hValI
                                      · rename_i hEqTy
                                        have hty : dt = st := beq_iff_eq.mp hEqTy; subst hty
                                        have hDstLt : dst < f.valueTypes.length := lt_of_getElem?_some hdt
                                        rcases hRel.agree src hds with ⟨hvds, sid, ty0, sv, nd, hvms, hLt, hst0, hnd, htynd, henvs, hmsv, hevs⟩
                                        rw [hst] at hst0; cases hst0
                                        simp only [symExecOneInstr, hRel.len_vm, hRel.len_vd, hDstLt, decide_true, Bool.and_self, ↓reduceIte, hvms, hvds] at h1
                                        cases h1
                                        simp only [henvs, hRel.len_env, hDstLt, ↓reduceIte]
                                        exact hPureStep dst dt sv sid nd rfl rfl rfl hDstLt hdt hValI
                                          (ArenaExt.refl nodes) hRel.wf hRel.typed hLt hnd htynd hmsv hevs
                                      · cases hValI
          | binary dst op opTy lhs rhs =>
              dsimp only at hValI h1 ⊢
              cases hgd : defG[dst]? with
              | none => simp only [hgd] at hValI; cases hValI
              | some bb =>
                  cases bb with
                  | true => simp only [hgd] at hValI; cases hValI
                  | false =>
                      cases hdl : defB[lhs]? with
                      | none => simp only [hgd, hdl] at hValI; cases hValI
                      | some bl =>
                          cases bl with
                          | false => simp only [hgd, hdl] at hValI; cases hValI
                          | true =>
                              cases hdr : defB[rhs]? with
                              | none => simp only [hgd, hdl, hdr] at hValI; cases hValI
                              | some br =>
                                  cases br with
                                  | false => simp only [hgd, hdl, hdr] at hValI; cases hValI
                                  | true =>
                                      cases hdt : f.valueTypes[dst]? with
                                      | none => simp only [hgd, hdl, hdr, hdt] at hValI; cases hValI
                                      | some dt =>
                                          cases hlt : f.valueTypes[lhs]? with
                                          | none => simp only [hgd, hdl, hdr, hdt, hlt] at hValI; cases hValI
                                          | some lt =>
                                              cases hrt : f.valueTypes[rhs]? with
                                              | none => simp only [hgd, hdl, hdr, hdt, hlt, hrt] at hValI; cases hValI
                                              | some rt =>
                                                  simp only [hgd, hdl, hdr, hdt, hlt, hrt] at hValI
                                                  split at hValI
                                                  · rename_i hTys
                                                    simp only [Bool.and_eq_true, beq_iff_eq] at hTys
                                                    rcases hTys with ⟨⟨h1t, h2t⟩, h3t⟩
                                                    rw [h1t] at hlt; rw [h2t] at hrt; rw [h3t] at hdt
                                                    have hDstLt : dst < f.valueTypes.length := lt_of_getElem?_some hdt
                                                    rcases hRel.agree lhs hdl with ⟨hvdl, lsid, tyL, lv, ndL, hvml, hLLt, hlt0, hndL, htyL, henvl, hmlv, hevl⟩
                                                    rcases hRel.agree rhs hdr with ⟨hvdr, rsid, tyR, rv, ndR, hvmr, hRLt, hrt0, hndR, htyR, henvr, hmrv, hevr⟩
                                                    rw [hlt] at hlt0; cases hlt0
                                                    rw [hrt] at hrt0; cases hrt0
                                                    simp only [symExecOneInstr, hRel.len_vm, hRel.len_vd, hDstLt, decide_true, Bool.and_self, ↓reduceIte, hvml, hvdl, hvmr, hvdr] at h1
                                                    cases h1
                                                    have hBin := mkSymBinary_spec (op := op) (opTy := opTy) hRel.wf hLLt hRLt ⟨ndL, hndL, htyL⟩ ⟨ndR, hndR, htyR⟩ hevl hevr hmlv hmrv
                                                    rcases hBin with ⟨hExt1, hWF1, hSidLt, ⟨nd, hSidGet, hNdTy⟩, hEv⟩
                                                    have hT1 := mkSymBinary_typed (op := op) (opTy := opTy) (l := lsid) (r := rsid) hRel.typed
                                                    simp only [henvl, henvr, hRel.len_env, hDstLt, ↓reduceIte]
                                                    exact hPureStep dst (op.resultTy opTy) (evalBinOpV2 op opTy lv rv) _ nd
                                                      rfl rfl rfl hDstLt hdt hValI hExt1 hWF1 hT1 hSidLt hSidGet hNdTy
                                                      (evalBinOpV2_masked op opTy lv rv) hEv
                                                  · cases hValI
          | cast dst op srcTy dstTy src =>
              dsimp only at hValI h1 ⊢
              cases hgd : defG[dst]? with
              | none => simp only [hgd] at hValI; cases hValI
              | some bb =>
                  cases bb with
                  | true => simp only [hgd] at hValI; cases hValI
                  | false =>
                      cases hds : defB[src]? with
                      | none => simp only [hgd, hds] at hValI; cases hValI
                      | some bs =>
                          cases bs with
                          | false => simp only [hgd, hds] at hValI; cases hValI
                          | true =>
                              cases hdt : f.valueTypes[dst]? with
                              | none => simp only [hgd, hds, hdt] at hValI; cases hValI
                              | some dt =>
                                  cases hst : f.valueTypes[src]? with
                                  | none => simp only [hgd, hds, hdt, hst] at hValI; cases hValI
                                  | some st =>
                                      simp only [hgd, hds, hdt, hst] at hValI
                                      split at hValI
                                      · rename_i hTys
                                        simp only [Bool.and_eq_true, beq_iff_eq] at hTys
                                        rcases hTys with ⟨⟨hCVal, rfl⟩, rfl⟩
                                        have hDstLt : dst < f.valueTypes.length := lt_of_getElem?_some hdt
                                        rcases hRel.agree src hds with ⟨hvds, ssid, tyS, sv, ndS, hvms, hSLt, hst0, hndS, htyS, henvs, hmsv, hevs⟩
                                        rw [hst] at hst0; cases hst0
                                        simp only [symExecOneInstr, hRel.len_vm, hRel.len_vd, hDstLt, decide_true, Bool.and_self, ↓reduceIte, hvms, hvds] at h1
                                        cases h1
                                        have hCast := mkSymCast_spec hRel.wf hCVal hSLt ⟨ndS, hndS, htyS⟩ hevs hmsv hRel.paramMask hRel.effMask
                                        rcases hCast with ⟨hExt1, hWF1, hSidLt, ⟨nd, hSidGet, hNdTy⟩, hEv⟩
                                        have hT1 := mkSymCast_typed (op := op) (sTy := st) (dTy := dt) (s := ssid) hRel.typed
                                        simp only [henvs, hRel.len_env, hDstLt, ↓reduceIte]
                                        exact hPureStep dst dt (evalCastV2 op st dt sv) _ nd
                                          rfl rfl rfl hDstLt hdt hValI hExt1 hWF1 hT1 hSidLt hSidGet hNdTy
                                          (evalCastV2_masked op st dt sv) hEv
                                      · cases hValI
          | load dst width signed dstTy addr =>
              dsimp only at hValI h1 ⊢
              split at hValI
              · cases hValI
              · cases hgd : defG[dst]? with
                | none => simp only [hgd] at hValI; cases hValI
                | some bb =>
                    cases bb with
                    | true => simp only [hgd] at hValI; cases hValI
                    | false =>
                        cases hda : defB[addr]? with
                        | none => simp only [hgd, hda] at hValI; cases hValI
                        | some ba =>
                            cases ba with
                            | false => simp only [hgd, hda] at hValI; cases hValI
                            | true =>
                                cases hdt : f.valueTypes[dst]? with
                                | none => simp only [hgd, hda, hdt] at hValI; cases hValI
                                | some dt =>
                                    cases hat : f.valueTypes[addr]? with
                                    | none => simp only [hgd, hda, hdt, hat] at hValI; cases hValI
                                    | some aty =>
                                        simp only [hgd, hda, hdt, hat] at hValI
                                        split at hValI
                                        · rename_i hTys
                                          simp only [Bool.and_eq_true, beq_iff_eq] at hTys
                                          rcases hTys with ⟨⟨_, _⟩, rfl⟩
                                          have hDstLt : dst < f.valueTypes.length := lt_of_getElem?_some hdt
                                          rcases hRel.agree addr hda with ⟨hvda, asid, _, av, _, hvma, hALt, _, _, _, henva, _, heva⟩
                                          simp only [symExecOneInstr, hRel.len_vm, hRel.len_vd, hDstLt, decide_true, Bool.and_self, ↓reduceIte, hvma, hvda] at h1
                                          cases h1
                                          rcases symExecInstrs_append_effs m rest _ _ _ _ _ _ _ _ hSymI with ⟨remTail, hEffTail⟩
                                          have hRemSplit : remEffs = (.load width signed dt asid) :: remTail := by
                                            rw [List.append_assoc] at hEffTail
                                            exact List.append_cancel_left hEffTail
                                          subst hRemSplit
                                          have hCurEffTy : effTys[effsDone.length]? = some (some dt) := by
                                            have := hEffTys effsDone.length (.load width signed dt asid) (by simp)
                                            simpa [symEffectResultTy] using this
                                          have hI := arenaIntern_spec hRel.wf (node := .effectVal effsDone.length dt) trivial
                                          rcases hI with ⟨hExt1, hWF1, hSidLt, hSidGet⟩
                                          have hT1 := arenaIntern_typed hRel.typed (node := .effectVal effsDone.length dt)
                                            ⟨fun _ _ h => (by cases h), fun i t h => (by cases h; exact hCurEffTy)⟩
                                          have hExt12 : ArenaExt (arenaIntern nodes (.effectVal effsDone.length dt)).1 nodes2 :=
                                            symExecInstrs_ext m rest _ _ _ _ _ _ _ _ hSymI
                                          have hExtF0 : ArenaExt nodes nodesFinal :=
                                            ArenaExt.trans (ArenaExt.trans hExt1 hExt12) hExtF
                                          simp only [runSymBlock, runSymBlockPeak, evalSym_ext hRel.wf hExtF0 hALt, heva, henva, hRel.len_env, hDstLt, ↓reduceIte]
                                          cases hld : memLoadLE mem av.toUInt32 width with
                                          | error e => exact ⟨rfl, rfl⟩
                                          | ok raw =>
                                              dsimp only
                                              let loaded := if signed then maskVal dt (sextToU64 width.asIntTy raw) else maskVal dt raw
                                              have hLoadedM : maskVal dt loaded = loaded := by
                                                dsimp only [loaded]; split <;> exact maskVal_idem dt _
                                              have hEffM1 : ∀ (eidx : Nat) t w, effTys[eidx]? = some (some t) → (effVals ++ [loaded])[eidx]? = some w → maskVal t w = w := by
                                                intro eidx t w het hw
                                                by_cases hlt : eidx < effVals.length
                                                · rw [List.getElem?_append_left hlt] at hw; exact hRel.effM eidx t w het hw
                                                · have heq : eidx = effVals.length := by
                                                    have hlen := lt_of_getElem?_some hw
                                                    simp at hlen; omega
                                                  subst heq; simp at hw; subst hw
                                                  rw [← hEffLen] at het; rw [hCurEffTy] at het; cases het
                                                  exact hLoadedM
                                              have hRel1 : SymEnvRel f paramTys effTys (arenaIntern nodes (.effectVal effsDone.length dt)).1 params (effVals ++ [loaded])
                                                  (vm.set dst (arenaIntern nodes (.effectVal effsDone.length dt)).2) (vd.set dst true)
                                                  (env.set dst loaded) (defB.set dst true) := by
                                                refine ⟨by simp [hRel.len_vm], by simp [hRel.len_vd], by simp [hRel.len_env], by simp [hRel.len_db],
                                                  hWF1, hT1, hRel.paramM, hEffM1, ?_⟩
                                                intro v hv
                                                by_cases hvd : v = dst
                                                · subst hvd
                                                  refine ⟨by rw [List.getElem?_set_self (by rw [hRel.len_vd]; exact hDstLt)],
                                                    _, dt, loaded, .effectVal effsDone.length dt,
                                                    by rw [List.getElem?_set_self (by rw [hRel.len_vm]; exact hDstLt)], hSidLt,
                                                    hdt, hSidGet, rfl,
                                                    by rw [List.getElem?_set_self (by rw [hRel.len_env]; exact hDstLt)], hLoadedM, ?_⟩
                                                  rw [evalSym_effectVal hSidGet, hEffLen]; simp
                                                · rw [List.getElem?_set_ne (Ne.symm hvd)] at hv
                                                  rcases hRel.agree v hv with ⟨hvdu, sid0, ty0, val0, nd0, hvm0, hlt0, hty0, hnd0, htynd0, henv0, hmval0, hev0⟩
                                                  refine ⟨by rw [List.getElem?_set_ne (Ne.symm hvd)]; exact hvdu,
                                                    sid0, ty0, val0, nd0,
                                                    by rw [List.getElem?_set_ne (Ne.symm hvd)]; exact hvm0,
                                                    Nat.lt_of_lt_of_le hlt0 hExt1.1, hty0,
                                                    by rw [hExt1.2 sid0 hlt0]; exact hnd0, htynd0,
                                                    by rw [List.getElem?_set_ne (Ne.symm hvd)]; exact henv0, hmval0, ?_⟩
                                                  rw [evalSym_ext hRel.wf hExt1 hlt0]
                                                  exact evalSym_effVals_append hRel.wf hev0
                                              exact ih _ nodes2 _ _ vm2 vd2 (env.set dst loaded)
                                                (defG.set dst true) (defB.set dst true) defG2 defB2
                                                (effsDone ++ [.load width signed dt asid]) remTail
                                                params (effVals ++ [loaded]) fuel mem term nodesFinal
                                                (by simp [hEffLen])
                                                (fun k e hk => hEffTys k e (by simpa [List.append_assoc] using hk))
                                                hValI hTermOk
                                                (by simpa [List.append_assoc] using hSymI)
                                                hTermSym hRel1 hExtF hWFF
                                        · cases hValI
          | store width addr val =>
              dsimp only at hValI h1 ⊢
              split at hValI
              · cases hValI
              · cases hda : defB[addr]? with
                | none => simp only [hda] at hValI; cases hValI
                | some ba =>
                    cases ba with
                    | false => simp only [hda] at hValI; cases hValI
                    | true =>
                        cases hdv : defB[val]? with
                        | none => simp only [hda, hdv] at hValI; cases hValI
                        | some bv =>
                            cases bv with
                            | false => simp only [hda, hdv] at hValI; cases hValI
                            | true =>
                                cases hat : f.valueTypes[addr]? with
                                | none => simp only [hda, hdv, hat] at hValI; cases hValI
                                | some aty =>
                                    cases hvt : f.valueTypes[val]? with
                                    | none => simp only [hda, hdv, hat, hvt] at hValI; cases hValI
                                    | some vty =>
                                        simp only [hda, hdv, hat, hvt] at hValI
                                        split at hValI
                                        · rcases hRel.agree addr hda with ⟨hvda, asid, _, av, _, hvma, hALt, _, _, _, henva, _, heva⟩
                                          rcases hRel.agree val hdv with ⟨hvdv, vsid, _, vv, _, hvmv, hVLt, _, _, _, henvv, _, hevv⟩
                                          simp only [symExecOneInstr, hvma, hvda, hvmv, hvdv] at h1
                                          cases h1
                                          rcases symExecInstrs_append_effs m rest _ _ _ _ _ _ _ _ hSymI with ⟨remTail, hEffTail⟩
                                          have hRemSplit : remEffs = (.store width asid vsid) :: remTail := by
                                            rw [List.append_assoc] at hEffTail
                                            exact List.append_cancel_left hEffTail
                                          subst hRemSplit
                                          have hCurEffTy : effTys[effsDone.length]? = some none := by
                                            have := hEffTys effsDone.length (.store width asid vsid) (by simp)
                                            simpa [symEffectResultTy] using this
                                          have hExt12 : ArenaExt nodes nodes2 :=
                                            symExecInstrs_ext m rest _ _ _ _ _ _ _ _ hSymI
                                          have hExtF0 : ArenaExt nodes nodesFinal := ArenaExt.trans hExt12 hExtF
                                          simp only [runSymBlock, runSymBlockPeak, evalSym_ext hRel.wf hExtF0 hALt, heva,
                                            evalSym_ext hRel.wf hExtF0 hVLt, hevv, henva, henvv]
                                          cases hst : memStoreLE mem av.toUInt32 width vv with
                                          | error e => exact ⟨rfl, rfl⟩
                                          | ok mem' =>
                                              dsimp only
                                              have hEffM1 : ∀ (eidx : Nat) t w, effTys[eidx]? = some (some t) → (effVals ++ [0])[eidx]? = some w → maskVal t w = w := by
                                                intro eidx t w het hw
                                                by_cases hlt : eidx < effVals.length
                                                · rw [List.getElem?_append_left hlt] at hw; exact hRel.effM eidx t w het hw
                                                · have heq : eidx = effVals.length := by
                                                    have hlen := lt_of_getElem?_some hw
                                                    simp at hlen; omega
                                                  subst heq; rw [← hEffLen] at het; rw [hCurEffTy] at het; cases het
                                              have hRel1 : SymEnvRel f paramTys effTys nodes params (effVals ++ [0]) vm vd env defB := by
                                                refine ⟨hRel.len_vm, hRel.len_vd, hRel.len_env, hRel.len_db,
                                                  hRel.wf, hRel.typed, hRel.paramM, hEffM1, ?_⟩
                                                intro v hv
                                                rcases hRel.agree v hv with ⟨hvdu, sid0, ty0, val0, nd0, hvm0, hlt0, hty0, hnd0, htynd0, henv0, hmval0, hev0⟩
                                                exact ⟨hvdu, sid0, ty0, val0, nd0, hvm0, hlt0, hty0, hnd0, htynd0, henv0, hmval0,
                                                  evalSym_effVals_append hRel.wf hev0⟩
                                              exact ih nodes nodes2 vm vd vm2 vd2 env defG defB defG2 defB2
                                                (effsDone ++ [.store width asid vsid]) remTail
                                                params (effVals ++ [0]) fuel mem' term nodesFinal
                                                (by simp [hEffLen])
                                                (fun k e hk => hEffTys k e (by simpa [List.append_assoc] using hk))
                                                hValI hTermOk
                                                (by simpa [List.append_assoc] using hSymI)
                                                hTermSym hRel1 hExtF hWFF
                                        · cases hValI
          | call dst callee args =>
              dsimp only at hValI h1 ⊢
              cases hgd : defG[dst]? with
              | none => simp only [hgd] at hValI; cases hValI
              | some bb =>
                  cases bb with
                  | true => simp only [hgd] at hValI; cases hValI
                  | false =>
                      simp only [hgd] at hValI
                      split at hValI
                      · rename_i hCallOk
                        unfold checkCallArgs at hCallOk
                        cases hcf : m.functions[callee]? with
                        | none => rw [hcf] at hCallOk; cases hCallOk
                        | some cf =>
                            cases hdt : f.valueTypes[dst]? with
                            | none => rw [hcf, hdt] at hCallOk; cases hCallOk
                            | some dt =>
                                simp only [hcf, hdt] at hCallOk
                                cases hcb0 : cf.blocks[0]? with
                                | none => simp only [hcb0] at hCallOk; cases hCallOk
                                | some cb0 =>
                                    simp only [hcb0] at hCallOk
                                    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hCallOk
                                    rcases hCallOk with ⟨⟨⟨hLenA1, hLenA2⟩, hDtEq⟩, hArgAll⟩
                                    subst hDtEq
                                    have hDstLt : dst < f.valueTypes.length := lt_of_getElem?_some hdt
                                    have hDefArgs : ∀ a ∈ args, defB[a]? = some true := by
                                      intro a ha
                                      rcases List.getElem_of_mem ha with ⟨k, hk, rfl⟩
                                      have hkp : k < cb0.params.length := by omega
                                      have hmem : (args[k], cb0.params[k]) ∈ args.zip cb0.params := by
                                        rw [List.mem_iff_getElem]
                                        exact ⟨k, by simp; omega, by simp⟩
                                      have hall := hArgAll _ hmem
                                      cases hd : defB[args[k]]? with
                                      | none => rw [hd] at hall; cases hall
                                      | some b0 =>
                                          cases b0 with
                                          | false => rw [hd] at hall; cases hall
                                          | true => rfl
                                    simp only [symExecOneInstr, hRel.len_vm, hRel.len_vd, hDstLt, decide_true, Bool.and_self, ↓reduceIte, hcf] at h1
                                    cases hma : mapSymIds vm vd args with
                                    | none => rw [hma] at h1; cases h1
                                    | some sargs =>
                                        rw [hma] at h1; cases h1
                                        rcases mapSymIds_gatherArgs hRel args sargs hDefArgs hma with ⟨hSLt, callArgs, hga, hevl⟩
                                        rcases symExecInstrs_append_effs m rest _ _ _ _ _ _ _ _ hSymI with ⟨remTail, hEffTail⟩
                                        have hRemSplit : remEffs = (.call callee sargs) :: remTail := by
                                          rw [List.append_assoc] at hEffTail
                                          exact List.append_cancel_left hEffTail
                                        subst hRemSplit
                                        have hCurEffTy : effTys[effsDone.length]? = some (some cf.retTy) := by
                                          have := hEffTys effsDone.length (.call callee sargs) (by simp)
                                          simpa [symEffectResultTy, hcf] using this
                                        have hI := arenaIntern_spec hRel.wf (node := .effectVal effsDone.length cf.retTy) trivial
                                        rcases hI with ⟨hExt1, hWF1, hSidLt, hSidGet⟩
                                        have hT1 := arenaIntern_typed hRel.typed (node := .effectVal effsDone.length cf.retTy)
                                          ⟨fun _ _ h => (by cases h), fun i t h => (by cases h; exact hCurEffTy)⟩
                                        have hExt12 : ArenaExt (arenaIntern nodes (.effectVal effsDone.length cf.retTy)).1 nodes2 :=
                                          symExecInstrs_ext m rest _ _ _ _ _ _ _ _ hSymI
                                        have hExtF0 : ArenaExt nodes nodesFinal :=
                                          ArenaExt.trans (ArenaExt.trans hExt1 hExt12) hExtF
                                        simp only [runSymBlock, runSymBlockPeak, evalSymList_ext hRel.wf hExtF0 sargs hSLt, hevl,
                                          hRel.len_env, hDstLt, ↓reduceIte, hga]
                                        cases fuel with
                                        | zero => exact ⟨rfl, rfl⟩
                                        | succ fuel' =>
                                            simp only [hcf, hcb0]
                                            cases hbp : bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                                            | error e => exact ⟨rfl, rfl⟩
                                            | ok cenv =>
                                                dsimp only
                                                cases hcal : evalV2Core m fuel' mem (.block callee 0 cenv) with
                                                | error e => exact ⟨rfl, rfl⟩
                                                | ok res =>
                                                    rcases res with ⟨retVal, mem2, remFuel⟩
                                                    dsimp only
                                                    have hRetM : maskVal cf.retTy retVal = retVal :=
                                                      evalV2Core_result_masked m fuel' mem (.block callee 0 cenv) retVal mem2 remFuel cf hcal hcf
                                                    have hEffM1 : ∀ (eidx : Nat) t w, effTys[eidx]? = some (some t) → (effVals ++ [retVal])[eidx]? = some w → maskVal t w = w := by
                                                      intro eidx t w het hw
                                                      by_cases hlt : eidx < effVals.length
                                                      · rw [List.getElem?_append_left hlt] at hw; exact hRel.effM eidx t w het hw
                                                      · have heq : eidx = effVals.length := by
                                                          have hlen := lt_of_getElem?_some hw
                                                          simp at hlen; omega
                                                        subst heq; simp at hw; subst hw
                                                        rw [← hEffLen] at het; rw [hCurEffTy] at het; cases het
                                                        exact hRetM
                                                    have hRel1 : SymEnvRel f paramTys effTys (arenaIntern nodes (.effectVal effsDone.length cf.retTy)).1 params (effVals ++ [retVal])
                                                        (vm.set dst (arenaIntern nodes (.effectVal effsDone.length cf.retTy)).2) (vd.set dst true)
                                                        (env.set dst retVal) (defB.set dst true) := by
                                                      refine ⟨by simp [hRel.len_vm], by simp [hRel.len_vd], by simp [hRel.len_env], by simp [hRel.len_db],
                                                        hWF1, hT1, hRel.paramM, hEffM1, ?_⟩
                                                      intro v hv
                                                      by_cases hvd : v = dst
                                                      · subst hvd
                                                        refine ⟨by rw [List.getElem?_set_self (by rw [hRel.len_vd]; exact hDstLt)],
                                                          _, cf.retTy, retVal, .effectVal effsDone.length cf.retTy,
                                                          by rw [List.getElem?_set_self (by rw [hRel.len_vm]; exact hDstLt)], hSidLt,
                                                          hdt, hSidGet, rfl,
                                                          by rw [List.getElem?_set_self (by rw [hRel.len_env]; exact hDstLt)], hRetM, ?_⟩
                                                        rw [evalSym_effectVal hSidGet, hEffLen]; simp
                                                      · rw [List.getElem?_set_ne (Ne.symm hvd)] at hv
                                                        rcases hRel.agree v hv with ⟨hvdu, sid0, ty0, val0, nd0, hvm0, hlt0, hty0, hnd0, htynd0, henv0, hmval0, hev0⟩
                                                        refine ⟨by rw [List.getElem?_set_ne (Ne.symm hvd)]; exact hvdu,
                                                          sid0, ty0, val0, nd0,
                                                          by rw [List.getElem?_set_ne (Ne.symm hvd)]; exact hvm0,
                                                          Nat.lt_of_lt_of_le hlt0 hExt1.1, hty0,
                                                          by rw [hExt1.2 sid0 hlt0]; exact hnd0, htynd0,
                                                          by rw [List.getElem?_set_ne (Ne.symm hvd)]; exact henv0, hmval0, ?_⟩
                                                        rw [evalSym_ext hRel.wf hExt1 hlt0]
                                                        exact evalSym_effVals_append hRel.wf hev0
                                                    have hih := ih _ nodes2 _ _ vm2 vd2 (env.set dst retVal)
                                                      (defG.set dst true) (defB.set dst true) defG2 defB2
                                                      (effsDone ++ [.call callee sargs]) remTail
                                                      params (effVals ++ [retVal]) (min remFuel fuel') mem2 term nodesFinal
                                                      (by simp [hEffLen])
                                                      (fun k e hk => hEffTys k e (by simpa [List.append_assoc] using hk))
                                                      hValI hTermOk
                                                      (by simpa [List.append_assoc] using hSymI)
                                                      hTermSym hRel1 hExtF hWFF
                                                    exact ⟨hih.1, congrArg (max _) hih.2⟩
                      · cases hValI

/-! ## Section 5: Block Factorization & Module-Level Strong Induction -/

private theorem validateFunctionV2_blocks {m : ModuleV2} {f : FunctionV2}
    (hf : validateFunctionV2 m f = true) :
    ∀ (bi : Nat) (b : BlockV2), f.blocks[bi]? = some b →
      ∃ defG defG', defG.length = f.valueTypes.length ∧ validateSingleBlockV2 m f b defG = some defG' := by
  unfold validateFunctionV2 at hf
  split at hf
  · cases hf
  · cases hb0 : f.blocks[0]? with
    | none => rw [hb0] at hf; cases hf
    | some b0 =>
        simp only [hb0] at hf
        split at hf
        · cases hf
        · have hGo : ∀ bs defG, defG.length = f.valueTypes.length →
              validateFunctionV2.go m f bs defG = true →
              ∀ (k : Nat) (b : BlockV2), bs[k]? = some b →
                ∃ dg dg', dg.length = f.valueTypes.length ∧ validateSingleBlockV2 m f b dg = some dg' := by
            intro bs
            induction bs with
            | nil => intro _ _ _ k b h; cases h
            | cons x xs ih =>
                intro defG hLen hTrue k b hk
                simp only [validateFunctionV2.go] at hTrue
                cases h1 : validateSingleBlockV2 m f x defG with
                | none => rw [h1] at hTrue; cases hTrue
                | some defG1 =>
                    rw [h1] at hTrue
                    cases k with
                    | zero =>
                        simp at hk; subst hk
                        exact ⟨defG, defG1, hLen, h1⟩
                    | succ k' =>
                        have hLen1 : defG1.length = f.valueTypes.length := by
                          unfold validateSingleBlockV2 at h1
                          dsimp only at h1
                          cases hp : validateBlockParams f.valueTypes.length x.params defG (List.replicate f.valueTypes.length false) with
                          | none => simp only [hp] at h1; cases h1
                          | some p1 =>
                              rcases p1 with ⟨dg1, db1⟩; simp only [hp] at h1
                              have hL1 : ∀ ps dg db dg' db', dg.length = f.valueTypes.length →
                                  validateBlockParams f.valueTypes.length ps dg db = some (dg', db') →
                                  dg'.length = f.valueTypes.length := by
                                intro ps; induction ps with
                                | nil => intro dg db dg' db' hl h; simp [validateBlockParams] at h; rcases h with ⟨rfl, _⟩; exact hl
                                | cons p ps ihp =>
                                    intro dg db dg' db' hl h
                                    simp only [validateBlockParams] at h
                                    split at h
                                    · cases h
                                    · cases hgp : dg[p]? with
                                      | none => rw [hgp] at h; cases h
                                      | some bb =>
                                          cases bb with
                                          | true => rw [hgp] at h; cases h
                                          | false => rw [hgp] at h; exact ihp _ _ _ _ (by simp [hl]) h
                              have hdg1 := hL1 x.params defG _ dg1 db1 hLen hp
                              cases hi : validateBlockInstrs m f x.instrs dg1 db1 with
                              | none => simp only [hi] at h1; cases h1
                              | some p2 =>
                                  rcases p2 with ⟨dg2, db2⟩; simp only [hi] at h1
                                  have hdg2Eq : dg2 = defG1 := (ite_some_eq_some h1).2
                                  subst dg2
                                  have hL2 : ∀ is dg db dg' db', dg.length = f.valueTypes.length →
                                      validateBlockInstrs m f is dg db = some (dg', db') →
                                      dg'.length = f.valueTypes.length := by
                                    intro is; induction is with
                                    | nil => intro dg db dg' db' hl h; simp [validateBlockInstrs] at h; rcases h with ⟨rfl, _⟩; exact hl
                                    | cons ins rest ihi =>
                                        intro dg db dg' db' hl h
                                        simp only [validateBlockInstrs] at h
                                        split at h
                                        · cases h
                                        · cases ins with
                                          | const dst _ _ =>
                                              dsimp only at h
                                              cases h1a : dg[dst]? with
                                              | none => simp only [h1a] at h; cases h
                                              | some b1 =>
                                                  cases b1 with
                                                  | true => simp only [h1a] at h; cases h
                                                  | false =>
                                                      cases h2a : f.valueTypes[dst]? with
                                                      | none => simp only [h1a, h2a] at h; cases h
                                                      | some _ => simp only [h1a, h2a] at h; split at h; exact ihi _ _ _ _ (by simp [hl]) h; cases h
                                          | copy dst src =>
                                              dsimp only at h
                                              cases h1a : dg[dst]? with
                                              | none => simp only [h1a] at h; cases h
                                              | some b1 =>
                                                  cases b1 with
                                                  | true => simp only [h1a] at h; cases h
                                                  | false =>
                                                      cases h2a : db[src]? with
                                                      | none => simp only [h1a, h2a] at h; cases h
                                                      | some b2 =>
                                                          cases b2 with
                                                          | false => simp only [h1a, h2a] at h; cases h
                                                          | true =>
                                                              cases h3a : f.valueTypes[dst]? with
                                                              | none => simp only [h1a, h2a, h3a] at h; cases h
                                                              | some _ =>
                                                                  cases h4a : f.valueTypes[src]? with
                                                                  | none => simp only [h1a, h2a, h3a, h4a] at h; cases h
                                                                  | some _ => simp only [h1a, h2a, h3a, h4a] at h; split at h; exact ihi _ _ _ _ (by simp [hl]) h; cases h
                                          | binary dst _ _ lhs rhs =>
                                              dsimp only at h
                                              cases h1a : dg[dst]? with
                                              | none => simp only [h1a] at h; cases h
                                              | some b1 =>
                                                  cases b1 with
                                                  | true => simp only [h1a] at h; cases h
                                                  | false =>
                                                      cases h2a : db[lhs]? with
                                                      | none => simp only [h1a, h2a] at h; cases h
                                                      | some b2 =>
                                                          cases b2 with
                                                          | false => simp only [h1a, h2a] at h; cases h
                                                          | true =>
                                                              cases h3a : db[rhs]? with
                                                              | none => simp only [h1a, h2a, h3a] at h; cases h
                                                              | some b3 =>
                                                                  cases b3 with
                                                                  | false => simp only [h1a, h2a, h3a] at h; cases h
                                                                  | true =>
                                                                      cases h4a : f.valueTypes[dst]? with
                                                                      | none => simp only [h1a, h2a, h3a, h4a] at h; cases h
                                                                      | some _ =>
                                                                          cases h5a : f.valueTypes[lhs]? with
                                                                          | none => simp only [h1a, h2a, h3a, h4a, h5a] at h; cases h
                                                                          | some _ =>
                                                                              cases h6a : f.valueTypes[rhs]? with
                                                                              | none => simp only [h1a, h2a, h3a, h4a, h5a, h6a] at h; cases h
                                                                              | some _ => simp only [h1a, h2a, h3a, h4a, h5a, h6a] at h; split at h; exact ihi _ _ _ _ (by simp [hl]) h; cases h
                                          | cast dst _ _ _ src =>
                                              dsimp only at h
                                              cases h1a : dg[dst]? with
                                              | none => simp only [h1a] at h; cases h
                                              | some b1 =>
                                                  cases b1 with
                                                  | true => simp only [h1a] at h; cases h
                                                  | false =>
                                                      cases h2a : db[src]? with
                                                      | none => simp only [h1a, h2a] at h; cases h
                                                      | some b2 =>
                                                          cases b2 with
                                                          | false => simp only [h1a, h2a] at h; cases h
                                                          | true =>
                                                              cases h3a : f.valueTypes[dst]? with
                                                              | none => simp only [h1a, h2a, h3a] at h; cases h
                                                              | some _ =>
                                                                  cases h4a : f.valueTypes[src]? with
                                                                  | none => simp only [h1a, h2a, h3a, h4a] at h; cases h
                                                                  | some _ => simp only [h1a, h2a, h3a, h4a] at h; split at h; exact ihi _ _ _ _ (by simp [hl]) h; cases h
                                          | load dst _ _ _ addr =>
                                              dsimp only at h
                                              split at h
                                              · cases h
                                              · cases h1a : dg[dst]? with
                                                | none => simp only [h1a] at h; cases h
                                                | some b1 =>
                                                    cases b1 with
                                                    | true => simp only [h1a] at h; cases h
                                                    | false =>
                                                        cases h2a : db[addr]? with
                                                        | none => simp only [h1a, h2a] at h; cases h
                                                        | some b2 =>
                                                            cases b2 with
                                                            | false => simp only [h1a, h2a] at h; cases h
                                                            | true =>
                                                                cases h3a : f.valueTypes[dst]? with
                                                                | none => simp only [h1a, h2a, h3a] at h; cases h
                                                                | some _ =>
                                                                    cases h4a : f.valueTypes[addr]? with
                                                                    | none => simp only [h1a, h2a, h3a, h4a] at h; cases h
                                                                    | some _ => simp only [h1a, h2a, h3a, h4a] at h; split at h; exact ihi _ _ _ _ (by simp [hl]) h; cases h
                                          | store _ addr val =>
                                              dsimp only at h
                                              split at h
                                              · cases h
                                              · cases h1a : db[addr]? with
                                                | none => simp only [h1a] at h; cases h
                                                | some b1 =>
                                                    cases b1 with
                                                    | false => simp only [h1a] at h; cases h
                                                    | true =>
                                                        cases h2a : db[val]? with
                                                        | none => simp only [h1a, h2a] at h; cases h
                                                        | some b2 =>
                                                            cases b2 with
                                                            | false => simp only [h1a, h2a] at h; cases h
                                                            | true =>
                                                                cases h3a : f.valueTypes[addr]? with
                                                                | none => simp only [h1a, h2a, h3a] at h; cases h
                                                                | some _ =>
                                                                    cases h4a : f.valueTypes[val]? with
                                                                    | none => simp only [h1a, h2a, h3a, h4a] at h; cases h
                                                                    | some _ => simp only [h1a, h2a, h3a, h4a] at h; split at h; exact ihi _ _ _ _ hl h; cases h
                                          | call dst _ _ =>
                                              dsimp only at h
                                              cases h1a : dg[dst]? with
                                              | none => simp only [h1a] at h; cases h
                                              | some b1 =>
                                                  cases b1 with
                                                  | true => simp only [h1a] at h; cases h
                                                  | false => simp only [h1a] at h; split at h; exact ihi _ _ _ _ (by simp [hl]) h; cases h
                                  exact hL2 x.instrs dg1 db1 defG1 db2 hdg1 hi
                        exact ih defG1 hLen1 hTrue k' b hk
          exact hGo f.blocks (List.replicate f.valueTypes.length false) (by simp) hf

/-- Helper: mask a list of concrete parameter values according to a block's parameter types. -/
def maskParamList (f : FunctionV2) : List Nat → List UInt64 → List UInt64
  | [], _ => []
  | _, [] => []
  | p :: ps, v :: vs =>
      let mv := match f.valueTypes[p]? with
        | some ty => maskVal ty v
        | none => v
      mv :: maskParamList f ps vs

private theorem maskParamList_getElem (f : FunctionV2) :
    ∀ params vals k p v ty,
      k < params.length → params[k]? = some p → vals[k]? = some v → f.valueTypes[p]? = some ty →
      (maskParamList f params vals)[k]? = some (maskVal ty v)
  | [], _, _, _, _, _, hk, _, _, _ => by simp at hk
  | _ :: _, [], k, _, _, _, _, _, hv, _ => by cases hv
  | p0 :: ps, v0 :: vs, 0, p, v, ty, _, hp, hv, hty => by
      simp at hp hv; subst hp hv
      simp [maskParamList, hty]
  | p0 :: ps, v0 :: vs, k + 1, p, v, ty, hk, hp, hv, hty => by
      simp only [maskParamList, List.getElem?_cons_succ]
      exact maskParamList_getElem f ps vs k p v ty (by simp at hk; omega) hp hv hty

private theorem maskParamList_eq_of_paramTypesMatch (f1 f2 : FunctionV2) :
    ∀ p1 p2 vals,
      paramTypesMatch f1 p1 f2 p2 = true →
      maskParamList f1 p1 vals = maskParamList f2 p2 vals
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [paramTypesMatch] at h
  | _ :: _, [], _, h => by simp [paramTypesMatch] at h
  | a :: as, b :: bs, [], _ => rfl
  | a :: as, b :: bs, v :: vs, h => by
      unfold paramTypesMatch at h
      simp only [List.length_cons, beq_iff_eq, Nat.succ.injEq, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true] at h
      rcases h with ⟨hLen, hHead, hTail⟩
      cases ha : f1.valueTypes[a]? with
      | none => rw [ha] at hHead; cases hHead
      | some t1 =>
          cases hb : f2.valueTypes[b]? with
          | none => rw [ha, hb] at hHead; cases hHead
          | some t2 =>
              rw [ha, hb] at hHead
              have ht : t1 = t2 := beq_iff_eq.mp hHead
              subst ht
              simp only [maskParamList, ha, hb]
              congr 1
              apply maskParamList_eq_of_paramTypesMatch f1 f2 as bs vs
              unfold paramTypesMatch
              simp [hLen, hTail]

private theorem bindParams_ok_of_valid (f : FunctionV2) :
    ∀ params vals defG defB defG' defB' env,
      params.length = vals.length →
      env.length = f.valueTypes.length →
      defG.length = f.valueTypes.length →
      defB.length = f.valueTypes.length →
      validateBlockParams f.valueTypes.length params defG defB = some (defG', defB') →
      ∃ env', bindParams.go f.valueTypes params vals env = .ok env'
  | [], [], _, _, _, _, env, _, _, _, _, _ => ⟨env, rfl⟩
  | [], _ :: _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h, _, _, _, _ => by simp at h
  | p :: ps, v :: vs, defG, defB, defG', defB', env, hLen, hEnv, hdg, hdb, hVal => by
      simp only [validateBlockParams, hdg, hdb, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hVal
      cases hgp : defG[p]? with
      | none => rw [hgp] at hVal; cases hVal
      | some bb =>
          cases bb with
          | true => rw [hgp] at hVal; cases hVal
          | false =>
              rw [hgp] at hVal
              have hpLt : p < f.valueTypes.length := by
                rw [← hdg]; exact lt_of_getElem?_some hgp
              have hty : ∃ ty, f.valueTypes[p]? = some ty := ⟨f.valueTypes[p], by simp [hpLt]⟩
              rcases hty with ⟨ty, hty⟩
              simp only [bindParams.go, hEnv, hpLt, ↓reduceIte, hty]
              exact bindParams_ok_of_valid f ps vs (defG.set p true) (defB.set p true) defG' defB'
                (env.set p (maskVal ty v)) (by simp at hLen; exact hLen)
                (by simp [hEnv]) (by simp [hdg]) (by simp [hdb]) hVal

private theorem blockParamTys_getElem {f : FunctionV2} {params : List Nat} {k p : Nat} {ty : IntTy}
    (hp : params[k]? = some p) (hty : f.valueTypes[p]? = some ty) :
    (blockParamTys f params)[k]? = some ty := by
  unfold blockParamTys
  simp only [List.getElem?_map, hp, Option.map_some]
  congr 1
  unfold List.getD
  simp [hty]

private theorem maskParamList_masked (f : FunctionV2) :
    ∀ (params : List Nat) (vals : List UInt64) (idx : Nat) (ty : IntTy) (w : UInt64),
      (∀ (k p : Nat), params[k]? = some p → ∃ t, f.valueTypes[p]? = some t) →
      (blockParamTys f params)[idx]? = some ty →
      (maskParamList f params vals)[idx]? = some w →
      maskVal ty w = w
  | [], _, _, _, _, _, hpt, _ => by simp [blockParamTys] at hpt
  | _ :: _, [], _, _, _, _, _, hw => by simp [maskParamList] at hw
  | p :: ps, v :: vs, 0, ty, w, hAll, hpt, hw => by
      rcases hAll 0 p rfl with ⟨t, ht⟩
      have hpt0 := blockParamTys_getElem (params := p :: ps) (k := 0) rfl ht
      rw [hpt0] at hpt; cases hpt
      simp [maskParamList, ht] at hw; subst hw
      exact maskVal_idem ty v
  | p :: ps, v :: vs, idx + 1, ty, w, hAll, hpt, hw => by
      simp only [blockParamTys, List.map_cons, List.getElem?_cons_succ] at hpt
      simp only [maskParamList, List.getElem?_cons_succ] at hw
      exact maskParamList_masked f ps vs idx ty w (fun k q hq => hAll (k + 1) q hq) hpt hw

private theorem blockParamTys_eq_of_paramTypesMatch (f1 f2 : FunctionV2) :
    ∀ p1 p2, paramTypesMatch f1 p1 f2 p2 = true → blockParamTys f1 p1 = blockParamTys f2 p2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [paramTypesMatch] at h
  | _ :: _, [], h => by simp [paramTypesMatch] at h
  | a :: as, b :: bs, h => by
      unfold paramTypesMatch at h
      simp only [List.length_cons, beq_iff_eq, Nat.succ.injEq, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true] at h
      rcases h with ⟨hLen, hHead, hTail⟩
      cases ha : f1.valueTypes[a]? with
      | none => rw [ha] at hHead; cases hHead
      | some t1 =>
          cases hb : f2.valueTypes[b]? with
          | none => rw [ha, hb] at hHead; cases hHead
          | some t2 =>
              rw [ha, hb] at hHead
              have ht : t1 = t2 := beq_iff_eq.mp hHead
              subst ht
              simp only [blockParamTys, List.map_cons]
              congr 1
              · simp [List.getD, ha, hb]
              · apply blockParamTys_eq_of_paramTypesMatch f1 f2 as bs
                unfold paramTypesMatch
                simp [hLen, hTail]

private def SymBinPlanWF (nds : List SymNode) (op : BinOpV2) (lt : IntTy) : SymBinPlan → Prop
  | .existing id => id < nds.length ∧ ∃ nd, nds[id]? = some nd ∧ symNodeTy nd = op.resultTy lt
  | .const t c => maskVal t c = c ∧ t = op.resultTy lt
  | .node op' ty' a b =>
      op' = op ∧ ty' = lt ∧ a < nds.length ∧ b < nds.length ∧
      (∃ n, nds[a]? = some n ∧ symNodeTy n = lt) ∧ (∃ n, nds[b]? = some n ∧ symNodeTy n = lt)

private theorem planSymBinary_wf {nds : List SymNode} {op : BinOpV2} {lt : IntTy} {lsid rsid : Nat}
    (hLLt : lsid < nds.length) (hRLt : rsid < nds.length)
    (hLT : ∃ n, nds[lsid]? = some n ∧ symNodeTy n = lt)
    (hRT : ∃ n, nds[rsid]? = some n ∧ symNodeTy n = lt) :
    SymBinPlanWF nds op lt (planSymBinary nds op lt lsid rsid) := by
  have hNLR : SymBinPlanWF nds op lt (.node op lt lsid rsid) := ⟨rfl, rfl, hLLt, hRLt, hLT, hRT⟩
  have hNRL : SymBinPlanWF nds op lt (.node op lt rsid lsid) := ⟨rfl, rfl, hRLt, hLLt, hRT, hLT⟩
  have hEL : op.resultTy lt = lt → SymBinPlanWF nds op lt (.existing lsid) := fun h => by
    rcases hLT with ⟨n, hn, ht⟩; exact ⟨hLLt, n, hn, by rw [ht, h]⟩
  have hER : op.resultTy lt = lt → SymBinPlanWF nds op lt (.existing rsid) := fun h => by
    rcases hRT with ⟨n, hn, ht⟩; exact ⟨hRLt, n, hn, by rw [ht, h]⟩
  unfold planSymBinary; dsimp only
  cases arenaGetConst nds lsid <;> cases arenaGetConst nds rsid <;> dsimp only
  · by_cases hlr : (lsid == rsid) = true
    · simp only [hlr, ↓reduceIte]
      cases op <;> dsimp only [Option.isSome, Bool.and_false, Bool.false_and, ↓reduceIte]
      all_goals first | exact ⟨maskVal_zero lt, rfl⟩ | exact ⟨maskVal_one_u32, rfl⟩ | exact ⟨maskVal_zero .u32, rfl⟩ | exact hEL rfl | exact hNLR
    · simp only [Bool.eq_false_iff.mpr hlr, Bool.false_eq_true, ↓reduceIte, Option.isSome, Bool.and_false, Bool.false_and]
      exact hNLR
  · by_cases hlr : (lsid == rsid) = true
    · simp only [hlr, ↓reduceIte]
      cases op <;> dsimp only [Option.isSome, Bool.and_false, Bool.false_and, ↓reduceIte]
      all_goals first | exact ⟨maskVal_zero lt, rfl⟩ | exact ⟨maskVal_one_u32, rfl⟩ | exact ⟨maskVal_zero .u32, rfl⟩ | exact hEL rfl | exact hNLR
    · simp only [Bool.eq_false_iff.mpr hlr, Bool.false_eq_true, ↓reduceIte, Option.isSome, Bool.and_false, Bool.false_and]
      cases op <;> dsimp only
      all_goals try split
      all_goals try split
      all_goals first
        | exact hNLR | exact hNRL
        | exact hEL rfl | exact hER rfl
        | exact ⟨maskVal_zero lt, rfl⟩ | exact ⟨maskVal_mask lt, rfl⟩
  · by_cases hlr : (lsid == rsid) = true
    · simp only [hlr, ↓reduceIte]
      cases op <;> dsimp only [isCommBinOp, Option.isSome, Option.isNone, Bool.and_true, Bool.false_and, ↓reduceIte]
      all_goals first | exact ⟨maskVal_zero lt, rfl⟩ | exact ⟨maskVal_one_u32, rfl⟩ | exact ⟨maskVal_zero .u32, rfl⟩ | exact hEL rfl | exact hNLR | exact hNRL
    · simp only [Bool.eq_false_iff.mpr hlr, Bool.false_eq_true, ↓reduceIte, Option.isSome, Option.isNone, Bool.and_true]
      cases op <;> simp only [isCommBinOp, ↓reduceIte, Bool.false_eq_true]
      all_goals try split
      all_goals try split
      all_goals first
        | exact hNLR | exact hNRL
        | exact hEL rfl | exact hER rfl
        | exact ⟨maskVal_zero lt, rfl⟩ | exact ⟨maskVal_mask lt, rfl⟩
  · exact ⟨maskVal_idem _ _, rfl⟩

private theorem symExecBlock_wf_ext {m : ModuleV2} {f : FunctionV2} {b : BlockV2}
    {nodes0 nodes2 : List SymNode} {effs : List SymEffect} {term : CanonTerm}
    {defG defG' : List Bool} {effTys : List (Option IntTy)}
    (hWF0 : ArenaWF nodes0)
    (hTyped0 : ArenaTyped (blockParamTys f b.params) effTys nodes0)
    (hEffTys : ∀ (k : Nat) (e : SymEffect), effs[k]? = some e → effTys[k]? = some (symEffectResultTy m e))
    (hDgLen : defG.length = f.valueTypes.length)
    (hValB : validateSingleBlockV2 m f b defG = some defG')
    (hSymB : symExecBlock m f b nodes0 = some (nodes2, effs, term)) :
    ArenaExt nodes0 nodes2 ∧ ArenaWF nodes2 ∧ ArenaTyped (blockParamTys f b.params) effTys nodes2 := by
  unfold validateSingleBlockV2 at hValB
  unfold symExecBlock at hSymB
  cases hvp : validateBlockParams f.valueTypes.length b.params defG (List.replicate f.valueTypes.length false) with
  | none => simp only [hvp] at hValB; cases hValB
  | some p1 =>
      rcases p1 with ⟨dg1, db1⟩; simp only [hvp] at hValB
      cases hvi : validateBlockInstrs m f b.instrs dg1 db1 with
      | none => simp only [hvi] at hValB; cases hValB
      | some p2 =>
          rcases p2 with ⟨dg2, db2⟩; simp only [hvi] at hValB
          cases hsp : bindBlockSymParams f nodes0 b.params 0 (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length false) with
          | none => simp only [hsp] at hSymB; cases hSymB
          | some s1 =>
              rcases s1 with ⟨nodes1, vm1, vd1⟩; simp only [hsp] at hSymB
              cases hsi : symExecInstrs m nodes1 b.instrs vm1 vd1 [] with
              | none => simp only [hsi] at hSymB; cases hSymB
              | some s2 =>
                  rcases s2 with ⟨nodes2', vm2, vd2, effs'⟩; simp only [hsi] at hSymB
                  have hNodesEffEq : nodes2' = nodes2 ∧ effs' = effs := by
                    cases hbt : b.term with
                    | jump target args =>
                        simp only [hbt] at hSymB
                        cases hma : mapSymIds vm2 vd2 args with
                        | none => simp only [hma] at hSymB; cases hSymB
                        | some _ => simp only [hma] at hSymB; cases hSymB; exact ⟨rfl, rfl⟩
                    | brIf cond tt ta et ea =>
                        simp only [hbt] at hSymB
                        cases hvc : vm2[cond]? with
                        | none => simp only [hvc] at hSymB; cases hSymB
                        | some sc =>
                            cases hvdc : vd2[cond]? with
                            | none => simp only [hvc, hvdc] at hSymB; cases hSymB
                            | some bc =>
                                cases bc with
                                | false => simp only [hvc, hvdc] at hSymB; cases hSymB
                                | true =>
                                    cases hmta : mapSymIds vm2 vd2 ta with
                                    | none => simp only [hvc, hvdc, hmta] at hSymB; cases hSymB
                                    | some _ =>
                                        cases hmea : mapSymIds vm2 vd2 ea with
                                        | none => simp only [hvc, hvdc, hmta, hmea] at hSymB; cases hSymB
                                        | some _ =>
                                            simp only [hvc, hvdc, hmta, hmea] at hSymB
                                            cases hgc : arenaGetConst nodes2' sc with
                                            | some p => rcases p with ⟨_, cv⟩; simp only [hgc] at hSymB; split at hSymB <;> cases hSymB <;> exact ⟨rfl, rfl⟩
                                            | none => simp only [hgc] at hSymB; split at hSymB <;> cases hSymB <;> exact ⟨rfl, rfl⟩
                    | ret val =>
                        simp only [hbt] at hSymB
                        cases hvv : vm2[val]? with
                        | none => simp only [hvv] at hSymB; cases hSymB
                        | some _ =>
                            cases hvdv : vd2[val]? with
                            | none => simp only [hvv, hvdv] at hSymB; cases hSymB
                            | some bv =>
                                cases bv with
                                | false => simp only [hvv, hvdv] at hSymB; cases hSymB
                                | true => simp only [hvv, hvdv] at hSymB; cases hSymB; exact ⟨rfl, rfl⟩
                  rcases hNodesEffEq with ⟨rfl, rfl⟩
                  rcases bindParams_ok_of_valid f b.params (List.replicate b.params.length 0) defG _ dg1 db1
                    (List.replicate f.valueTypes.length 0) (by simp) (by simp) hDgLen (by simp) hvp with ⟨env0, hbp0⟩
                  have hPTys0 : ∀ (k p : Nat), b.params[k]? = some p → ∃ ty, f.valueTypes[p]? = some ty := by
                    have hGo : ∀ ps dg db dg' db', dg.length = f.valueTypes.length →
                        validateBlockParams f.valueTypes.length ps dg db = some (dg', db') →
                        ∀ (k p : Nat), ps[k]? = some p → ∃ ty, f.valueTypes[p]? = some ty := by
                      intro ps; induction ps with
                      | nil => intro _ _ _ _ _ _ k p h; cases h
                      | cons q qs ihq =>
                          intro dg db dg' db' hdl hv k p hk
                          simp only [validateBlockParams] at hv
                          split at hv
                          · cases hv
                          · cases hgq : dg[q]? with
                            | none => rw [hgq] at hv; cases hv
                            | some bb =>
                                cases bb with
                                | true => rw [hgq] at hv; cases hv
                                | false =>
                                    rw [hgq] at hv
                                    cases k with
                                    | zero =>
                                        simp at hk; subst hk
                                        have hqLt : q < f.valueTypes.length := by
                                          rw [← hdl]; exact lt_of_getElem?_some hgq
                                        exact ⟨f.valueTypes[q], by simp [hqLt]⟩
                                    | succ k' => exact ihq _ _ _ _ (by simp [hdl]) hv k' p hk
                    exact hGo b.params defG _ dg1 db1 hDgLen hvp
                  have hPTys : ∀ k p, b.params[k]? = some p →
                      ∃ ty, f.valueTypes[p]? = some ty ∧ (blockParamTys f b.params)[0 + k]? = some ty := by
                    intro k p hp
                    rcases hPTys0 k p hp with ⟨ty, hty⟩
                    exact ⟨ty, hty, by simpa using blockParamTys_getElem hp hty⟩
                  have hB1 := bindBlockSymParams_spec f (blockParamTys f b.params) effTys
                    b.params (List.replicate b.params.length 0) 0 nodes0
                    (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length false)
                    (List.replicate f.valueTypes.length 0) defG (List.replicate f.valueTypes.length false)
                    (by simp) (by simp) (by simp) (by simp) hDgLen (by simp) hWF0 hTyped0 hPTys
                    nodes1 vm1 vd1 env0 dg1 db1 hvp hsp hbp0
                    (maskParamList f b.params (List.replicate b.params.length 0))
                    (fun k p v ty hk hp hv ht => by simpa using maskParamList_getElem f b.params _ k p v ty hk hp hv ht)
                    (fun i ty w hpt hw => maskParamList_masked f b.params _ i ty w hPTys0 hpt hw)
                    (fun v hv => by simp [List.getElem?_replicate] at hv)
                  have hExt12 := symExecInstrs_ext m b.instrs nodes1 vm1 vd1 [] nodes2' vm2 vd2 effs' hsi
                  have hWFInstrs : ∀ is nds vm vd ef nds' vm' vd' ef' dg db dg' db',
                      ArenaWF nds →
                      ArenaTyped (blockParamTys f b.params) effTys nds →
                      (∀ (k : Nat) (e : SymEffect), ef'[k]? = some e → effTys[k]? = some (symEffectResultTy m e)) →
                      (∀ (v : Nat), db[v]? = some true → vd[v]? = some true ∧ ∃ (sid : Nat) (ty : IntTy) (nd : SymNode), vm[v]? = some sid ∧ sid < nds.length ∧ f.valueTypes[v]? = some ty ∧ nds[sid]? = some nd ∧ symNodeTy nd = ty) →
                      validateBlockInstrs m f is dg db = some (dg', db') →
                      symExecInstrs m nds is vm vd ef = some (nds', vm', vd', ef') →
                      ArenaWF nds' ∧ ArenaTyped (blockParamTys f b.params) effTys nds' := by
                    intro is
                    induction is with
                    | nil => intro nds _ _ _ nds' _ _ _ _ _ _ _ hwf htyp _ _ _ hs; simp [symExecInstrs] at hs; rcases hs with ⟨rfl, _⟩; exact ⟨hwf, htyp⟩
                    | cons ins rest ihi =>
                        intro nds vm vd ef nds' vm' vd' ef' dg db dg' db' hwf htyp het htymap hv hs
                        simp only [symExecInstrs] at hs
                        cases h1 : symExecOneInstr m nds ins vm vd ef with
                        | none => rw [h1] at hs; cases hs
                        | some st1 =>
                            rcases st1 with ⟨n1, vm1', vd1', e1⟩; rw [h1] at hs
                            have hLenC : (dg.length != f.valueTypes.length || db.length != f.valueTypes.length) = false := by
                              simp only [validateBlockInstrs] at hv
                              cases hc : (dg.length != f.valueTypes.length || db.length != f.valueTypes.length)
                              · rfl
                              · rw [hc] at hv; simp at hv
                            simp only [validateBlockInstrs, hLenC, Bool.false_eq_true, ↓reduceIte] at hv
                            have hStepPure : ∀ dst ty sid nd,
                                vm1' = vm.set dst sid → vd1' = vd.set dst true →
                                dst < vm.length → dst < vd.length → f.valueTypes[dst]? = some ty →
                                ArenaExt nds n1 → ArenaWF n1 → ArenaTyped (blockParamTys f b.params) effTys n1 → sid < n1.length →
                                n1[sid]? = some nd → symNodeTy nd = ty →
                                validateBlockInstrs m f rest (dg.set dst true) (db.set dst true) = some (dg', db') →
                                ArenaWF nds' ∧ ArenaTyped (blockParamTys f b.params) effTys nds' := by
                              intro dst ty sid nd hvm1 hvd1 hltvm hltvd hdt hEx hwf1 htyp1 hslt hsget hndty hvrest
                              subst hvm1 hvd1
                              apply ihi n1 _ _ e1 nds' vm' vd' ef' (dg.set dst true) (db.set dst true) dg' db' hwf1 htyp1 het _ hvrest hs
                              intro v hv'
                              by_cases hveq : v = dst
                              · subst hveq
                                exact ⟨by rw [List.getElem?_set_self hltvd], sid, ty, nd,
                                  by rw [List.getElem?_set_self hltvm], hslt, hdt, hsget, hndty⟩
                              · rw [List.getElem?_set_ne (Ne.symm hveq)] at hv'
                                rcases htymap v hv' with ⟨hvd0, sid0, ty0, nd0, hvm0, hlt0, hty0, hnd0, htynd0⟩
                                exact ⟨by rw [List.getElem?_set_ne (Ne.symm hveq)]; exact hvd0,
                                  sid0, ty0, nd0,
                                  by rw [List.getElem?_set_ne (Ne.symm hveq)]; exact hvm0,
                                  Nat.lt_of_lt_of_le hlt0 hEx.1, hty0,
                                  by rw [hEx.2 sid0 hlt0]; exact hnd0, htynd0⟩
                            cases ins with
                            | const dst ty val =>
                                dsimp only at hv h1
                                cases hgd : dg[dst]? with
                                | none => simp only [hgd] at hv; cases hv
                                | some bb =>
                                    cases bb with
                                    | true => simp only [hgd] at hv; cases hv
                                    | false =>
                                        cases hdt : f.valueTypes[dst]? with
                                        | none => simp only [hgd, hdt] at hv; cases hv
                                        | some dt =>
                                            simp only [hgd, hdt] at hv; split at hv
                                            · rename_i heq; have := beq_iff_eq.mp heq; subst this
                                              simp only [symExecOneInstr] at h1; split at h1
                                              · rename_i hlt; simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
                                                cases h1
                                                rcases arenaIntern_spec hwf (node := .const dt (maskVal dt val)) (maskVal_idem dt val) with ⟨hEx, hwf1, hslt, hsget⟩
                                                have htyp1 := arenaIntern_typed htyp (node := .const dt (maskVal dt val)) ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
                                                exact hStepPure dst dt _ _ rfl rfl hlt.1 hlt.2 hdt hEx hwf1 htyp1 hslt hsget rfl hv
                                              · cases h1
                                            · cases hv
                            | copy dst src =>
                                dsimp only at hv h1
                                cases hgd : dg[dst]? with
                                | none => simp only [hgd] at hv; cases hv
                                | some bb =>
                                    cases bb with
                                    | true => simp only [hgd] at hv; cases hv
                                    | false =>
                                        cases hds : db[src]? with
                                        | none => simp only [hgd, hds] at hv; cases hv
                                        | some bs =>
                                            cases bs with
                                            | false => simp only [hgd, hds] at hv; cases hv
                                            | true =>
                                                cases hdt : f.valueTypes[dst]? with
                                                | none => simp only [hgd, hds, hdt] at hv; cases hv
                                                | some dt =>
                                                    cases hst : f.valueTypes[src]? with
                                                    | none => simp only [hgd, hds, hdt, hst] at hv; cases hv
                                                    | some st =>
                                                        simp only [hgd, hds, hdt, hst] at hv; split at hv
                                                        · rename_i heq; have := beq_iff_eq.mp heq; subst this
                                                          rcases htymap src hds with ⟨hvds, sid, ty0, nd, hvms, hlt0, hst0, hnd, htynd⟩
                                                          rw [hst] at hst0; cases hst0
                                                          simp only [symExecOneInstr] at h1; split at h1
                                                          · rename_i hlt; simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
                                                            simp only [hvms, hvds] at h1; cases h1
                                                            exact hStepPure dst dt sid nd rfl rfl hlt.1 hlt.2 hdt (ArenaExt.refl nds) hwf htyp hlt0 hnd htynd hv
                                                          · cases h1
                                                        · cases hv
                            | binary dst op opTy lhs rhs =>
                                dsimp only at hv h1
                                cases hgd : dg[dst]? with
                                | none => simp only [hgd] at hv; cases hv
                                | some bb =>
                                    cases bb with
                                    | true => simp only [hgd] at hv; cases hv
                                    | false =>
                                        cases hdl : db[lhs]? with
                                        | none => simp only [hgd, hdl] at hv; cases hv
                                        | some bl =>
                                            cases bl with
                                            | false => simp only [hgd, hdl] at hv; cases hv
                                            | true =>
                                                cases hdr : db[rhs]? with
                                                | none => simp only [hgd, hdl, hdr] at hv; cases hv
                                                | some br =>
                                                    cases br with
                                                    | false => simp only [hgd, hdl, hdr] at hv; cases hv
                                                    | true =>
                                                        cases hdt : f.valueTypes[dst]? with
                                                        | none => simp only [hgd, hdl, hdr, hdt] at hv; cases hv
                                                        | some dt =>
                                                            cases hlt : f.valueTypes[lhs]? with
                                                            | none => simp only [hgd, hdl, hdr, hdt, hlt] at hv; cases hv
                                                            | some lt =>
                                                                cases hrt : f.valueTypes[rhs]? with
                                                                | none => simp only [hgd, hdl, hdr, hdt, hlt, hrt] at hv; cases hv
                                                                | some rt =>
                                                                    simp only [hgd, hdl, hdr, hdt, hlt, hrt] at hv; split at hv
                                                                    · rename_i htys; simp only [Bool.and_eq_true, beq_iff_eq] at htys
                                                                      rcases htys with ⟨⟨hLty, hRty⟩, hDty⟩
                                                                      subst opTy; subst rt; subst dt
                                                                      rcases htymap lhs hdl with ⟨hvdl, lsid, tyL, ndL, hvml, hLLt, hlt0, hndL, htyL⟩
                                                                      rcases htymap rhs hdr with ⟨hvdr, rsid, tyR, ndR, hvmr, hRLt, hrt0, hndR, htyR⟩
                                                                      rw [hlt] at hlt0; cases hlt0
                                                                      rw [hrt] at hrt0; cases hrt0
                                                                      simp only [symExecOneInstr] at h1; split at h1
                                                                      · rename_i hltv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hltv
                                                                        simp only [hvml, hvdl, hvmr, hvdr] at h1; cases h1
                                                                        have hPlanWF : let r := mkSymBinary nds op lt lsid rsid
                                                                            ArenaExt nds r.1 ∧ ArenaWF r.1 ∧ r.2 < r.1.length ∧
                                                                            ∃ nd, r.1[r.2]? = some nd ∧ symNodeTy nd = op.resultTy lt := by
                                                                          have hPWF := planSymBinary_wf (op := op) (lt := lt) hLLt hRLt ⟨ndL, hndL, htyL⟩ ⟨ndR, hndR, htyR⟩
                                                                          unfold mkSymBinary
                                                                          cases hpl : planSymBinary nds op lt lsid rsid with
                                                                          | existing id =>
                                                                              rw [hpl] at hPWF
                                                                              exact ⟨ArenaExt.refl nds, hwf, hPWF.1, hPWF.2⟩
                                                                          | const t c =>
                                                                              rw [hpl] at hPWF
                                                                              rcases arenaIntern_spec hwf (node := .const t c) hPWF.1 with ⟨hE, hW, hL, hG⟩
                                                                              exact ⟨hE, hW, hL, _, hG, hPWF.2⟩
                                                                          | node op' ty' a b =>
                                                                              rw [hpl] at hPWF
                                                                              rcases hPWF with ⟨ho, ht0, ha, hb, hta, htb⟩
                                                                              subst ho; subst ht0
                                                                              rcases arenaIntern_spec hwf (node := .binary op' ty' a b) ⟨ha, hb, hta, htb⟩ with ⟨hE, hW, hL, hG⟩
                                                                              exact ⟨hE, hW, hL, _, hG, rfl⟩
                                                                        rcases hPlanWF with ⟨hEx, hwf1, hslt, nd, hsget, hndty⟩
                                                                        have htyp1 := mkSymBinary_typed (op := op) (opTy := lt) (l := lsid) (r := rsid) htyp
                                                                        exact hStepPure dst (op.resultTy lt) _ nd rfl rfl hltv.1 hltv.2 hdt hEx hwf1 htyp1 hslt hsget hndty hv
                                                                      · cases h1
                                                                    · cases hv
                            | cast dst op srcTy dstTy src =>
                                dsimp only at hv h1
                                cases hgd : dg[dst]? with
                                | none => simp only [hgd] at hv; cases hv
                                | some bb =>
                                    cases bb with
                                    | true => simp only [hgd] at hv; cases hv
                                    | false =>
                                        cases hds : db[src]? with
                                        | none => simp only [hgd, hds] at hv; cases hv
                                        | some bs =>
                                            cases bs with
                                            | false => simp only [hgd, hds] at hv; cases hv
                                            | true =>
                                                cases hdt : f.valueTypes[dst]? with
                                                | none => simp only [hgd, hds, hdt] at hv; cases hv
                                                | some dt =>
                                                    cases hst : f.valueTypes[src]? with
                                                    | none => simp only [hgd, hds, hdt, hst] at hv; cases hv
                                                    | some st =>
                                                        simp only [hgd, hds, hdt, hst] at hv; split at hv
                                                        · rename_i htys; simp only [Bool.and_eq_true, beq_iff_eq] at htys
                                                          rcases htys with ⟨⟨hcv, rfl⟩, rfl⟩
                                                          rcases htymap src hds with ⟨hvds, ssid, tyS, ndS, hvms, hSLt, hst0, hndS, htyS⟩
                                                          rw [hst] at hst0; cases hst0
                                                          simp only [symExecOneInstr] at h1; split at h1
                                                          · rename_i hltv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hltv
                                                            simp only [hvms, hvds] at h1; cases h1
                                                            have hCastWF : let r := mkSymCast nds op st dt ssid
                                                                ArenaExt nds r.1 ∧ ArenaWF r.1 ∧ r.2 < r.1.length ∧
                                                                ∃ nd, r.1[r.2]? = some nd ∧ symNodeTy nd = dt := by
                                                              have hCI : let r := arenaIntern nds (.cast op st dt ssid)
                                                                  ArenaExt nds r.1 ∧ ArenaWF r.1 ∧ r.2 < r.1.length ∧
                                                                  ∃ nd, r.1[r.2]? = some nd ∧ symNodeTy nd = dt := by
                                                                rcases arenaIntern_spec hwf (node := .cast op st dt ssid) ⟨hSLt, hcv, ⟨ndS, hndS, htyS⟩⟩ with ⟨hE, hW, hL, hG⟩
                                                                exact ⟨hE, hW, hL, _, hG, rfl⟩
                                                              unfold mkSymCast
                                                              cases hgc : arenaGetConst nds ssid with
                                                              | some p =>
                                                                  rcases p with ⟨_, _⟩
                                                                  rcases arenaIntern_spec hwf (node := .const dt (maskVal dt _)) (maskVal_idem dt _) with ⟨hE, hW, hL, hG⟩
                                                                  exact ⟨hE, hW, hL, _, hG, rfl⟩
                                                              | none =>
                                                                  dsimp only
                                                                  split
                                                                  · rename_i hbc; simp only [Bool.and_eq_true, beq_iff_eq] at hbc
                                                                    rcases hbc with ⟨_, rfl⟩
                                                                    exact ⟨ArenaExt.refl nds, hwf, hSLt, ndS, hndS, htyS⟩
                                                                  · split
                                                                    · cases hns : nds[ssid]? with
                                                                      | none => exact hCI
                                                                      | some nd0 =>
                                                                          cases nd0 with
                                                                          | cast innerOp innerSrcTy midTy innerSrc =>
                                                                              dsimp only; split
                                                                              · rename_i hcnd
                                                                                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcnd
                                                                                rcases hcnd with ⟨_, rfl⟩
                                                                                rcases hwf ssid _ hns with ⟨hil, _, ⟨nin, hnin, htin⟩⟩
                                                                                exact ⟨ArenaExt.refl nds, hwf, Nat.lt_trans hil hSLt, nin, hnin, htin⟩
                                                                              · exact hCI
                                                                          | _ => exact hCI
                                                                    · exact hCI
                                                            rcases hCastWF with ⟨hEx, hwf1, hslt, nd, hsget, hndty⟩
                                                            have htyp1 := mkSymCast_typed (op := op) (sTy := st) (dTy := dt) (s := ssid) htyp
                                                            exact hStepPure dst dt _ nd rfl rfl hltv.1 hltv.2 hdt hEx hwf1 htyp1 hslt hsget hndty hv
                                                          · cases h1
                                                        · cases hv
                            | load dst width signed dstTy addr =>
                                dsimp only at hv h1
                                split at hv
                                · cases hv
                                · cases hgd : dg[dst]? with
                                  | none => simp only [hgd] at hv; cases hv
                                  | some bb =>
                                      cases bb with
                                      | true => simp only [hgd] at hv; cases hv
                                      | false =>
                                          cases hda : db[addr]? with
                                          | none => simp only [hgd, hda] at hv; cases hv
                                          | some ba =>
                                              cases ba with
                                              | false => simp only [hgd, hda] at hv; cases hv
                                              | true =>
                                                  cases hdt : f.valueTypes[dst]? with
                                                  | none => simp only [hgd, hda, hdt] at hv; cases hv
                                                  | some dt =>
                                                      cases hat : f.valueTypes[addr]? with
                                                      | none => simp only [hgd, hda, hdt, hat] at hv; cases hv
                                                      | some aty =>
                                                          simp only [hgd, hda, hdt, hat] at hv; split at hv
                                                          · rename_i htys; simp only [Bool.and_eq_true, beq_iff_eq] at htys
                                                            rcases htys with ⟨_, rfl⟩
                                                            simp only [symExecOneInstr] at h1; split at h1
                                                            · rename_i hltv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hltv
                                                              split at h1
                                                              · rename_i asid _ _
                                                                cases h1
                                                                rcases symExecInstrs_append_effs m rest _ _ _ _ _ _ _ _ hs with ⟨tail, hTail⟩
                                                                have hCurET : effTys[ef.length]? = some (some dt) := by
                                                                  have := het ef.length (.load width signed dt asid) (by rw [hTail]; simp)
                                                                  simpa [symEffectResultTy] using this
                                                                rcases arenaIntern_spec hwf (node := .effectVal ef.length dt) trivial with ⟨hEx, hwf1, hslt, hsget⟩
                                                                have htyp1 := arenaIntern_typed htyp (node := .effectVal ef.length dt)
                                                                  ⟨fun _ _ h => (by cases h), fun i t h => (by cases h; exact hCurET)⟩
                                                                exact hStepPure dst dt _ _ rfl rfl hltv.1 hltv.2 hdt hEx hwf1 htyp1 hslt hsget rfl hv
                                                              · cases h1
                                                            · cases h1
                                                          · cases hv
                            | store width addr val =>
                                dsimp only at hv h1
                                split at hv
                                · cases hv
                                · cases hda : db[addr]? with
                                  | none => simp only [hda] at hv; cases hv
                                  | some ba =>
                                      cases ba with
                                      | false => simp only [hda] at hv; cases hv
                                      | true =>
                                          cases hdv : db[val]? with
                                          | none => simp only [hda, hdv] at hv; cases hv
                                          | some bv =>
                                              cases bv with
                                              | false => simp only [hda, hdv] at hv; cases hv
                                              | true =>
                                                  cases hat : f.valueTypes[addr]? with
                                                  | none => simp only [hda, hdv, hat] at hv; cases hv
                                                  | some _ =>
                                                      cases hvt : f.valueTypes[val]? with
                                                      | none => simp only [hda, hdv, hat, hvt] at hv; cases hv
                                                      | some _ =>
                                                          simp only [hda, hdv, hat, hvt] at hv; split at hv
                                                          · simp only [symExecOneInstr] at h1
                                                            split at h1
                                                            · cases h1
                                                              exact ihi nds vm vd _ nds' vm' vd' ef' dg db dg' db' hwf htyp het htymap hv hs
                                                            · cases h1
                                                          · cases hv
                            | call dst callee args =>
                                dsimp only at hv h1
                                cases hgd : dg[dst]? with
                                | none => simp only [hgd] at hv; cases hv
                                | some bb =>
                                    cases bb with
                                    | true => simp only [hgd] at hv; cases hv
                                    | false =>
                                        simp only [hgd] at hv; split at hv
                                        · rename_i hcok; unfold checkCallArgs at hcok
                                          cases hcf : m.functions[callee]? with
                                          | none => simp only [hcf] at hcok; cases hcok
                                          | some cf =>
                                              cases hdt : f.valueTypes[dst]? with
                                              | none => simp only [hcf, hdt] at hcok; cases hcok
                                              | some dt =>
                                                  simp only [hcf, hdt] at hcok
                                                  cases hcb0 : cf.blocks[0]? with
                                                  | none => simp only [hcb0] at hcok; cases hcok
                                                  | some cb0 =>
                                                      simp only [hcb0] at hcok
                                                      simp only [Bool.and_eq_true, beq_iff_eq] at hcok
                                                      rcases hcok with ⟨⟨⟨_, _⟩, hdtEq⟩, _⟩; subst hdtEq
                                                      simp only [symExecOneInstr] at h1; split at h1
                                                      · rename_i hltv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hltv
                                                        rw [hcf] at h1
                                                        cases hma : mapSymIds vm vd args with
                                                        | none => simp only [hma] at h1; cases h1
                                                        | some sargs =>
                                                            simp only [hma] at h1; cases h1
                                                            rcases symExecInstrs_append_effs m rest _ _ _ _ _ _ _ _ hs with ⟨tail, hTail⟩
                                                            have hCurET : effTys[ef.length]? = some (some cf.retTy) := by
                                                              have := het ef.length (.call callee sargs) (by rw [hTail]; simp)
                                                              simpa [symEffectResultTy, hcf] using this
                                                            rcases arenaIntern_spec hwf (node := .effectVal ef.length cf.retTy) trivial with ⟨hEx, hwf1, hslt, hsget⟩
                                                            have htyp1 := arenaIntern_typed htyp (node := .effectVal ef.length cf.retTy)
                                                              ⟨fun _ _ h => (by cases h), fun i t h => (by cases h; exact hCurET)⟩
                                                            exact hStepPure dst cf.retTy _ _ rfl rfl hltv.1 hltv.2 hdt hEx hwf1 htyp1 hslt hsget rfl hv
                                                      · cases h1
                                        · cases hv
                  have hWF2 := hWFInstrs b.instrs nodes1 vm1 vd1 [] nodes2' vm2 vd2 effs' dg1 db1 dg2 db2
                    hB1.2.wf hB1.2.typed hEffTys
                    (fun v hv => by
                      rcases hB1.2.agree v hv with ⟨hvd, sid, ty, _, nd, hvm, hlt, hty, hnd, htynd, _⟩
                      exact ⟨hvd, sid, ty, nd, hvm, hlt, hty, hnd, htynd⟩)
                    hvi hsi
                  exact ⟨ArenaExt.trans hB1.1 hExt12, hWF2.1, hWF2.2⟩

private theorem evalBlock_eq_runSymBlock (w : Nat → Nat) {m : ModuleV2} {f : FunctionV2} {b : BlockV2}
    {fi bi : Nat} {nodes0 nodes2 nodesFinal : List SymNode}
    {effs : List SymEffect} {term : CanonTerm} {effTys : List (Option IntTy)}
    {vals : List UInt64} {env0 : List UInt64} {fuel : Nat} {mem : List UInt8}
    (hModVal : validateModuleV2 m = true)
    (hf : m.functions[fi]? = some f)
    (hb : f.blocks[bi]? = some b)
    (hWF0 : ArenaWF nodes0)
    (hTyped0 : ArenaTyped (blockParamTys f b.params) effTys nodes0)
    (hEffTys : ∀ (k : Nat) (e : SymEffect), effs[k]? = some e → effTys[k]? = some (symEffectResultTy m e))
    (hSymB : symExecBlock m f b nodes0 = some (nodes2, effs, term))
    (hExtF : ArenaExt nodes2 nodesFinal)
    (hWFF : ArenaWF nodesFinal)
    (hBind : bindParams f.valueTypes.length f.valueTypes b.params vals = .ok env0) :
    evalV2Core m fuel mem (.block fi bi env0) =
      runSymBlock m f fi nodesFinal (maskParamList f b.params vals) term fuel mem [] effs ∧
    evalV2CorePeak w m fuel mem (.block fi bi env0) =
      runSymBlockPeak w m f fi nodesFinal (maskParamList f b.params vals) term fuel mem [] effs := by
  have hFuncVal : validateFunctionV2 m f = true := by
    unfold validateModuleV2 at hModVal
    simp only [Bool.and_eq_true, List.all_eq_true] at hModVal
    exact hModVal.2 f (List.mem_of_getElem? hf)
  rcases validateFunctionV2_blocks hFuncVal bi b hb with ⟨defG, defG', hDgLen, hValB⟩
  unfold validateSingleBlockV2 at hValB
  unfold symExecBlock at hSymB
  cases hvp : validateBlockParams f.valueTypes.length b.params defG (List.replicate f.valueTypes.length false) with
  | none => simp only [hvp] at hValB; cases hValB
  | some p1 =>
      rcases p1 with ⟨dg1, db1⟩; simp only [hvp] at hValB
      cases hvi : validateBlockInstrs m f b.instrs dg1 db1 with
      | none => simp only [hvi] at hValB; cases hValB
      | some p2 =>
          rcases p2 with ⟨dg2, db2⟩; simp only [hvi] at hValB
          have hTermOk : checkBlockTerm f db2 b.term = true := (ite_some_eq_some hValB).1
          cases hsp : bindBlockSymParams f nodes0 b.params 0 (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length false) with
          | none => simp only [hsp] at hSymB; cases hSymB
          | some s1 =>
              rcases s1 with ⟨nodes1, vm1, vd1⟩; simp only [hsp] at hSymB
              cases hsi : symExecInstrs m nodes1 b.instrs vm1 vd1 [] with
              | none => simp only [hsi] at hSymB; cases hSymB
              | some s2 =>
                  rcases s2 with ⟨nodes2', vm2, vd2, effs'⟩; simp only [hsi] at hSymB
                  have hTermSym :
                      symExecTerm nodes2' vm2 vd2 b.term = some term ∧
                      nodes2' = nodes2 ∧ effs' = effs := by
                    cases hbt : b.term with
                    | jump target args =>
                        simp only [symExecTerm, hbt] at hSymB ⊢
                        cases hma : mapSymIds vm2 vd2 args with
                        | none => simp only [hma] at hSymB; cases hSymB
                        | some sargs => simp only [hma] at hSymB; cases hSymB; exact ⟨rfl, rfl, rfl⟩
                    | brIf cond tt ta et ea =>
                        simp only [symExecTerm, hbt] at hSymB ⊢
                        cases hvc : vm2[cond]? with
                        | none => simp only [hvc] at hSymB; cases hSymB
                        | some sc =>
                            cases hvdc : vd2[cond]? with
                            | none => simp only [hvc, hvdc] at hSymB; cases hSymB
                            | some bc =>
                                cases bc with
                                | false => simp only [hvc, hvdc] at hSymB; cases hSymB
                                | true =>
                                    cases hmta : mapSymIds vm2 vd2 ta with
                                    | none => simp only [hvc, hvdc, hmta] at hSymB; cases hSymB
                                    | some sta =>
                                        cases hmea : mapSymIds vm2 vd2 ea with
                                        | none => simp only [hvc, hvdc, hmta, hmea] at hSymB; cases hSymB
                                        | some sea =>
                                            simp only [hvc, hvdc, hmta, hmea] at hSymB ⊢
                                            cases hgc : arenaGetConst nodes2' sc with
                                            | some p =>
                                                rcases p with ⟨_, cv⟩
                                                simp only [hgc] at hSymB ⊢
                                                by_cases hcv : (cv != 0) = true
                                                · simp only [hcv, ↓reduceIte] at hSymB ⊢; cases hSymB; exact ⟨rfl, rfl, rfl⟩
                                                · have hcvF : (cv != 0) = false := Bool.eq_false_iff.mpr hcv
                                                  simp only [hcvF, Bool.false_eq_true, ↓reduceIte] at hSymB ⊢; cases hSymB; exact ⟨rfl, rfl, rfl⟩
                                            | none =>
                                                simp only [hgc] at hSymB ⊢
                                                by_cases hsm : (tt == et && sta == sea) = true
                                                · simp only [hsm, ↓reduceIte] at hSymB ⊢; cases hSymB; exact ⟨rfl, rfl, rfl⟩
                                                · have hsmF : (tt == et && sta == sea) = false := Bool.eq_false_iff.mpr hsm
                                                  simp only [hsmF, Bool.false_eq_true, ↓reduceIte] at hSymB ⊢; cases hSymB; exact ⟨rfl, rfl, rfl⟩
                    | ret val =>
                        simp only [symExecTerm, hbt] at hSymB ⊢
                        cases hvv : vm2[val]? with
                        | none => simp only [hvv] at hSymB; cases hSymB
                        | some sv =>
                            cases hvdv : vd2[val]? with
                            | none => simp only [hvv, hvdv] at hSymB; cases hSymB
                            | some bv =>
                                cases bv with
                                | false => simp only [hvv, hvdv] at hSymB; cases hSymB
                                | true => simp only [hvv, hvdv] at hSymB ⊢; cases hSymB; exact ⟨rfl, rfl, rfl⟩
                  rcases hTermSym with ⟨hTS, rfl, rfl⟩
                  unfold bindParams at hBind
                  split at hBind
                  · cases hBind
                  · rename_i hLenNotNe
                    have hLenEq : b.params.length = vals.length := by
                      simp at hLenNotNe; exact hLenNotNe
                    have hPTys0 : ∀ (k p : Nat), b.params[k]? = some p → ∃ ty, f.valueTypes[p]? = some ty := by
                      have hGo : ∀ ps dg db dg' db', dg.length = f.valueTypes.length →
                          validateBlockParams f.valueTypes.length ps dg db = some (dg', db') →
                          ∀ (k p : Nat), ps[k]? = some p → ∃ ty, f.valueTypes[p]? = some ty := by
                        intro ps; induction ps with
                        | nil => intro _ _ _ _ _ _ k p h; cases h
                        | cons q qs ihq =>
                            intro dg db dg' db' hdl hv k p hk
                            simp only [validateBlockParams] at hv
                            split at hv
                            · cases hv
                            · cases hgq : dg[q]? with
                              | none => rw [hgq] at hv; cases hv
                              | some bb =>
                                  cases bb with
                                  | true => rw [hgq] at hv; cases hv
                                  | false =>
                                      rw [hgq] at hv
                                      cases k with
                                      | zero =>
                                          simp at hk; subst hk
                                          have hqLt : q < f.valueTypes.length := by
                                            rw [← hdl]; exact lt_of_getElem?_some hgq
                                          exact ⟨f.valueTypes[q], by simp [hqLt]⟩
                                      | succ k' => exact ihq _ _ _ _ (by simp [hdl]) hv k' p hk
                      exact hGo b.params defG _ dg1 db1 hDgLen hvp
                    have hPTys : ∀ k p, b.params[k]? = some p →
                        ∃ ty, f.valueTypes[p]? = some ty ∧ (blockParamTys f b.params)[0 + k]? = some ty := by
                      intro k p hp
                      rcases hPTys0 k p hp with ⟨ty, hty⟩
                      exact ⟨ty, hty, by simpa using blockParamTys_getElem hp hty⟩
                    have hB1 := bindBlockSymParams_spec f (blockParamTys f b.params) effTys
                      b.params vals 0 nodes0
                      (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length false)
                      (List.replicate f.valueTypes.length 0) defG (List.replicate f.valueTypes.length false)
                      hLenEq (by simp) (by simp) (by simp) hDgLen (by simp) hWF0 hTyped0 hPTys
                      nodes1 vm1 vd1 env0 dg1 db1 hvp hsp hBind
                      (maskParamList f b.params vals)
                      (fun k p v ty hk hp hv ht => by simpa using maskParamList_getElem f b.params vals k p v ty hk hp hv ht)
                      (fun i ty w hpt hw => maskParamList_masked f b.params vals i ty w hPTys0 hpt hw)
                      (fun v hv => by simp [List.getElem?_replicate] at hv)
                    unfold evalV2Core evalV2CorePeak
                    simp only [hf, hb]
                    exact evalInstrs_eq_runSymBlock w m f b fi bi (blockParamTys f b.params) effTys hf hb hModVal
                      b.instrs nodes1 nodes2' vm1 vd1 vm2 vd2 env0 dg1 db1 dg2 db2 [] effs'
                      (maskParamList f b.params vals) [] fuel mem term nodesFinal
                      rfl (by simpa using hEffTys) hvi hTermOk (by simpa using hsi) hTS hB1.2 hExtF hWFF

/-- Helper extracting pairwise structural alignment from `validateIrOpt`. -/
private structure ValidOptRel (orig opt : ModuleV2) : Prop where
  valOrig  : validateModuleV2 orig = true
  valOpt   : validateModuleV2 opt = true
  memSize  : orig.memSize = opt.memSize
  entry    : orig.entryFunc = opt.entryFunc
  funcsLen : orig.functions.length = opt.functions.length
  funcRel  : ∀ (fi : Nat) (origF optF : FunctionV2),
      orig.functions[fi]? = some origF → opt.functions[fi]? = some optF →
      origF.paramCount = optF.paramCount ∧
      origF.retTy = optF.retTy ∧
      origF.blocks.length = optF.blocks.length ∧
      ∀ (bi : Nat) (origB optB : BlockV2),
        origF.blocks[bi]? = some origB → optF.blocks[bi]? = some optB →
        validateOptBlockPair orig origF origB opt optF optB = true

private theorem validOptRel_of_validateIrOpt {orig opt : ModuleV2}
    (h : validateIrOpt orig opt = true) : ValidOptRel orig opt := by
  unfold validateIrOpt at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hvo, hvopt⟩, hmem⟩, hent⟩, hflen⟩, hfall⟩
  refine ⟨hvo, hvopt, hmem, hent, hflen, ?_⟩
  intro fi origF optF hof hopf
  have hfiLt : fi < orig.functions.length := lt_of_getElem?_some hof
  have hfiLt2 : fi < opt.functions.length := by omega
  have hmemF : (origF, optF) ∈ orig.functions.zip opt.functions := by
    rw [List.mem_iff_getElem]
    refine ⟨fi, by simp; omega, ?_⟩
    have h1 : orig.functions[fi] = origF := by
      have := List.getElem?_eq_getElem hfiLt; rw [this] at hof; cases hof; rfl
    have h2 : opt.functions[fi] = optF := by
      have := List.getElem?_eq_getElem hfiLt2; rw [this] at hopf; cases hopf; rfl
    simp [h1, h2]
  have hfAll := hfall (origF, optF) hmemF
  simp only at hfAll
  rcases hfAll with ⟨⟨⟨hpc, hrt⟩, hblen⟩, hball⟩
  refine ⟨hpc, hrt, hblen, ?_⟩
  intro bi origB optB hob hopb
  have hbiLt : bi < origF.blocks.length := lt_of_getElem?_some hob
  have hbiLt2 : bi < optF.blocks.length := by omega
  have hmemB : (origB, optB) ∈ origF.blocks.zip optF.blocks := by
    rw [List.mem_iff_getElem]
    refine ⟨bi, by simp; omega, ?_⟩
    have h1 : origF.blocks[bi] = origB := by
      have := List.getElem?_eq_getElem hbiLt; rw [this] at hob; cases hob; rfl
    have h2 : optF.blocks[bi] = optB := by
      have := List.getElem?_eq_getElem hbiLt2; rw [this] at hopb; cases hopb; rfl
    simp [h1, h2]
  exact hball (origB, optB) hmemB

/-- Congruence of `runSymBlock` and `runSymBlockPeak` across `orig` and `opt` given the strong
    induction hypothesis for all strictly smaller fuel values `< fuel`. -/
private theorem runSymBlock_congr (w : Nat → Nat) {orig opt : ModuleV2} (hRel : ValidOptRel orig opt)
    {fi : Nat} {origF optF : FunctionV2}
    (hof : orig.functions[fi]? = some origF) (hopf : opt.functions[fi]? = some optF)
    (nodes : List SymNode) (params : List UInt64) (term : CanonTerm) :
    ∀ remEffs fuel mem effVals,
      (∀ (fuel' : Nat), fuel' < fuel → ∀ (fi' bi' : Nat) (origF' optF' : FunctionV2) (origB' optB' : BlockV2) (vals' : List UInt64) (mem' : List UInt8),
        orig.functions[fi']? = some origF' →
        opt.functions[fi']? = some optF' →
        origF'.blocks[bi']? = some origB' →
        optF'.blocks[bi']? = some optB' →
        (match bindParams optF'.valueTypes.length optF'.valueTypes optB'.params vals' with
         | .error e => Except.error e
         | .ok env => evalV2Core opt fuel' mem' (.block fi' bi' env)) =
        (match bindParams origF'.valueTypes.length origF'.valueTypes origB'.params vals' with
         | .error e => Except.error e
         | .ok env => evalV2Core orig fuel' mem' (.block fi' bi' env)) ∧
        (match bindParams optF'.valueTypes.length optF'.valueTypes optB'.params vals' with
         | .error _ => 0
         | .ok env => evalV2CorePeak w opt fuel' mem' (.block fi' bi' env)) =
        (match bindParams origF'.valueTypes.length origF'.valueTypes origB'.params vals' with
         | .error _ => 0
         | .ok env => evalV2CorePeak w orig fuel' mem' (.block fi' bi' env))) →
      runSymBlock opt optF fi nodes params term fuel mem effVals remEffs =
      runSymBlock orig origF fi nodes params term fuel mem effVals remEffs ∧
      runSymBlockPeak w opt optF fi nodes params term fuel mem effVals remEffs =
      runSymBlockPeak w orig origF fi nodes params term fuel mem effVals remEffs := by
  rcases hRel.funcRel fi origF optF hof hopf with ⟨_, hRetEq, hBLen, _⟩
  intro remEffs
  induction remEffs with
  | nil =>
      intro fuel mem effVals hIH
      cases term with
      | ret sv =>
          simp only [runSymBlock, runSymBlockPeak, hRetEq, and_self]
      | jump target sargs =>
          simp only [runSymBlock, runSymBlockPeak]
          cases fuel with
          | zero => exact ⟨rfl, rfl⟩
          | succ fuel' =>
              dsimp only
              by_cases ht : target < origF.blocks.length
              · have ht2 : target < optF.blocks.length := by omega
                have hob : origF.blocks[target]? = some origF.blocks[target] := List.getElem?_eq_getElem ht
                have hopb : optF.blocks[target]? = some optF.blocks[target] := List.getElem?_eq_getElem ht2
                rw [hob, hopb]; dsimp only
                cases evalSymList nodes params effVals sargs with
                | none => exact ⟨rfl, rfl⟩
                | some nextArgs =>
                    exact hIH fuel' (Nat.lt_succ_self _) fi target origF optF _ _ nextArgs mem hof hopf hob hopb
              · have ht2 : ¬ target < optF.blocks.length := by omega
                rw [List.getElem?_eq_none (Nat.le_of_not_lt ht), List.getElem?_eq_none (Nat.le_of_not_lt ht2)]
                exact ⟨rfl, rfl⟩
      | brIf sc tt sta et ea =>
          simp only [runSymBlock, runSymBlockPeak]
          cases fuel with
          | zero => exact ⟨rfl, rfl⟩
          | succ fuel' =>
              dsimp only
              cases evalSym nodes params effVals sc with
              | none => exact ⟨rfl, rfl⟩
              | some cv =>
                  dsimp only
                  by_cases hcv : (cv != 0) = true
                  · simp only [hcv, ↓reduceIte]
                    by_cases ht : tt < origF.blocks.length
                    · have ht2 : tt < optF.blocks.length := by omega
                      have hob : origF.blocks[tt]? = some origF.blocks[tt] := List.getElem?_eq_getElem ht
                      have hopb : optF.blocks[tt]? = some optF.blocks[tt] := List.getElem?_eq_getElem ht2
                      rw [hob, hopb]; dsimp only
                      cases evalSymList nodes params effVals sta with
                      | none => exact ⟨rfl, rfl⟩
                      | some nextArgs =>
                          exact hIH fuel' (Nat.lt_succ_self _) fi tt origF optF _ _ nextArgs mem hof hopf hob hopb
                    · have ht2 : ¬ tt < optF.blocks.length := by omega
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt ht), List.getElem?_eq_none (Nat.le_of_not_lt ht2)]
                      exact ⟨rfl, rfl⟩
                  · have hcvF : (cv != 0) = false := Bool.eq_false_iff.mpr hcv
                    simp only [hcvF, Bool.false_eq_true, ↓reduceIte]
                    by_cases ht : et < origF.blocks.length
                    · have ht2 : et < optF.blocks.length := by omega
                      have hob : origF.blocks[et]? = some origF.blocks[et] := List.getElem?_eq_getElem ht
                      have hopb : optF.blocks[et]? = some optF.blocks[et] := List.getElem?_eq_getElem ht2
                      rw [hob, hopb]; dsimp only
                      cases evalSymList nodes params effVals ea with
                      | none => exact ⟨rfl, rfl⟩
                      | some nextArgs =>
                          exact hIH fuel' (Nat.lt_succ_self _) fi et origF optF _ _ nextArgs mem hof hopf hob hopb
                    · have ht2 : ¬ et < optF.blocks.length := by omega
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt ht), List.getElem?_eq_none (Nat.le_of_not_lt ht2)]
                      exact ⟨rfl, rfl⟩
  | cons eff rest ih =>
      intro fuel mem effVals hIH
      cases eff with
      | load width signed dstTy asid =>
          simp only [runSymBlock, runSymBlockPeak]
          cases evalSym nodes params effVals asid with
          | none => exact ⟨rfl, rfl⟩
          | some av =>
              dsimp only
              cases memLoadLE mem av.toUInt32 width with
              | error e => exact ⟨rfl, rfl⟩
              | ok raw => exact ih fuel mem _ hIH
      | store width asid vsid =>
          simp only [runSymBlock, runSymBlockPeak]
          cases evalSym nodes params effVals asid with
          | none => exact ⟨rfl, rfl⟩
          | some av =>
              cases evalSym nodes params effVals vsid with
              | none => exact ⟨rfl, rfl⟩
              | some vv =>
                  dsimp only
                  cases memStoreLE mem av.toUInt32 width vv with
                  | error e => exact ⟨rfl, rfl⟩
                  | ok mem' => exact ih fuel mem' _ hIH
      | call callee sargs =>
          simp only [runSymBlock, runSymBlockPeak]
          cases evalSymList nodes params effVals sargs with
          | none => exact ⟨rfl, rfl⟩
          | some callArgs =>
              cases fuel with
              | zero => exact ⟨rfl, rfl⟩
              | succ fuel' =>
                  dsimp only
                  have hFLen := hRel.funcsLen
                  by_cases hc : callee < orig.functions.length
                  · have hc2 : callee < opt.functions.length := by omega
                    have hocf : orig.functions[callee]? = some orig.functions[callee] := List.getElem?_eq_getElem hc
                    have hopcf : opt.functions[callee]? = some opt.functions[callee] := List.getElem?_eq_getElem hc2
                    rw [hocf, hopcf]; dsimp only
                    rcases hRel.funcRel callee _ _ hocf hopcf with ⟨_, _, hCBLen, _⟩
                    by_cases hb0 : 0 < orig.functions[callee].blocks.length
                    · have hb0' : 0 < opt.functions[callee].blocks.length := by omega
                      have hob0 : orig.functions[callee].blocks[0]? = some orig.functions[callee].blocks[0] := List.getElem?_eq_getElem hb0
                      have hopb0 : opt.functions[callee].blocks[0]? = some opt.functions[callee].blocks[0] := List.getElem?_eq_getElem hb0'
                      rw [hob0, hopb0]; dsimp only
                      rcases hIH fuel' (Nat.lt_succ_self _) callee 0 _ _ _ _ callArgs mem hocf hopcf hob0 hopb0 with ⟨hCallEq, hCallPeak⟩
                      cases hbo1 : bindParams opt.functions[callee].valueTypes.length opt.functions[callee].valueTypes opt.functions[callee].blocks[0].params callArgs with
                      | error e =>
                          simp only [hbo1] at hCallEq hCallPeak ⊢
                          cases hbo2 : bindParams orig.functions[callee].valueTypes.length orig.functions[callee].valueTypes orig.functions[callee].blocks[0].params callArgs with
                          | error e2 => simp only [hbo2] at hCallEq ⊢; exact ⟨hCallEq, trivial⟩
                          | ok cenv2 =>
                              simp only [hbo2] at hCallEq ⊢
                              cases hcal2 : evalV2Core orig fuel' mem (.block callee 0 cenv2) with
                              | error e2 => simp only [hcal2] at hCallEq ⊢; exact ⟨hCallEq, trivial⟩
                              | ok _ => simp only [hcal2] at hCallEq; cases hCallEq
                      | ok cenv1 =>
                          simp only [hbo1] at hCallEq hCallPeak ⊢
                          cases hcal1 : evalV2Core opt fuel' mem (.block callee 0 cenv1) with
                          | error e =>
                              simp only [hcal1] at hCallEq ⊢
                              cases hbo2 : bindParams orig.functions[callee].valueTypes.length orig.functions[callee].valueTypes orig.functions[callee].blocks[0].params callArgs with
                              | error e2 => simp only [hbo2] at hCallEq ⊢; exact ⟨hCallEq, trivial⟩
                              | ok cenv2 =>
                                  simp only [hbo2] at hCallEq ⊢
                                  cases hcal2 : evalV2Core orig fuel' mem (.block callee 0 cenv2) with
                                  | error e2 => simp only [hcal2] at hCallEq ⊢; exact ⟨hCallEq, trivial⟩
                                  | ok _ => simp only [hcal2] at hCallEq; cases hCallEq
                          | ok res1 =>
                              rcases res1 with ⟨retVal, mem2, remFuel⟩
                              simp only [hcal1] at hCallEq ⊢
                              cases hbo2 : bindParams orig.functions[callee].valueTypes.length orig.functions[callee].valueTypes orig.functions[callee].blocks[0].params callArgs with
                              | error e2 => simp only [hbo2] at hCallEq; cases hCallEq
                              | ok cenv2 =>
                                  simp only [hbo2] at hCallEq hCallPeak ⊢
                                  cases hcal2 : evalV2Core orig fuel' mem (.block callee 0 cenv2) with
                                  | error e2 => simp only [hcal2] at hCallEq; cases hCallEq
                                  | ok res2 =>
                                      simp only [hcal2] at hCallEq; cases hCallEq
                                      have hRest := ih (min remFuel fuel') mem2 (effVals ++ [retVal])
                                        (fun f'' hf'' => hIH f'' (Nat.lt_of_lt_of_le hf'' (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ _))))
                                      exact ⟨hRest.1, by rw [hCallPeak, hRest.2]⟩
                    · have hb0' : ¬ 0 < opt.functions[callee].blocks.length := by omega
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hb0), List.getElem?_eq_none (Nat.le_of_not_lt hb0')]
                      exact ⟨rfl, rfl⟩
                  · have hc2 : ¬ callee < opt.functions.length := by omega
                    rw [List.getElem?_eq_none (Nat.le_of_not_lt hc), List.getElem?_eq_none (Nat.le_of_not_lt hc2)]
                    exact ⟨rfl, rfl⟩

/-- Strong induction over `fuel`: every validated block pair evaluates identically (both result
    and exact peak call-stack weight) on `opt` and `orig`. -/
private theorem evalBlockPair_equiv (w : Nat → Nat) {orig opt : ModuleV2} (hRel : ValidOptRel orig opt) :
    ∀ (fuel fi bi : Nat) (origF optF : FunctionV2) (origB optB : BlockV2) (vals : List UInt64) (mem : List UInt8),
      orig.functions[fi]? = some origF →
      opt.functions[fi]? = some optF →
      origF.blocks[bi]? = some origB →
      optF.blocks[bi]? = some optB →
      (match bindParams optF.valueTypes.length optF.valueTypes optB.params vals with
       | .error e => Except.error e
       | .ok env => evalV2Core opt fuel mem (.block fi bi env)) =
      (match bindParams origF.valueTypes.length origF.valueTypes origB.params vals with
       | .error e => Except.error e
       | .ok env => evalV2Core orig fuel mem (.block fi bi env)) ∧
      (match bindParams optF.valueTypes.length optF.valueTypes optB.params vals with
       | .error _ => 0
       | .ok env => evalV2CorePeak w opt fuel mem (.block fi bi env)) =
      (match bindParams origF.valueTypes.length origF.valueTypes origB.params vals with
       | .error _ => 0
       | .ok env => evalV2CorePeak w orig fuel mem (.block fi bi env)) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      intro fi bi origF optF origB optB vals mem hof hopf hob hopb
      rcases hRel.funcRel fi origF optF hof hopf with ⟨_, _, _, hBlockRel⟩
      have hPair := hBlockRel bi origB optB hob hopb
      unfold validateOptBlockPair at hPair
      split at hPair
      · cases hPair
      · rename_i hPTNotF
        have hPT : paramTypesMatch origF origB.params optF optB.params = true := by
          cases hm : paramTypesMatch origF origB.params optF optB.params <;> simp [hm] at hPTNotF ⊢
        have hParamsLen : origB.params.length = optB.params.length := by
          unfold paramTypesMatch at hPT
          simp only [Bool.and_eq_true, beq_iff_eq] at hPT
          exact hPT.1
        cases hs1 : symExecBlock orig origF origB [] with
        | none => simp only [hs1] at hPair; cases hPair
        | some r1 =>
            rcases r1 with ⟨nodes1, origEff, origTerm⟩
            simp only [hs1] at hPair
            cases hs2 : symExecBlock opt optF optB nodes1 with
            | none => simp only [hs2] at hPair; cases hPair
            | some r2 =>
                rcases r2 with ⟨nodes2, optEff, optTerm⟩
                simp only [hs2] at hPair
                simp only [Bool.and_eq_true, beq_iff_eq] at hPair
                rcases hPair with ⟨hEffEq, hTermEq⟩
                subst hEffEq hTermEq
                by_cases hLenV : origB.params.length = vals.length
                · have hFuncOrig : validateFunctionV2 orig origF = true := by
                    have hvo := hRel.valOrig
                    unfold validateModuleV2 at hvo
                    simp only [Bool.and_eq_true, List.all_eq_true] at hvo
                    exact hvo.2 origF (List.mem_of_getElem? hof)
                  have hFuncOpt : validateFunctionV2 opt optF = true := by
                    have hvopt := hRel.valOpt
                    unfold validateModuleV2 at hvopt
                    simp only [Bool.and_eq_true, List.all_eq_true] at hvopt
                    exact hvopt.2 optF (List.mem_of_getElem? hopf)
                  rcases validateFunctionV2_blocks hFuncOrig bi origB hob with ⟨dgO, dgO', hDgOLen, hValBO⟩
                  rcases validateFunctionV2_blocks hFuncOpt bi optB hopb with ⟨dgP, dgP', hDgPLen, hValBP⟩
                  -- Both bindParams succeed because both blocks pass validateBlockParams
                  have hBindOrig : ∃ envO, bindParams origF.valueTypes.length origF.valueTypes origB.params vals = .ok envO := by
                    unfold bindParams
                    simp only [hLenV, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                    unfold validateSingleBlockV2 at hValBO
                    dsimp only at hValBO
                    cases hvp : validateBlockParams origF.valueTypes.length origB.params dgO (List.replicate origF.valueTypes.length false) with
                    | none => simp only [hvp] at hValBO; cases hValBO
                    | some p =>
                        rcases p with ⟨dg1, db1⟩
                        exact bindParams_ok_of_valid origF origB.params vals dgO _ dg1 db1
                          (List.replicate origF.valueTypes.length 0) hLenV (by simp) hDgOLen (by simp) hvp
                  have hBindOpt : ∃ envP, bindParams optF.valueTypes.length optF.valueTypes optB.params vals = .ok envP := by
                    unfold bindParams
                    have hLenP : optB.params.length = vals.length := by omega
                    simp only [hLenP, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                    unfold validateSingleBlockV2 at hValBP
                    dsimp only at hValBP
                    cases hvp : validateBlockParams optF.valueTypes.length optB.params dgP (List.replicate optF.valueTypes.length false) with
                    | none => simp only [hvp] at hValBP; cases hValBP
                    | some p =>
                        rcases p with ⟨dg1, db1⟩
                        exact bindParams_ok_of_valid optF optB.params vals dgP _ dg1 db1
                          (List.replicate optF.valueTypes.length 0) hLenP (by simp) hDgPLen (by simp) hvp
                  rcases hBindOrig with ⟨envO, hBO⟩
                  rcases hBindOpt with ⟨envP, hBP⟩
                  rw [hBO, hBP]
                  let effTys := origEff.map (symEffectResultTy orig)
                  have hEffTysOrig : ∀ (k : Nat) (e : SymEffect), origEff[k]? = some e → effTys[k]? = some (symEffectResultTy orig e) := by
                    intro k e hk; simp [effTys, hk]
                  have hEffTysOpt : ∀ (k : Nat) (e : SymEffect), origEff[k]? = some e → effTys[k]? = some (symEffectResultTy opt e) := by
                    intro k e hk
                    have h1 := hEffTysOrig k e hk
                    suffices symEffectResultTy orig e = symEffectResultTy opt e by rw [← this]; exact h1
                    cases e with
                    | load _ _ _ _ | store _ _ _ => rfl
                    | call callee _ =>
                        simp only [symEffectResultTy]
                        by_cases hc : callee < orig.functions.length
                        · have hc2 : callee < opt.functions.length := by have := hRel.funcsLen; omega
                          have hcf1 : orig.functions[callee]? = some orig.functions[callee] := List.getElem?_eq_getElem hc
                          have hcf2 : opt.functions[callee]? = some opt.functions[callee] := List.getElem?_eq_getElem hc2
                          rw [hcf1, hcf2]
                          rcases hRel.funcRel callee _ _ hcf1 hcf2 with ⟨_, hrt, _, _⟩
                          simp [hrt]
                        · have hc2 : ¬ callee < opt.functions.length := by have := hRel.funcsLen; omega
                          rw [List.getElem?_eq_none (Nat.le_of_not_lt hc), List.getElem?_eq_none (Nat.le_of_not_lt hc2)]
                  have hWF0 : ArenaWF [] := fun _ _ h => by cases h
                  have hTyped0 : ArenaTyped (blockParamTys origF origB.params) effTys [] :=
                    ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
                  have hW1 := symExecBlock_wf_ext hWF0 hTyped0 hEffTysOrig hDgOLen hValBO hs1
                  have hPTysEq := blockParamTys_eq_of_paramTypesMatch origF optF origB.params optB.params hPT
                  have hTyped1Opt : ArenaTyped (blockParamTys optF optB.params) effTys nodes1 := by
                    rw [← hPTysEq]; exact hW1.2.2
                  have hW2 := symExecBlock_wf_ext hW1.2.1 hTyped1Opt hEffTysOpt hDgPLen hValBP hs2
                  have hOrigEv := evalBlock_eq_runSymBlock w hRel.valOrig hof hob hWF0 hTyped0 hEffTysOrig
                    hs1 hW2.1 hW2.2.1 hBO (fuel := fuel) (mem := mem)
                  have hOptEv := evalBlock_eq_runSymBlock w hRel.valOpt hopf hopb hW1.2.1 hTyped1Opt hEffTysOpt
                    hs2 (ArenaExt.refl nodes2) hW2.2.1 hBP (fuel := fuel) (mem := mem)
                  have hParamsMaskEq := maskParamList_eq_of_paramTypesMatch origF optF origB.params optB.params vals hPT
                  dsimp only
                  rw [hOptEv.1, hOrigEv.1, hOptEv.2, hOrigEv.2, ← hParamsMaskEq]
                  exact runSymBlock_congr w hRel hof hopf nodes2 (maskParamList origF origB.params vals) origTerm
                    origEff fuel mem [] (fun f' hf' => ih f' hf')
                · unfold bindParams
                  have hneO : (origB.params.length != vals.length) = true := by simp [hLenV]
                  have hneP : (optB.params.length != vals.length) = true := by simp [← hParamsLen, hLenV]
                  simp [hneO, hneP]

/-- **Gate 1 Soundness Theorem (`validateIrOpt_sound`)**:
    If `validateIrOpt orig opt = true`, then `evalModuleV2 opt` produces the exact same
    result as `evalModuleV2 orig` for every function, argument list, linear memory, and fuel. -/
theorem validateIrOpt_sound (orig opt : ModuleV2)
    (hVal : validateIrOpt orig opt = true)
    (funcIdx : Nat) (args : List UInt64) (initMem : List UInt8) (fuel : Nat) :
    evalModuleV2 opt funcIdx args initMem fuel =
    evalModuleV2 orig funcIdx args initMem fuel := by
  have hRel := validOptRel_of_validateIrOpt hVal
  unfold evalModuleV2
  simp only [hRel.valOrig, hRel.valOpt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hFLen := hRel.funcsLen
  by_cases hfi : funcIdx < orig.functions.length
  · have hfi2 : funcIdx < opt.functions.length := by omega
    have hof : orig.functions[funcIdx]? = some orig.functions[funcIdx] := List.getElem?_eq_getElem hfi
    have hopf : opt.functions[funcIdx]? = some opt.functions[funcIdx] := List.getElem?_eq_getElem hfi2
    rw [hof, hopf]
    rcases hRel.funcRel funcIdx _ _ hof hopf with ⟨hPC, _, hBLen, _⟩
    simp only [hPC, hRel.memSize]
    split
    · rfl
    · split
      · rfl
      · unfold evalFuncV2
        cases fuel with
        | zero => rfl
        | succ fuel' =>
            simp only [hof, hopf]
            by_cases hb0 : 0 < orig.functions[funcIdx].blocks.length
            · have hb0' : 0 < opt.functions[funcIdx].blocks.length := by omega
              have hob0 : orig.functions[funcIdx].blocks[0]? = some orig.functions[funcIdx].blocks[0] := List.getElem?_eq_getElem hb0
              have hopb0 : opt.functions[funcIdx].blocks[0]? = some opt.functions[funcIdx].blocks[0] := List.getElem?_eq_getElem hb0'
              rw [hob0, hopb0]; dsimp only
              have hEq := (evalBlockPair_equiv (fun _ => 1) hRel fuel' funcIdx 0 _ _ _ _ args initMem hof hopf hob0 hopb0).1
              exact congrArg (fun r => match r with | .error e => Except.error e | .ok (val, finalMem, _) => Except.ok (val, finalMem)) hEq
            · have hb0' : ¬ 0 < opt.functions[funcIdx].blocks.length := by omega
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hb0), List.getElem?_eq_none (Nat.le_of_not_lt hb0')]
  · have hfi2 : ¬ funcIdx < opt.functions.length := by omega
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hfi), List.getElem?_eq_none (Nat.le_of_not_lt hfi2)]

/-- **Gate 1 Peak Call-Stack Preservation (`validateIrOpt_peak_eq`)**:
    Because Gate 1 preserves exact call sequences and control-flow decisions, `opt` and `orig`
    have the exact same peak active call-stack weight under any per-function weight `w`. -/
theorem validateIrOpt_peak_eq (orig opt : ModuleV2) (w : Nat → Nat)
    (hVal : validateIrOpt orig opt = true)
    (funcIdx : Nat) (args : List UInt64) (initMem : List UInt8) (fuel : Nat) :
    evalFuncV2Peak w opt funcIdx args initMem fuel =
    evalFuncV2Peak w orig funcIdx args initMem fuel := by
  have hRel := validOptRel_of_validateIrOpt hVal
  have hFLen := hRel.funcsLen
  unfold evalFuncV2Peak
  cases fuel with
  | zero => rfl
  | succ fuel' =>
      dsimp only
      by_cases hfi : funcIdx < orig.functions.length
      · have hfi2 : funcIdx < opt.functions.length := by omega
        have hof : orig.functions[funcIdx]? = some orig.functions[funcIdx] := List.getElem?_eq_getElem hfi
        have hopf : opt.functions[funcIdx]? = some opt.functions[funcIdx] := List.getElem?_eq_getElem hfi2
        rw [hof, hopf]; dsimp only
        rcases hRel.funcRel funcIdx _ _ hof hopf with ⟨_, _, hBLen, _⟩
        by_cases hb0 : 0 < orig.functions[funcIdx].blocks.length
        · have hb0' : 0 < opt.functions[funcIdx].blocks.length := by omega
          have hob0 : orig.functions[funcIdx].blocks[0]? = some orig.functions[funcIdx].blocks[0] := List.getElem?_eq_getElem hb0
          have hopb0 : opt.functions[funcIdx].blocks[0]? = some opt.functions[funcIdx].blocks[0] := List.getElem?_eq_getElem hb0'
          rw [hob0, hopb0]; dsimp only
          have hP := evalBlockPair_equiv w hRel fuel' funcIdx 0 _ _ _ _ args initMem hof hopf hob0 hopb0
          cases hbo1 : bindParams opt.functions[funcIdx].valueTypes.length opt.functions[funcIdx].valueTypes opt.functions[funcIdx].blocks[0].params args with
          | error e1 =>
              simp only [hbo1] at hP ⊢
              cases hbo2 : bindParams orig.functions[funcIdx].valueTypes.length orig.functions[funcIdx].valueTypes orig.functions[funcIdx].blocks[0].params args with
              | error _ => rfl
              | ok env2 =>
                  simp only [hbo2] at hP ⊢
                  -- Both blocks have matching param counts and passed validateBlockParams, so bindParams agrees;
                  -- even simpler: match directly via hP.1? Wait: if evalV2Core returned `.error e1`, bindParams could still differ only on invalid block!
                  -- Actually both blocks passed validateSingleBlockV2 so bindParams succeeds iff params.length == args.length,
                  -- and paramTypesMatch guarantees equal param lengths!
                  have hpair := (hRel.funcRel funcIdx _ _ hof hopf).2.2.2 0 _ _ hob0 hopb0
                  unfold validateOptBlockPair at hpair
                  have hpt : paramTypesMatch orig.functions[funcIdx] orig.functions[funcIdx].blocks[0].params
                      opt.functions[funcIdx] opt.functions[funcIdx].blocks[0].params = true := by
                    cases h : paramTypesMatch orig.functions[funcIdx] orig.functions[funcIdx].blocks[0].params
                        opt.functions[funcIdx] opt.functions[funcIdx].blocks[0].params with
                    | true => rfl
                    | false => simp [h] at hpair
                  unfold paramTypesMatch at hpt
                  simp only [Bool.and_eq_true, beq_iff_eq] at hpt
                  have hlen2 : orig.functions[funcIdx].blocks[0].params.length = args.length := by
                    unfold bindParams at hbo2
                    cases hne : (orig.functions[funcIdx].blocks[0].params.length != args.length) with
                    | true => simp [hne] at hbo2
                    | false => exact bne_eq_false_iff_eq.mp hne
                  have hFuncOpt : validateFunctionV2 opt opt.functions[funcIdx] = true := by
                    have hvopt := hRel.valOpt; unfold validateModuleV2 at hvopt
                    simp only [Bool.and_eq_true, List.all_eq_true] at hvopt
                    exact hvopt.2 _ (List.mem_of_getElem? hopf)
                  rcases validateFunctionV2_blocks hFuncOpt 0 _ hopb0 with ⟨dgP, dgP', hDgPLen, hValBP⟩
                  unfold validateSingleBlockV2 at hValBP; dsimp only at hValBP
                  cases hvp : validateBlockParams opt.functions[funcIdx].valueTypes.length opt.functions[funcIdx].blocks[0].params dgP
                      (List.replicate opt.functions[funcIdx].valueTypes.length false) with
                  | none => simp [hvp] at hValBP
                  | some p =>
                      rcases p with ⟨dg1, db1⟩
                      have hOk1 := bindParams_ok_of_valid opt.functions[funcIdx] opt.functions[funcIdx].blocks[0].params args
                        dgP _ dg1 db1 (List.replicate opt.functions[funcIdx].valueTypes.length 0)
                        (by omega) (by simp) hDgPLen (by simp) hvp
                      unfold bindParams at hbo1
                      simp only [show (opt.functions[funcIdx].blocks[0].params.length != args.length) = false by simp [← hpt.1, hlen2],
                        Bool.false_eq_true, ↓reduceIte] at hbo1
                      rcases hOk1 with ⟨_, hOk1⟩; rw [hOk1] at hbo1; cases hbo1
          | ok env1 =>
              simp only [hbo1] at hP ⊢
              cases hbo2 : bindParams orig.functions[funcIdx].valueTypes.length orig.functions[funcIdx].valueTypes orig.functions[funcIdx].blocks[0].params args with
              | ok env2 =>
                  simp only [hbo2] at hP ⊢
                  rw [hP.2]
              | error _ =>
                  have hpair := (hRel.funcRel funcIdx _ _ hof hopf).2.2.2 0 _ _ hob0 hopb0
                  unfold validateOptBlockPair at hpair
                  have hpt : paramTypesMatch orig.functions[funcIdx] orig.functions[funcIdx].blocks[0].params
                      opt.functions[funcIdx] opt.functions[funcIdx].blocks[0].params = true := by
                    cases h : paramTypesMatch orig.functions[funcIdx] orig.functions[funcIdx].blocks[0].params
                        opt.functions[funcIdx] opt.functions[funcIdx].blocks[0].params with
                    | true => rfl
                    | false => simp [h] at hpair
                  unfold paramTypesMatch at hpt
                  simp only [Bool.and_eq_true, beq_iff_eq] at hpt
                  have hlen1 : opt.functions[funcIdx].blocks[0].params.length = args.length := by
                    unfold bindParams at hbo1
                    cases hne : (opt.functions[funcIdx].blocks[0].params.length != args.length) with
                    | true => simp [hne] at hbo1
                    | false => exact bne_eq_false_iff_eq.mp hne
                  have hFuncOrig : validateFunctionV2 orig orig.functions[funcIdx] = true := by
                    have hvo := hRel.valOrig; unfold validateModuleV2 at hvo
                    simp only [Bool.and_eq_true, List.all_eq_true] at hvo
                    exact hvo.2 _ (List.mem_of_getElem? hof)
                  rcases validateFunctionV2_blocks hFuncOrig 0 _ hob0 with ⟨dgO, dgO', hDgOLen, hValBO⟩
                  unfold validateSingleBlockV2 at hValBO; dsimp only at hValBO
                  cases hvp : validateBlockParams orig.functions[funcIdx].valueTypes.length orig.functions[funcIdx].blocks[0].params dgO
                      (List.replicate orig.functions[funcIdx].valueTypes.length false) with
                  | none => simp [hvp] at hValBO
                  | some p =>
                      rcases p with ⟨dg1, db1⟩
                      have hOk2 := bindParams_ok_of_valid orig.functions[funcIdx] orig.functions[funcIdx].blocks[0].params args
                        dgO _ dg1 db1 (List.replicate orig.functions[funcIdx].valueTypes.length 0)
                        (by omega) (by simp) hDgOLen (by simp) hvp
                      unfold bindParams at hbo2
                      simp only [show (orig.functions[funcIdx].blocks[0].params.length != args.length) = false by simp [hpt.1, hlen1],
                        Bool.false_eq_true, ↓reduceIte] at hbo2
                      rcases hOk2 with ⟨_, hOk2⟩; rw [hOk2] at hbo2; cases hbo2
        · have hb0' : ¬ 0 < opt.functions[funcIdx].blocks.length := by omega
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hb0), List.getElem?_eq_none (Nat.le_of_not_lt hb0')]
      · have hfi2 : ¬ funcIdx < opt.functions.length := by omega
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hfi), List.getElem?_eq_none (Nat.le_of_not_lt hfi2)]

end Magnetite.Proofs.V2OptValidator
