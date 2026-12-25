import Magnetite.MiniIRv2.OptValidatorSpec

/-!
# Gate 1 Soundness — Verified Witness-Driven MiniIR v2 IR Optimizer Validator

Proves:
1. `validateIrOpt_sound`: forward bounded-fuel semantic preservation (`orig = .ok` at `fuel` →
   `opt = .ok` at the same `fuel` with identical return value and final linear memory),
   covering intra-block CSE/algebraic/cast simplifications, dead-block elimination,
   block renumbering, and empty/value-specialized jump threading.
2. `validateIrOpt_peak_eq`: exact active call-stack peak equality for any per-function weight `w`
   (folded trampoline hops perform zero effects/calls).
3. `validateIrOpt_dead_unreachable`: every block classified `.dead` by a validated `OptCert`
   is semantically unreachable from every function entry on all runs.
4. `extractIrBranchProvenance_sound_and_complete`: target-independent branch provenance
   soundness and completeness for every `TermV2.brIf` in `orig`.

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

private theorem evalBinOpV2_canonicalizeCmpOp (rawOp : BinOpV2) (opTy : IntTy) (a b : UInt64) :
    let (op, sw) :=
      match rawOp with
      | .gtU => (BinOpV2.ltU, true)
      | .geU => (BinOpV2.leU, true)
      | .gtS => (BinOpV2.ltS, true)
      | .geS => (BinOpV2.leS, true)
      | _ => (rawOp, false)
    evalBinOpV2 rawOp opTy a b = if sw then evalBinOpV2 op opTy b a else evalBinOpV2 op opTy a b := by
  cases rawOp <;> rfl

private theorem maskVal_toNat (ty : IntTy) (v : UInt64) :
    (maskVal ty v).toNat = v.toNat % 2 ^ ty.bitWidth := by
  unfold maskVal
  cases ty <;> simp only [IntTy.mask, IntTy.bitWidth]
  all_goals
    try (
      change (v.toBitVec &&& (2 ^ 8 - 1 : BitVec 64)).toNat = v.toNat % 2 ^ 8
      rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod v.toNat 8)
    try (
      change (v.toBitVec &&& (2 ^ 16 - 1 : BitVec 64)).toNat = v.toNat % 2 ^ 16
      rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod v.toNat 16)
    try (
      change (v.toBitVec &&& (2 ^ 32 - 1 : BitVec 64)).toNat = v.toNat % 2 ^ 32
      rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod v.toNat 32)
    try (
      have hff : v &&& 0xFFFFFFFFFFFFFFFF = v := by
        apply u64_ext
        have h1 : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 := rfl
        rw [UInt64.toBitVec_and, h1, BitVec.and_allOnes]
      rw [hff]; exact (Nat.mod_eq_of_lt v.toBitVec.isLt).symm)

private theorem two_pow_dvd_64 (ty : IntTy) : 2 ^ ty.bitWidth ∣ 2 ^ 64 := by
  cases ty <;> simp [IntTy.bitWidth] <;> decide

private theorem maskVal_add_left (ty : IntTy) (a b : UInt64) :
    maskVal ty (maskVal ty a + b) = maskVal ty (a + b) := by
  apply u64_ext; apply BitVec.eq_of_toNat_eq
  change (maskVal ty (maskVal ty a + b)).toNat = (maskVal ty (a + b)).toNat
  rw [maskVal_toNat, maskVal_toNat]
  have hdvd := two_pow_dvd_64 ty
  simp only [UInt64.toNat_add, Nat.mod_mod_of_dvd _ hdvd, maskVal_toNat, Nat.mod_add_mod]

private theorem maskVal_add_right (ty : IntTy) (a b : UInt64) :
    maskVal ty (a + maskVal ty b) = maskVal ty (a + b) := by
  rw [UInt64.add_comm a (maskVal ty b), maskVal_add_left, UInt64.add_comm]

private theorem maskVal_sub_left (ty : IntTy) (a b : UInt64) :
    maskVal ty (maskVal ty a - b) = maskVal ty (a - b) := by
  apply u64_ext; apply BitVec.eq_of_toNat_eq
  change (maskVal ty (maskVal ty a - b)).toNat = (maskVal ty (a - b)).toNat
  rw [maskVal_toNat, maskVal_toNat]
  have hdvd := two_pow_dvd_64 ty
  have h1 : (maskVal ty a - b).toNat = (a.toNat % 2 ^ ty.bitWidth + (2 ^ 64 - b.toNat)) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, maskVal_toNat, Nat.add_comm]
  have h2 : (a - b).toNat = (a.toNat + (2 ^ 64 - b.toNat)) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, Nat.add_comm]
  rw [h1, h2, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_add_mod]

private theorem maskVal_sub_right (ty : IntTy) (a b : UInt64) :
    maskVal ty (a - maskVal ty b) = maskVal ty (a - b) := by
  apply u64_ext; apply BitVec.eq_of_toNat_eq
  change (maskVal ty (a - maskVal ty b)).toNat = (maskVal ty (a - b)).toNat
  rw [maskVal_toNat, maskVal_toNat]
  have hdvd := two_pow_dvd_64 ty
  have h1 : (a - maskVal ty b).toNat = (a.toNat + (2 ^ 64 - b.toNat % 2 ^ ty.bitWidth)) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, maskVal_toNat, Nat.add_comm]
  have h2 : (a - b).toNat = (a.toNat + (2 ^ 64 - b.toNat)) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, Nat.add_comm]
  rw [h1, h2, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd]
  have hbLt : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have hmodLe : b.toNat % 2 ^ ty.bitWidth ≤ b.toNat := Nat.mod_le _ _
  have hdiv : b.toNat = b.toNat % 2 ^ ty.bitWidth + (b.toNat / 2 ^ ty.bitWidth) * 2 ^ ty.bitWidth := by
    have := Nat.div_add_mod b.toNat (2 ^ ty.bitWidth); rw [Nat.mul_comm] at this; omega
  have heq : a.toNat + (2 ^ 64 - b.toNat % 2 ^ ty.bitWidth) =
      (a.toNat + (2 ^ 64 - b.toNat)) + (b.toNat / 2 ^ ty.bitWidth) * 2 ^ ty.bitWidth := by
    omega
  rw [heq, Nat.add_mul_mod_self_right]

private theorem evalBinOpV2_add_add_reassoc (opTy : IntTy) (x c1 c2 : UInt64) :
    evalBinOpV2 .add opTy (evalBinOpV2 .add opTy x c1) c2 =
    evalBinOpV2 .add opTy x (maskVal opTy (evalBinOpV2 .add opTy c1 c2)) := by
  simp only [evalBinOpV2, maskVal_idem, maskVal_add_left, maskVal_add_right, UInt64.add_assoc]

private theorem evalBinOpV2_sub_add_reassoc (opTy : IntTy) (x c1 c2 : UInt64) :
    evalBinOpV2 .add opTy (evalBinOpV2 .sub opTy x c1) c2 =
    evalBinOpV2 .add opTy x (maskVal opTy (evalBinOpV2 .sub opTy c2 c1)) := by
  simp only [evalBinOpV2, maskVal_idem, maskVal_add_left, maskVal_add_right, maskVal_sub_left, maskVal_sub_right]
  congr 1
  apply u64_ext
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [BitVec.add_comm (-c1.toBitVec) c2.toBitVec]

private theorem evalBinOpV2_add_sub_reassoc (opTy : IntTy) (x c1 c2 : UInt64) :
    evalBinOpV2 .sub opTy (evalBinOpV2 .add opTy x c1) c2 =
    evalBinOpV2 .add opTy x (maskVal opTy (evalBinOpV2 .sub opTy c1 c2)) := by
  simp only [evalBinOpV2, maskVal_idem, maskVal_add_left, maskVal_add_right, maskVal_sub_left, maskVal_sub_right]
  congr 1
  apply u64_ext
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem evalBinOpV2_sub_sub_reassoc (opTy : IntTy) (x c1 c2 : UInt64) :
    evalBinOpV2 .sub opTy (evalBinOpV2 .sub opTy x c1) c2 =
    evalBinOpV2 .sub opTy x (maskVal opTy (evalBinOpV2 .add opTy c1 c2)) := by
  simp only [evalBinOpV2, maskVal_idem, maskVal_add_left, maskVal_add_right, maskVal_sub_left, maskVal_sub_right]
  congr 1
  apply u64_ext
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.neg_add]

private theorem evalBinOpV2_xor_xor_reassoc (opTy : IntTy) (x c1 c2 : UInt64) :
    evalBinOpV2 .xor opTy (evalBinOpV2 .xor opTy x c1) c2 =
    evalBinOpV2 .xor opTy x (maskVal opTy (evalBinOpV2 .xor opTy c1 c2)) := by
  simp only [evalBinOpV2, maskVal]
  apply u64_ext; ext i
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getElem_and, BitVec.getElem_xor]
  cases opTy.mask.toBitVec[i] <;> cases x.toBitVec[i] <;> cases c1.toBitVec[i] <;> cases c2.toBitVec[i] <;> rfl

private theorem evalBinOpV2_and_and_reassoc (opTy : IntTy) (x c1 c2 : UInt64) :
    evalBinOpV2 .and opTy (evalBinOpV2 .and opTy x c1) c2 =
    evalBinOpV2 .and opTy x (maskVal opTy (evalBinOpV2 .and opTy c1 c2)) := by
  simp only [evalBinOpV2, maskVal]
  apply u64_ext; ext i
  simp only [UInt64.toBitVec_and, BitVec.getElem_and]
  cases opTy.mask.toBitVec[i] <;> cases x.toBitVec[i] <;> cases c1.toBitVec[i] <;> cases c2.toBitVec[i] <;> rfl

private theorem evalBinOpV2_or_or_reassoc (opTy : IntTy) (x c1 c2 : UInt64) :
    evalBinOpV2 .or opTy (evalBinOpV2 .or opTy x c1) c2 =
    evalBinOpV2 .or opTy x (maskVal opTy (evalBinOpV2 .or opTy c1 c2)) := by
  simp only [evalBinOpV2, maskVal]
  apply u64_ext; ext i
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
  cases opTy.mask.toBitVec[i] <;> cases x.toBitVec[i] <;> cases c1.toBitVec[i] <;> cases c2.toBitVec[i] <;> rfl

private theorem evalBinOpV2_add_sub_cancel_r (opTy : IntTy) (x y : UInt64) (hx : maskVal opTy x = x) :
    evalBinOpV2 .sub opTy (evalBinOpV2 .add opTy x y) y = x := by
  rw [evalBinOpV2_add_sub_reassoc, evalBinOpV2_self_sub, maskVal_zero,
      evalBinOpV2_add_zero opTy x 0 hx (maskVal_zero opTy)]

private theorem evalBinOpV2_add_sub_cancel_l (opTy : IntTy) (x y : UInt64) (hy : maskVal opTy y = y) :
    evalBinOpV2 .sub opTy (evalBinOpV2 .add opTy x y) x = y := by
  rw [evalBinOpV2_comm .add opTy x y rfl]
  exact evalBinOpV2_add_sub_cancel_r opTy y x hy

private theorem evalBinOpV2_sub_add_cancel_r (opTy : IntTy) (x y : UInt64) (hx : maskVal opTy x = x) :
    evalBinOpV2 .add opTy (evalBinOpV2 .sub opTy x y) y = x := by
  rw [evalBinOpV2_sub_add_reassoc, evalBinOpV2_self_sub, maskVal_zero,
      evalBinOpV2_add_zero opTy x 0 hx (maskVal_zero opTy)]

private theorem evalBinOpV2_xor_xor_cancel_r (opTy : IntTy) (x y : UInt64) (hx : maskVal opTy x = x) :
    evalBinOpV2 .xor opTy (evalBinOpV2 .xor opTy x y) y = x := by
  rw [evalBinOpV2_xor_xor_reassoc, evalBinOpV2_self_xor, maskVal_zero,
      evalBinOpV2_xor_zero opTy x 0 hx (maskVal_zero opTy)]

private theorem evalBinOpV2_xor_xor_cancel_l (opTy : IntTy) (x y : UInt64) (hy : maskVal opTy y = y) :
    evalBinOpV2 .xor opTy (evalBinOpV2 .xor opTy x y) x = y := by
  rw [evalBinOpV2_comm .xor opTy x y rfl]
  exact evalBinOpV2_xor_xor_cancel_r opTy y x hy

private theorem evalBinOpV2_and_and_absorb_r (opTy : IntTy) (x y : UInt64) :
    evalBinOpV2 .and opTy (evalBinOpV2 .and opTy x y) y = evalBinOpV2 .and opTy x y := by
  simp only [evalBinOpV2, maskVal]
  apply u64_ext; ext i
  simp only [UInt64.toBitVec_and, BitVec.getElem_and]
  cases opTy.mask.toBitVec[i] <;> cases x.toBitVec[i] <;> cases y.toBitVec[i] <;> rfl

private theorem evalBinOpV2_and_and_absorb_l (opTy : IntTy) (x y : UInt64) :
    evalBinOpV2 .and opTy (evalBinOpV2 .and opTy x y) x = evalBinOpV2 .and opTy x y := by
  rw [evalBinOpV2_comm .and opTy x y rfl, evalBinOpV2_and_and_absorb_r,
      evalBinOpV2_comm .and opTy y x rfl]

private theorem evalBinOpV2_or_or_absorb_r (opTy : IntTy) (x y : UInt64) :
    evalBinOpV2 .or opTy (evalBinOpV2 .or opTy x y) y = evalBinOpV2 .or opTy x y := by
  simp only [evalBinOpV2, maskVal]
  apply u64_ext; ext i
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
  cases opTy.mask.toBitVec[i] <;> cases x.toBitVec[i] <;> cases y.toBitVec[i] <;> rfl

private theorem evalBinOpV2_or_or_absorb_l (opTy : IntTy) (x y : UInt64) :
    evalBinOpV2 .or opTy (evalBinOpV2 .or opTy x y) x = evalBinOpV2 .or opTy x y := by
  rw [evalBinOpV2_comm .or opTy x y rfl, evalBinOpV2_or_or_absorb_r,
      evalBinOpV2_comm .or opTy y x rfl]

private theorem evalCastV2_trunc_trunc (innerSrcTy srcTy dstTy : IntTy) (v : UInt64)
    (h1 : dstTy.bitWidth < srcTy.bitWidth) :
    evalCastV2 .trunc srcTy dstTy (evalCastV2 .trunc innerSrcTy srcTy v) =
    evalCastV2 .trunc innerSrcTy dstTy v := by
  have hSub := mask_subset_of_lt dstTy srcTy h1
  have hSubBV : srcTy.mask.toBitVec &&& dstTy.mask.toBitVec = dstTy.mask.toBitVec := by
    simpa [UInt64.toBitVec_and] using congrArg UInt64.toBitVec hSub
  simp only [evalCastV2, maskVal]
  apply u64_ext
  simp only [UInt64.toBitVec_and, BitVec.and_assoc, hSubBV]

private theorem evalCastV2_bitcast_bitcast (innerSrcTy midTy : IntTy) (v : UInt64)
    (hValid : castOpValid .bitcast innerSrcTy midTy = true)
    (hv : maskVal innerSrcTy v = v) :
    evalCastV2 .bitcast midTy innerSrcTy (evalCastV2 .bitcast innerSrcTy midTy v) = v := by
  have hMask : midTy.mask = innerSrcTy.mask := by
    cases innerSrcTy <;> cases midTy <;> simp [castOpValid, IntTy.bitWidth] at hValid <;> rfl
  simp only [evalCastV2, maskVal, hMask]
  have h2 : (v &&& innerSrcTy.mask) &&& innerSrcTy.mask = v &&& innerSrcTy.mask := by
    apply u64_ext; simp [UInt64.toBitVec_and, BitVec.and_assoc]
  rw [h2]; exact hv

private theorem evalCastV2_zext_zext (innerSrcTy srcTy dstTy : IntTy) (v : UInt64)
    (h1 : innerSrcTy.bitWidth < srcTy.bitWidth) :
    evalCastV2 .zext srcTy dstTy (evalCastV2 .zext innerSrcTy srcTy v) =
    evalCastV2 .zext innerSrcTy dstTy v := by
  have hSub := mask_subset_of_lt innerSrcTy srcTy h1
  have hSubBV : innerSrcTy.mask.toBitVec &&& srcTy.mask.toBitVec = innerSrcTy.mask.toBitVec := by
    rw [BitVec.and_comm]
    simpa [UInt64.toBitVec_and] using congrArg UInt64.toBitVec hSub
  simp only [evalCastV2, maskVal]
  apply u64_ext
  simp only [UInt64.toBitVec_and, BitVec.and_assoc, hSubBV]

private theorem sextToU64_sextToU64 (a b : IntTy) (v : UInt64)
    (hLt : a.bitWidth < b.bitWidth) :
    sextToU64 b (maskVal b (sextToU64 a v)) = sextToU64 a v := by
  have hSub : b.mask &&& a.mask = a.mask := mask_subset_of_lt a b hLt
  have hSignZero : a.mask &&& b.signBit = 0 := by
    cases a <;> cases b <;> simp [IntTy.bitWidth] at hLt <;> rfl
  have hNotMaskSign : (~~~a.mask) &&& b.signBit = b.signBit := by
    cases a <;> cases b <;> simp [IntTy.bitWidth] at hLt <;> rfl
  have hSignNz : b.signBit ≠ 0 := by cases b <;> decide
  have hNotMaskSub : (~~~a.mask) &&& b.mask ||| (~~~b.mask) = ~~~a.mask := by
    cases a <;> cases b <;> simp [IntTy.bitWidth] at hLt <;> rfl
  have hUnfold : ∀ ty w, sextToU64 ty w =
      if (maskVal ty w &&& ty.signBit != 0) = true then maskVal ty w ||| ~~~ty.mask else maskVal ty w := by
    intro ty w; rfl
  rw [hUnfold a v, hUnfold b]
  by_cases hs : (maskVal a v &&& a.signBit != 0) = true
  · simp only [hs, ↓reduceIte]
    have hm : maskVal b (maskVal a v ||| ~~~a.mask) = maskVal a v ||| ((~~~a.mask) &&& b.mask) := by
      unfold maskVal
      apply u64_ext
      have hSubBV : b.mask.toBitVec &&& a.mask.toBitVec = a.mask.toBitVec := by
        simpa [UInt64.toBitVec_and] using congrArg UInt64.toBitVec hSub
      ext i
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_not,
        BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
      have hbi := congrArg (fun bv => bv[i]) hSubBV
      simp only [BitVec.getElem_and] at hbi
      cases hb : b.mask.toBitVec[i] <;> cases ha : a.mask.toBitVec[i] <;> cases hv : v.toBitVec[i] <;> simp [hb, ha] at hbi ⊢
    rw [maskVal_idem, hm]
    have hsb : ((maskVal a v ||| (~~~a.mask &&& b.mask)) &&& b.signBit) = b.signBit := by
      have h1 : maskVal a v &&& b.signBit = 0 := by
        unfold maskVal; apply u64_ext
        have hsz : a.mask.toBitVec &&& b.signBit.toBitVec = 0 := by
          simpa [UInt64.toBitVec_and] using congrArg UInt64.toBitVec hSignZero
        simp only [UInt64.toBitVec_and, BitVec.and_assoc, hsz]
        exact BitVec.and_zero
      have h2 : (~~~a.mask &&& b.mask) &&& b.signBit = b.signBit := by
        have hbm : b.mask &&& b.signBit = b.signBit := by cases b <;> rfl
        apply u64_ext
        have hbmBV : b.mask.toBitVec &&& b.signBit.toBitVec = b.signBit.toBitVec := by
          simpa [UInt64.toBitVec_and] using congrArg UInt64.toBitVec hbm
        have hnmBV : (~~~a.mask).toBitVec &&& b.signBit.toBitVec = b.signBit.toBitVec := by
          simpa [UInt64.toBitVec_and] using congrArg UInt64.toBitVec hNotMaskSign
        simp only [UInt64.toBitVec_and, BitVec.and_assoc, hbmBV, hnmBV]
      apply u64_ext
      have h1BV : (maskVal a v).toBitVec &&& b.signBit.toBitVec = 0 := by
        simpa [UInt64.toBitVec_and] using congrArg UInt64.toBitVec h1
      have h2BV : ((~~~a.mask &&& b.mask).toBitVec) &&& b.signBit.toBitVec = b.signBit.toBitVec := by
        simpa [UInt64.toBitVec_and] using congrArg UInt64.toBitVec h2
      rw [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.and_or_distrib_right, h1BV, h2BV]
      simp
    rw [hsb]
    simp only [bne_iff_ne.mpr hSignNz, ↓reduceIte]
    apply u64_ext
    have hnmBV : ((~~~a.mask &&& b.mask) ||| ~~~b.mask).toBitVec = (~~~a.mask).toBitVec :=
      congrArg UInt64.toBitVec hNotMaskSub
    simp only [UInt64.toBitVec_or, BitVec.or_assoc] at hnmBV ⊢
    rw [hnmBV]
  · have hsF : (maskVal a v &&& a.signBit != 0) = false := Bool.eq_false_iff.mpr hs
    simp only [hsF, Bool.false_eq_true, ↓reduceIte]
    have hm : maskVal b (maskVal a v) = maskVal a v := by
      unfold maskVal; apply u64_ext
      have hSubBV : a.mask.toBitVec &&& b.mask.toBitVec = a.mask.toBitVec := by
        rw [BitVec.and_comm]; simpa [UInt64.toBitVec_and] using congrArg UInt64.toBitVec hSub
      simp only [UInt64.toBitVec_and, BitVec.and_assoc, hSubBV]
    rw [maskVal_idem, hm]
    have hsb : maskVal a v &&& b.signBit = 0 := by
      unfold maskVal; apply u64_ext
      have hsz : a.mask.toBitVec &&& b.signBit.toBitVec = 0 := by
        simpa [UInt64.toBitVec_and] using congrArg UInt64.toBitVec hSignZero
      simp only [UInt64.toBitVec_and, BitVec.and_assoc, hsz]
      exact BitVec.and_zero
    rw [hsb]
    simp

private theorem evalCastV2_sext_sext (innerSrcTy srcTy dstTy : IntTy) (v : UInt64)
    (h1 : innerSrcTy.bitWidth < srcTy.bitWidth) :
    evalCastV2 .sext srcTy dstTy (evalCastV2 .sext innerSrcTy srcTy v) =
    evalCastV2 .sext innerSrcTy dstTy v := by
  simp only [evalCastV2]
  rw [sextToU64_sextToU64 innerSrcTy srcTy v h1]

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
  | .reassocConst rop rty base c =>
      rop.resultTy rty = op.resultTy opTy ∧ rty = opTy ∧
      maskVal rty c = c ∧ base < nodes.length ∧
      (∃ nb, nodes[base]? = some nb ∧ symNodeTy nb = rty) ∧
      (match evalSym nodes params effVals base with
       | some bv => some (evalBinOpV2 rop rty bv c)
       | none => none) = some (evalBinOpV2 op opTy lv rv)
  | .node op' opTy' nl nr =>
      op'.resultTy opTy' = op.resultTy opTy ∧ opTy' = opTy ∧
      nl < nodes.length ∧ nr < nodes.length ∧
      (∃ n, nodes[nl]? = some n ∧ symNodeTy n = opTy) ∧
      (∃ n, nodes[nr]? = some n ∧ symNodeTy n = opTy) ∧
      (match evalSym nodes params effVals nl, evalSym nodes params effVals nr with
       | some a, some b => some (evalBinOpV2 op' opTy' a b)
       | _, _ => none) = some (evalBinOpV2 op opTy lv rv)

private theorem tryReassocRightConst_spec {nodes : List SymNode} {params effVals : List UInt64}
    {op : BinOpV2} {opTy : IntTy} {nl : Nat} {lv rv c2 : UInt64} {plan : SymBinPlan}
    (hWF : ArenaWF nodes)
    (hlLt : nl < nodes.length)
    (hlv : evalSym nodes params effVals nl = some lv)
    (hc2 : c2 = maskVal opTy rv)
    (hParamMask : ∀ (idx : Nat) ty w, params[idx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.param idx ty)) → maskVal ty w = w)
    (hEffMask : ∀ (eidx : Nat) ty w, effVals[eidx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.effectVal eidx ty)) → maskVal ty w = w)
    (hTry : tryReassocRightConst nodes op opTy nl c2 = some plan) :
    SymBinPlanOK nodes params effVals op opTy lv rv plan := by
  unfold tryReassocRightConst at hTry
  cases hnl : nodes[nl]? with
  | none => rw [hnl] at hTry; cases hTry
  | some nd =>
      rw [hnl] at hTry
      cases nd with
      | binary innerOp innerTy x y =>
          dsimp only at hTry
          by_cases hty : (innerTy != opTy) = true
          · rw [hty] at hTry; simp at hTry
          · have htyEq : innerTy = opTy := by
              cases hb : (innerTy != opTy) with
              | true => exact absurd hb hty
              | false => exact bne_eq_false_iff_eq.mp hb
            subst htyEq
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hTry
            cases hyc : arenaGetConst nodes y with
            | none => rw [hyc] at hTry; cases hTry
            | some cy =>
                rcases cy with ⟨cty, raw⟩
                rw [hyc] at hTry; dsimp only at hTry
                rcases hWF nl _ hnl with ⟨hxLt, hyLt, ⟨nx, hnx, htx⟩, ⟨ny, hny, htyn⟩⟩
                have hxLtN : x < nodes.length := Nat.lt_trans hxLt hlLt
                rw [evalSym_binary hWF hnl] at hlv
                have hyv : evalSym nodes params effVals y = some raw := evalSym_const (arenaGetConst_some hyc)
                rw [hyv] at hlv
                cases hxv : evalSym nodes params effVals x with
                | none => rw [hxv] at hlv; cases hlv
                | some xv =>
                    rw [hxv] at hlv; cases hlv
                    have hxMask : maskVal innerTy xv = xv := by
                      have := evalSym_masked hWF (x + 1) x nx xv hnx hParamMask hEffMask hxv
                      rwa [htx] at this
                    have hc1Eq : evalBinOpV2 innerOp innerTy xv (maskVal innerTy raw) = evalBinOpV2 innerOp innerTy xv raw := by
                      cases innerOp <;> simp [evalBinOpV2, maskVal_idem]
                    have hc2Eq : evalBinOpV2 op innerTy (evalBinOpV2 innerOp innerTy xv (maskVal innerTy raw)) c2 =
                        evalBinOpV2 op innerTy (evalBinOpV2 innerOp innerTy xv raw) rv := by
                      rw [hc1Eq, hc2]
                      cases op <;> simp [evalBinOpV2, maskVal_idem]
                    cases op with
                    | add =>
                        cases innerOp with
                        | add =>
                            dsimp only at hTry
                            have hR := evalBinOpV2_add_add_reassoc innerTy xv (maskVal innerTy raw) c2
                            rw [hc2Eq] at hR
                            split at hTry
                            · rename_i hz; cases hTry
                              have hz' : maskVal innerTy (evalBinOpV2 .add innerTy (maskVal innerTy raw) c2) = 0 := beq_iff_eq.mp hz
                              rw [hz', evalBinOpV2_add_zero innerTy xv 0 hxMask (maskVal_zero innerTy)] at hR
                              exact ⟨hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, hR]⟩
                            · cases hTry
                              exact ⟨rfl, rfl, maskVal_idem _ _, hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, hR]⟩
                        | sub =>
                            dsimp only at hTry
                            have hR := evalBinOpV2_sub_add_reassoc innerTy xv (maskVal innerTy raw) c2
                            rw [hc2Eq] at hR
                            split at hTry
                            · rename_i hz; cases hTry
                              have hz' : maskVal innerTy (evalBinOpV2 .sub innerTy c2 (maskVal innerTy raw)) = 0 := beq_iff_eq.mp hz
                              rw [hz', evalBinOpV2_add_zero innerTy xv 0 hxMask (maskVal_zero innerTy)] at hR
                              exact ⟨hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, hR]⟩
                            · cases hTry
                              exact ⟨rfl, rfl, maskVal_idem _ _, hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, hR]⟩
                        | _ => simp at hTry
                    | sub =>
                        cases innerOp with
                        | add =>
                            dsimp only at hTry
                            have hR := evalBinOpV2_add_sub_reassoc innerTy xv (maskVal innerTy raw) c2
                            rw [hc2Eq] at hR
                            split at hTry
                            · rename_i hz; cases hTry
                              have hz' : maskVal innerTy (evalBinOpV2 .sub innerTy (maskVal innerTy raw) c2) = 0 := beq_iff_eq.mp hz
                              rw [hz', evalBinOpV2_add_zero innerTy xv 0 hxMask (maskVal_zero innerTy)] at hR
                              exact ⟨hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, hR]⟩
                            · cases hTry
                              exact ⟨rfl, rfl, maskVal_idem _ _, hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, hR]⟩
                        | sub =>
                            dsimp only at hTry
                            have hR := evalBinOpV2_sub_sub_reassoc innerTy xv (maskVal innerTy raw) c2
                            rw [hc2Eq] at hR
                            split at hTry
                            · rename_i hz; cases hTry
                              have hz' : maskVal innerTy (evalBinOpV2 .add innerTy (maskVal innerTy raw) c2) = 0 := beq_iff_eq.mp hz
                              rw [hz', evalBinOpV2_sub_zero innerTy xv 0 hxMask (maskVal_zero innerTy)] at hR
                              exact ⟨hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, hR]⟩
                            · cases hTry
                              exact ⟨rfl, rfl, maskVal_idem _ _, hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, hR]⟩
                        | _ => simp at hTry
                    | xor =>
                        cases innerOp with
                        | xor =>
                            dsimp only at hTry
                            have hR := evalBinOpV2_xor_xor_reassoc innerTy xv (maskVal innerTy raw) c2
                            rw [hc2Eq] at hR
                            split at hTry
                            · rename_i hz; cases hTry
                              have hz' : maskVal innerTy (evalBinOpV2 .xor innerTy (maskVal innerTy raw) c2) = 0 := beq_iff_eq.mp hz
                              rw [hz', evalBinOpV2_xor_zero innerTy xv 0 hxMask (maskVal_zero innerTy)] at hR
                              exact ⟨hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, hR]⟩
                            · cases hTry
                              exact ⟨rfl, rfl, maskVal_idem _ _, hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, hR]⟩
                        | _ => simp at hTry
                    | and =>
                        cases innerOp with
                        | and =>
                            dsimp only at hTry
                            have hR := evalBinOpV2_and_and_reassoc innerTy xv (maskVal innerTy raw) c2
                            rw [hc2Eq] at hR
                            split at hTry
                            · rename_i hz; cases hTry
                              have hz' : maskVal innerTy (evalBinOpV2 .and innerTy (maskVal innerTy raw) c2) = 0 := beq_iff_eq.mp hz
                              rw [hz', evalBinOpV2_and_zero innerTy xv 0 (maskVal_zero innerTy)] at hR
                              exact ⟨maskVal_zero innerTy, rfl, hR.symm⟩
                            · split at hTry
                              · rename_i hm; cases hTry
                                have hm' : maskVal innerTy (evalBinOpV2 .and innerTy (maskVal innerTy raw) c2) = innerTy.mask := beq_iff_eq.mp hm
                                rw [hm', evalBinOpV2_and_mask innerTy xv innerTy.mask hxMask (maskVal_mask innerTy)] at hR
                                exact ⟨hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, hR]⟩
                              · cases hTry
                                exact ⟨rfl, rfl, maskVal_idem _ _, hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, hR]⟩
                        | _ => simp at hTry
                    | or =>
                        cases innerOp with
                        | or =>
                            dsimp only at hTry
                            have hR := evalBinOpV2_or_or_reassoc innerTy xv (maskVal innerTy raw) c2
                            rw [hc2Eq] at hR
                            split at hTry
                            · rename_i hz; cases hTry
                              have hz' : maskVal innerTy (evalBinOpV2 .or innerTy (maskVal innerTy raw) c2) = 0 := beq_iff_eq.mp hz
                              rw [hz', evalBinOpV2_or_zero innerTy xv 0 hxMask (maskVal_zero innerTy)] at hR
                              exact ⟨hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, hR]⟩
                            · split at hTry
                              · rename_i hm; cases hTry
                                have hm' : maskVal innerTy (evalBinOpV2 .or innerTy (maskVal innerTy raw) c2) = innerTy.mask := beq_iff_eq.mp hm
                                rw [hm', evalBinOpV2_or_mask innerTy xv innerTy.mask (maskVal_mask innerTy)] at hR
                                exact ⟨maskVal_mask innerTy, rfl, hR.symm⟩
                              · cases hTry
                                exact ⟨rfl, rfl, maskVal_idem _ _, hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, hR]⟩
                        | _ => simp at hTry
                    | _ => simp at hTry
      | _ => simp at hTry

private theorem tryVarCancelLeft_spec {nodes : List SymNode} {params effVals : List UInt64}
    {op : BinOpV2} {opTy : IntTy} {nl nr : Nat} {lv rv : UInt64} {plan : SymBinPlan}
    (hWF : ArenaWF nodes)
    (hlLt : nl < nodes.length)
    (hlTy : ∃ n, nodes[nl]? = some n ∧ symNodeTy n = opTy)
    (hlv : evalSym nodes params effVals nl = some lv)
    (hrv : evalSym nodes params effVals nr = some rv)
    (hParamMask : ∀ (idx : Nat) ty w, params[idx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.param idx ty)) → maskVal ty w = w)
    (hEffMask : ∀ (eidx : Nat) ty w, effVals[eidx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.effectVal eidx ty)) → maskVal ty w = w)
    (hTry : tryVarCancelLeft nodes op opTy nl nr = some plan) :
    SymBinPlanOK nodes params effVals op opTy lv rv plan := by
  unfold tryVarCancelLeft at hTry
  cases hnl : nodes[nl]? with
  | none => rw [hnl] at hTry; cases hTry
  | some nd =>
      rw [hnl] at hTry
      cases nd with
      | binary iop ity x y =>
          dsimp only at hTry
          by_cases hty : (ity != opTy) = true
          · rw [hty] at hTry; simp at hTry
          · have htyEq : ity = opTy := by
              cases hb : (ity != opTy) with
              | true => exact absurd hb hty
              | false => exact bne_eq_false_iff_eq.mp hb
            subst htyEq
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hTry
            rcases hWF nl _ hnl with ⟨hxLt, hyLt, ⟨nx, hnx, htx⟩, ⟨ny, hny, htyn⟩⟩
            have hxLtN : x < nodes.length := Nat.lt_trans hxLt hlLt
            have hyLtN : y < nodes.length := Nat.lt_trans hyLt hlLt
            rw [evalSym_binary hWF hnl] at hlv
            cases hxv : evalSym nodes params effVals x with
            | none => rw [hxv] at hlv; cases hlv
            | some xv =>
                cases hyv : evalSym nodes params effVals y with
                | none => rw [hxv, hyv] at hlv; cases hlv
                | some yv =>
                    rw [hxv, hyv] at hlv; cases hlv
                    have hxMask : maskVal ity xv = xv := by
                      have := evalSym_masked hWF (x + 1) x nx xv hnx hParamMask hEffMask hxv; rwa [htx] at this
                    have hyMask : maskVal ity yv = yv := by
                      have := evalSym_masked hWF (y + 1) y ny yv hny hParamMask hEffMask hyv; rwa [htyn] at this
                    cases op with
                    | sub =>
                        cases iop with
                        | add =>
                            dsimp only at hTry; split at hTry
                            · rename_i heq; cases hTry
                              have hnr : nr = y := beq_iff_eq.mp heq; subst hnr
                              have hEq : rv = yv := Option.some.inj (hrv.symm.trans hyv); subst hEq
                              exact ⟨hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, evalBinOpV2_add_sub_cancel_r ity xv rv hxMask]⟩
                            · split at hTry
                              · rename_i heq; cases hTry
                                have hnr : nr = x := beq_iff_eq.mp heq; subst hnr
                                have hEq : rv = xv := Option.some.inj (hrv.symm.trans hxv); subst hEq
                                exact ⟨hyLtN, ⟨ny, hny, htyn⟩, by rw [hyv, evalBinOpV2_add_sub_cancel_l ity rv yv hyMask]⟩
                              · cases hTry
                        | _ => simp at hTry
                    | add =>
                        cases iop with
                        | sub =>
                            dsimp only at hTry; split at hTry
                            · rename_i heq; cases hTry
                              have hnr : nr = y := beq_iff_eq.mp heq; subst hnr
                              have hEq : rv = yv := Option.some.inj (hrv.symm.trans hyv); subst hEq
                              exact ⟨hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, evalBinOpV2_sub_add_cancel_r ity xv rv hxMask]⟩
                            · cases hTry
                        | _ => simp at hTry
                    | xor =>
                        cases iop with
                        | xor =>
                            dsimp only at hTry; split at hTry
                            · rename_i heq; cases hTry
                              have hnr : nr = y := beq_iff_eq.mp heq; subst hnr
                              have hEq : rv = yv := Option.some.inj (hrv.symm.trans hyv); subst hEq
                              exact ⟨hxLtN, ⟨nx, hnx, htx⟩, by rw [hxv, evalBinOpV2_xor_xor_cancel_r ity xv rv hxMask]⟩
                            · split at hTry
                              · rename_i heq; cases hTry
                                have hnr : nr = x := beq_iff_eq.mp heq; subst hnr
                                have hEq : rv = xv := Option.some.inj (hrv.symm.trans hxv); subst hEq
                                exact ⟨hyLtN, ⟨ny, hny, htyn⟩, by rw [hyv, evalBinOpV2_xor_xor_cancel_l ity rv yv hyMask]⟩
                              · cases hTry
                        | _ => simp at hTry
                    | and =>
                        cases iop with
                        | and =>
                            dsimp only at hTry; split at hTry
                            · rename_i hor; cases hTry
                              simp only [Bool.or_eq_true, beq_iff_eq] at hor
                              rcases hor with rfl | rfl
                              · rw [hyv] at hrv; cases hrv
                                exact ⟨hlLt, hlTy, by rw [evalSym_binary hWF hnl, hxv, hyv, evalBinOpV2_and_and_absorb_r]⟩
                              · rw [hxv] at hrv; cases hrv
                                exact ⟨hlLt, hlTy, by rw [evalSym_binary hWF hnl, hxv, hyv, evalBinOpV2_and_and_absorb_l]⟩
                            · cases hTry
                        | _ => simp at hTry
                    | or =>
                        cases iop with
                        | or =>
                            dsimp only at hTry; split at hTry
                            · rename_i hor; cases hTry
                              simp only [Bool.or_eq_true, beq_iff_eq] at hor
                              rcases hor with rfl | rfl
                              · rw [hyv] at hrv; cases hrv
                                exact ⟨hlLt, hlTy, by rw [evalSym_binary hWF hnl, hxv, hyv, evalBinOpV2_or_or_absorb_r]⟩
                              · rw [hxv] at hrv; cases hrv
                                exact ⟨hlLt, hlTy, by rw [evalSym_binary hWF hnl, hxv, hyv, evalBinOpV2_or_or_absorb_l]⟩
                            · cases hTry
                        | _ => simp at hTry
                    | _ => simp at hTry
      | _ => simp at hTry

private theorem tryVarCancelRight_spec {nodes : List SymNode} {params effVals : List UInt64}
    {op : BinOpV2} {opTy : IntTy} {nl nr : Nat} {lv rv : UInt64} {plan : SymBinPlan}
    (hWF : ArenaWF nodes)
    (hrLt : nr < nodes.length)
    (hrTy : ∃ n, nodes[nr]? = some n ∧ symNodeTy n = opTy)
    (hlv : evalSym nodes params effVals nl = some lv)
    (hrv : evalSym nodes params effVals nr = some rv)
    (hParamMask : ∀ (idx : Nat) ty w, params[idx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.param idx ty)) → maskVal ty w = w)
    (hEffMask : ∀ (eidx : Nat) ty w, effVals[eidx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.effectVal eidx ty)) → maskVal ty w = w)
    (hTry : tryVarCancelRight nodes op opTy nl nr = some plan) :
    SymBinPlanOK nodes params effVals op opTy lv rv plan := by
  unfold tryVarCancelRight at hTry
  cases hnr : nodes[nr]? with
  | none => rw [hnr] at hTry; cases hTry
  | some nd =>
      rw [hnr] at hTry
      cases nd with
      | binary iop ity x y =>
          dsimp only at hTry
          by_cases hty : (ity != opTy) = true
          · rw [hty] at hTry; simp at hTry
          · have htyEq : ity = opTy := by
              cases hb : (ity != opTy) with
              | true => exact absurd hb hty
              | false => exact bne_eq_false_iff_eq.mp hb
            subst htyEq
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hTry
            rcases hWF nr _ hnr with ⟨hxLt, hyLt, ⟨nx, hnx, htx⟩, ⟨ny, hny, htyn⟩⟩
            have hxLtN : x < nodes.length := Nat.lt_trans hxLt hrLt
            have hyLtN : y < nodes.length := Nat.lt_trans hyLt hrLt
            rw [evalSym_binary hWF hnr] at hrv
            cases hxv : evalSym nodes params effVals x with
            | none => rw [hxv] at hrv; cases hrv
            | some xv =>
                cases hyv : evalSym nodes params effVals y with
                | none => rw [hxv, hyv] at hrv; cases hrv
                | some yv =>
                    rw [hxv, hyv] at hrv; cases hrv
                    have hxMask : maskVal ity xv = xv := by
                      have := evalSym_masked hWF (x + 1) x nx xv hnx hParamMask hEffMask hxv; rwa [htx] at this
                    have hyMask : maskVal ity yv = yv := by
                      have := evalSym_masked hWF (y + 1) y ny yv hny hParamMask hEffMask hyv; rwa [htyn] at this
                    cases op with
                    | add =>
                        cases iop with
                        | sub =>
                            dsimp only at hTry; split at hTry
                            · rename_i heq; cases hTry
                              have hnl : nl = y := beq_iff_eq.mp heq; subst hnl
                              have hEq : lv = yv := Option.some.inj (hlv.symm.trans hyv); subst hEq
                              exact ⟨hxLtN, ⟨nx, hnx, htx⟩, by
                                rw [hxv, evalBinOpV2_comm .add ity lv _ rfl, evalBinOpV2_sub_add_cancel_r ity xv lv hxMask]⟩
                            · cases hTry
                        | _ => simp at hTry
                    | xor =>
                        cases iop with
                        | xor =>
                            dsimp only at hTry; split at hTry
                            · rename_i heq; cases hTry
                              have hnl : nl = y := beq_iff_eq.mp heq; subst hnl
                              have hEq : lv = yv := Option.some.inj (hlv.symm.trans hyv); subst hEq
                              exact ⟨hxLtN, ⟨nx, hnx, htx⟩, by
                                rw [hxv, evalBinOpV2_comm .xor ity lv _ rfl, evalBinOpV2_xor_xor_cancel_r ity xv lv hxMask]⟩
                            · split at hTry
                              · rename_i heq; cases hTry
                                have hnl : nl = x := beq_iff_eq.mp heq; subst hnl
                                have hEq : lv = xv := Option.some.inj (hlv.symm.trans hxv); subst hEq
                                exact ⟨hyLtN, ⟨ny, hny, htyn⟩, by
                                  rw [hyv, evalBinOpV2_comm .xor ity lv _ rfl, evalBinOpV2_xor_xor_cancel_l ity lv yv hyMask]⟩
                              · cases hTry
                        | _ => simp at hTry
                    | and =>
                        cases iop with
                        | and =>
                            dsimp only at hTry; split at hTry
                            · rename_i hor; cases hTry
                              simp only [Bool.or_eq_true, beq_iff_eq] at hor
                              rcases hor with rfl | rfl
                              · have hEq : lv = yv := Option.some.inj (hlv.symm.trans hyv); subst hEq
                                exact ⟨hrLt, hrTy, by
                                  rw [evalSym_binary hWF hnr, hxv, hyv, evalBinOpV2_comm .and ity lv _ rfl, evalBinOpV2_and_and_absorb_r]⟩
                              · have hEq : lv = xv := Option.some.inj (hlv.symm.trans hxv); subst hEq
                                exact ⟨hrLt, hrTy, by
                                  rw [evalSym_binary hWF hnr, hxv, hyv, evalBinOpV2_comm .and ity lv _ rfl, evalBinOpV2_and_and_absorb_l]⟩
                            · cases hTry
                        | _ => simp at hTry
                    | or =>
                        cases iop with
                        | or =>
                            dsimp only at hTry; split at hTry
                            · rename_i hor; cases hTry
                              simp only [Bool.or_eq_true, beq_iff_eq] at hor
                              rcases hor with rfl | rfl
                              · have hEq : lv = yv := Option.some.inj (hlv.symm.trans hyv); subst hEq
                                exact ⟨hrLt, hrTy, by
                                  rw [evalSym_binary hWF hnr, hxv, hyv, evalBinOpV2_comm .or ity lv _ rfl, evalBinOpV2_or_or_absorb_r]⟩
                              · have hEq : lv = xv := Option.some.inj (hlv.symm.trans hxv); subst hEq
                                exact ⟨hrLt, hrTy, by
                                  rw [evalSym_binary hWF hnr, hxv, hyv, evalBinOpV2_comm .or ity lv _ rfl, evalBinOpV2_or_or_absorb_l]⟩
                            · cases hTry
                        | _ => simp at hTry
                    | _ => simp at hTry
      | _ => simp at hTry

private theorem planSymBinaryAfterComm_spec {nodes : List SymNode} {params effVals : List UInt64}
    {op : BinOpV2} {opTy : IntTy} {nl nr : Nat} {lv rv : UInt64}
    (hWF : ArenaWF nodes)
    (hlLt : nl < nodes.length) (hrLt : nr < nodes.length)
    (hlTy : ∃ n, nodes[nl]? = some n ∧ symNodeTy n = opTy)
    (hrTy : ∃ n, nodes[nr]? = some n ∧ symNodeTy n = opTy)
    (hlv : evalSym nodes params effVals nl = some lv)
    (hrv : evalSym nodes params effVals nr = some rv)
    (hlMask : maskVal opTy lv = lv)
    (hParamMask : ∀ (idx : Nat) ty w, params[idx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.param idx ty)) → maskVal ty w = w)
    (hEffMask : ∀ (eidx : Nat) ty w, effVals[eidx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.effectVal eidx ty)) → maskVal ty w = w) :
    SymBinPlanOK nodes params effVals op opTy lv rv
      (planSymBinaryAfterComm nodes op opTy nl nr (arenaGetConst nodes nl) (arenaGetConst nodes nr)) := by
  have hNode : SymBinPlanOK nodes params effVals op opTy lv rv (.node op opTy nl nr) :=
    ⟨rfl, rfl, hlLt, hrLt, hlTy, hrTy, by rw [hlv, hrv]⟩
  have hExistL : op.resultTy opTy = opTy → lv = evalBinOpV2 op opTy lv rv →
      SymBinPlanOK nodes params effVals op opTy lv rv (.existing nl) := by
    intro hTy hEq; rcases hlTy with ⟨n, hn, ht⟩
    exact ⟨hlLt, ⟨n, hn, by rw [ht, hTy]⟩, by rw [hlv, ← hEq]⟩
  have hVarCancel : ∀ (p' : SymBinPlan),
      (match tryVarCancel nodes op opTy nl nr with | some p => p | none => .node op opTy nl nr) = p' →
      SymBinPlanOK nodes params effVals op opTy lv rv p' := by
    intro p' hp'
    cases hvc : tryVarCancel nodes op opTy nl nr with
    | none => rw [hvc] at hp'; subst hp'; exact hNode
    | some vp =>
        rw [hvc] at hp'; subst hp'
        unfold tryVarCancel at hvc
        cases hvl : tryVarCancelLeft nodes op opTy nl nr with
        | some lp' => rw [hvl] at hvc; cases hvc; exact tryVarCancelLeft_spec hWF hlLt hlTy hlv hrv hParamMask hEffMask hvl
        | none => rw [hvl] at hvc; exact tryVarCancelRight_spec hWF hrLt hrTy hlv hrv hParamMask hEffMask hvc
  have hFallback : ∀ (p : SymBinPlan),
      (match (match arenaGetConst nodes nl with
              | some (_, cRaw) =>
                  if maskVal opTy cRaw == 0 then
                    match (generalizing := false) op with | .shl | .shrU | .shrS => some (.const opTy 0) | _ => none
                  else none
              | none => none) with
       | some p => p
       | none => match tryVarCancel nodes op opTy nl nr with | some p => p | none => .node op opTy nl nr) = p →
      SymBinPlanOK nodes params effVals op opTy lv rv p := by
    intro p hp
    cases hlc : arenaGetConst nodes nl with
    | some lp =>
        rcases lp with ⟨lty, cRaw⟩
        have hva : lv = cRaw := by rw [evalSym_const (arenaGetConst_some hlc)] at hlv; cases hlv; rfl
        rw [hlc] at hp; dsimp only at hp
        by_cases hz : (maskVal opTy cRaw == 0) = true
        · rw [hz] at hp; simp only [↓reduceIte] at hp
          have hma : maskVal opTy lv = 0 := by rw [hva]; exact beq_iff_eq.mp hz
          cases op with
          | shl => cases hp; exact ⟨maskVal_zero opTy, rfl, by rw [evalBinOpV2_zero_shl opTy lv rv hma]⟩
          | shrU => cases hp; exact ⟨maskVal_zero opTy, rfl, by rw [evalBinOpV2_zero_shrU opTy lv rv hma]⟩
          | shrS => cases hp; exact ⟨maskVal_zero opTy, rfl, by rw [evalBinOpV2_zero_shrS opTy lv rv hma]⟩
          | _ => exact hVarCancel p hp
        · have hzF : (maskVal opTy cRaw == 0) = false := Bool.eq_false_iff.mpr hz
          rw [hzF] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
          exact hVarCancel p hp
    | none =>
        rw [hlc] at hp; dsimp only at hp
        exact hVarCancel p hp
  unfold planSymBinaryAfterComm
  cases hrc : arenaGetConst nodes nr with
  | none =>
      dsimp only
      exact hFallback _ rfl
  | some rp =>
      rcases rp with ⟨rty, cRaw⟩
      have hvb : rv = cRaw := by rw [evalSym_const (arenaGetConst_some hrc)] at hrv; cases hrv; rfl
      dsimp only
      have hIdOrReassoc : ∀ (idRes : Option SymBinPlan),
          (∀ p, idRes = some p → SymBinPlanOK nodes params effVals op opTy lv rv p) →
          SymBinPlanOK nodes params effVals op opTy lv rv
            (match (match idRes with | some p => some p | none => tryReassocRightConst nodes op opTy nl (maskVal opTy cRaw)) with
             | some p => p
             | none =>
                 match (match arenaGetConst nodes nl with
                        | some (_, cRaw) =>
                            if maskVal opTy cRaw == 0 then
                              match (generalizing := false) op with | .shl | .shrU | .shrS => some (.const opTy 0) | _ => none
                            else none
                        | none => none) with
                 | some p => p
                 | none => match tryVarCancel nodes op opTy nl nr with | some p => p | none => .node op opTy nl nr) := by
        intro idRes hId
        cases idRes with
        | some p => exact hId p rfl
        | none =>
            cases hre : tryReassocRightConst nodes op opTy nl (maskVal opTy cRaw) with
            | some p => exact tryReassocRightConst_spec hWF hlLt hlv (by rw [hvb]) hParamMask hEffMask hre
            | none => exact hFallback _ rfl
      apply hIdOrReassoc
      intro p hp
      cases op with
      | add =>
          dsimp only at hp; split at hp
          · rename_i hc0; cases hp; exact hExistL rfl (evalBinOpV2_add_zero opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hc0)).symm
          · cases hp
      | sub =>
          dsimp only at hp; split at hp
          · rename_i hc0; cases hp; exact hExistL rfl (evalBinOpV2_sub_zero opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hc0)).symm
          · cases hp
      | xor =>
          dsimp only at hp; split at hp
          · rename_i hc0; cases hp; exact hExistL rfl (evalBinOpV2_xor_zero opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hc0)).symm
          · cases hp
      | or =>
          dsimp only at hp; split at hp
          · rename_i hc0; cases hp; exact hExistL rfl (evalBinOpV2_or_zero opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hc0)).symm
          · split at hp
            · rename_i hcm; cases hp; exact ⟨maskVal_mask opTy, rfl, (evalBinOpV2_or_mask opTy lv rv (by rw [hvb]; exact beq_iff_eq.mp hcm)).symm⟩
            · cases hp
      | and =>
          dsimp only at hp; split at hp
          · rename_i hc0; cases hp; exact ⟨maskVal_zero opTy, rfl, (evalBinOpV2_and_zero opTy lv rv (by rw [hvb]; exact beq_iff_eq.mp hc0)).symm⟩
          · split at hp
            · rename_i hcm; cases hp; exact hExistL rfl (evalBinOpV2_and_mask opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hcm)).symm
            · cases hp
      | shl =>
          dsimp only at hp; split at hp
          · rename_i hsh0; cases hp; exact hExistL rfl (evalBinOpV2_shl_zero_shift opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hsh0)).symm
          · cases hp
      | shrU =>
          dsimp only at hp; split at hp
          · rename_i hsh0; cases hp; exact hExistL rfl (evalBinOpV2_shrU_zero_shift opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hsh0)).symm
          · cases hp
      | shrS =>
          dsimp only at hp; split at hp
          · rename_i hsh0; cases hp; exact hExistL rfl (evalBinOpV2_shrS_zero_shift opTy lv rv hlMask (by rw [hvb]; exact beq_iff_eq.mp hsh0)).symm
          · cases hp
      | eq | ne | ltU | leU | gtU | geU | ltS | leS | gtS | geS => cases hp

private theorem SymBinPlanOK_of_eq {nodes : List SymNode} {params effVals : List UInt64}
    {op1 op2 : BinOpV2} {opTy : IntTy} {lv1 rv1 lv2 rv2 : UInt64} {p : SymBinPlan}
    (hResTy : op1.resultTy opTy = op2.resultTy opTy)
    (hEval : evalBinOpV2 op1 opTy lv1 rv1 = evalBinOpV2 op2 opTy lv2 rv2)
    (h : SymBinPlanOK nodes params effVals op1 opTy lv1 rv1 p) :
    SymBinPlanOK nodes params effVals op2 opTy lv2 rv2 p := by
  cases p with
  | existing id =>
      rcases h with ⟨hlt, ⟨nd, hnd, ht⟩, hev⟩
      exact ⟨hlt, ⟨nd, hnd, by rw [ht, hResTy]⟩, by rw [hev, hEval]⟩
  | const ty val =>
      rcases h with ⟨hm, ht, hv⟩
      exact ⟨hm, by rw [ht, hResTy], by rw [hv, hEval]⟩
  | reassocConst rop rty base c =>
      rcases h with ⟨hrt, hrty, hm, hlt, hnb, hev⟩
      exact ⟨by rw [hrt, hResTy], hrty, hm, hlt, hnb, by rw [hev, hEval]⟩
  | node op' opTy' nl nr =>
      rcases h with ⟨hrt, hrty, hl, hr, htl, htr, hev⟩
      exact ⟨by rw [hrt, hResTy], hrty, hl, hr, htl, htr, by rw [hev, hEval]⟩

private theorem planSymBinary_spec {nodes : List SymNode} {params effVals : List UInt64}
    {rawOp : BinOpV2} {opTy : IntTy} {rawLhs rawRhs : Nat} {lv rv : UInt64}
    (hWF : ArenaWF nodes)
    (hlLt : rawLhs < nodes.length) (hrLt : rawRhs < nodes.length)
    (hlTy : ∃ nl, nodes[rawLhs]? = some nl ∧ symNodeTy nl = opTy)
    (hrTy : ∃ nr, nodes[rawRhs]? = some nr ∧ symNodeTy nr = opTy)
    (hlv : evalSym nodes params effVals rawLhs = some lv)
    (hrv : evalSym nodes params effVals rawRhs = some rv)
    (hlMask : maskVal opTy lv = lv) (hrMask : maskVal opTy rv = rv)
    (hParamMask : ∀ (idx : Nat) ty w, params[idx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.param idx ty)) → maskVal ty w = w)
    (hEffMask : ∀ (eidx : Nat) ty w, effVals[eidx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.effectVal eidx ty)) → maskVal ty w = w) :
    SymBinPlanOK nodes params effVals rawOp opTy lv rv (planSymBinary nodes rawOp opTy rawLhs rawRhs) := by
  have hStep : ∀ (op : BinOpV2) (lhs rhs : Nat) (a b : UInt64),
      op.resultTy opTy = rawOp.resultTy opTy →
      evalBinOpV2 op opTy a b = evalBinOpV2 rawOp opTy lv rv →
      lhs < nodes.length → rhs < nodes.length →
      (∃ nl, nodes[lhs]? = some nl ∧ symNodeTy nl = opTy) →
      (∃ nr, nodes[rhs]? = some nr ∧ symNodeTy nr = opTy) →
      evalSym nodes params effVals lhs = some a →
      evalSym nodes params effVals rhs = some b →
      maskVal opTy a = a → maskVal opTy b = b →
      SymBinPlanOK nodes params effVals rawOp opTy lv rv
        (let lc := arenaGetConst nodes lhs
         let rc := arenaGetConst nodes rhs
         let resTy := op.resultTy opTy
         match lc, rc with
         | some (_, va), some (_, vb) => .const resTy (maskVal resTy (evalBinOpV2 op opTy va vb))
         | _, _ =>
             if lhs == rhs then
               match op with
               | .sub | .xor => .const opTy 0
               | .and | .or => .existing lhs
               | .eq | .leU | .geU | .leS | .geS => .const .u32 1
               | .ne | .ltU | .gtU | .ltS | .gtS => .const .u32 0
               | _ =>
                   if shouldSwapComm op lc.isSome rc.isSome lhs rhs then
                     planSymBinaryAfterComm nodes op opTy rhs lhs rc lc
                   else
                     planSymBinaryAfterComm nodes op opTy lhs rhs lc rc
             else
               if shouldSwapComm op lc.isSome rc.isSome lhs rhs then
                 planSymBinaryAfterComm nodes op opTy rhs lhs rc lc
               else
                 planSymBinaryAfterComm nodes op opTy lhs rhs lc rc) := by
    intro op lhs rhs a b hRT hEv hLLt hRLt hLT hRTy hLa hRb hAM hBM
    apply SymBinPlanOK_of_eq hRT hEv
    have hAfter : SymBinPlanOK nodes params effVals op opTy a b
        (if shouldSwapComm op (arenaGetConst nodes lhs).isSome (arenaGetConst nodes rhs).isSome lhs rhs then
          planSymBinaryAfterComm nodes op opTy rhs lhs (arenaGetConst nodes rhs) (arenaGetConst nodes lhs)
        else
          planSymBinaryAfterComm nodes op opTy lhs rhs (arenaGetConst nodes lhs) (arenaGetConst nodes rhs)) := by
      by_cases hsw : shouldSwapComm op (arenaGetConst nodes lhs).isSome (arenaGetConst nodes rhs).isSome lhs rhs = true
      · simp only [hsw, ↓reduceIte]
        have hcomm : isCommBinOp op = true := by
          unfold shouldSwapComm at hsw
          cases hc : isCommBinOp op <;> simp [hc] at hsw ⊢
        apply SymBinPlanOK_of_eq rfl (evalBinOpV2_comm op opTy b a hcomm)
        exact planSymBinaryAfterComm_spec hWF hRLt hLLt hRTy hLT hRb hLa hBM hParamMask hEffMask
      · simp only [hsw, Bool.false_eq_true, ↓reduceIte]
        exact planSymBinaryAfterComm_spec hWF hLLt hRLt hLT hRTy hLa hRb hAM hParamMask hEffMask
    dsimp only
    cases hlc : arenaGetConst nodes lhs with
    | some p =>
        cases hrc : arenaGetConst nodes rhs with
        | some q =>
            rcases p with ⟨_, va⟩; rcases q with ⟨_, vb⟩
            have hva : a = va := by rw [evalSym_const (arenaGetConst_some hlc)] at hLa; cases hLa; rfl
            have hvb : b = vb := by rw [evalSym_const (arenaGetConst_some hrc)] at hRb; cases hRb; rfl
            exact ⟨maskVal_idem _ _, rfl, by rw [evalBinOpV2_masked, hva, hvb]⟩
        | none =>
            by_cases hlrB : (lhs == rhs) = true
            · have hlr : lhs = rhs := beq_iff_eq.mp hlrB; subst hlr; rw [hlc] at hrc; cases hrc
            · simp only [Bool.eq_false_iff.mpr hlrB, Bool.false_eq_true, ↓reduceIte]
              simpa [hlc, hrc] using hAfter
    | none =>
        by_cases hlrB : (lhs == rhs) = true
        · simp only [hlrB, ↓reduceIte]
          have hlr : lhs = rhs := beq_iff_eq.mp hlrB; subst hlr
          have hab : a = b := by rw [hLa] at hRb; cases hRb; rfl
          subst hab
          have hEL : op.resultTy opTy = opTy → a = evalBinOpV2 op opTy a a →
              SymBinPlanOK nodes params effVals op opTy a a (.existing lhs) := by
            intro hT hE; rcases hLT with ⟨nl, hnl, htl⟩
            exact ⟨hLLt, ⟨nl, hnl, by rw [htl, hT]⟩, by rw [hLa, ← hE]⟩
          cases op with
          | sub => exact ⟨maskVal_zero opTy, rfl, (evalBinOpV2_self_sub opTy a).symm⟩
          | xor => exact ⟨maskVal_zero opTy, rfl, (evalBinOpV2_self_xor opTy a).symm⟩
          | and => exact hEL rfl (evalBinOpV2_self_and opTy a hAM).symm
          | or => exact hEL rfl (evalBinOpV2_self_or opTy a hAM).symm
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
          | add | shl | shrU | shrS => simpa [hlc] using hAfter
        · simp only [Bool.eq_false_iff.mpr hlrB, Bool.false_eq_true, ↓reduceIte]
          simpa [hlc] using hAfter
  unfold planSymBinary canonicalizeCmpOp
  cases rawOp <;> dsimp only
  all_goals first
    | exact hStep _ rawLhs rawRhs lv rv rfl rfl hlLt hrLt hlTy hrTy hlv hrv hlMask hrMask
    | exact hStep _ rawRhs rawLhs rv lv rfl rfl hrLt hlLt hrTy hlTy hrv hlv hrMask hlMask

private theorem mkSymBinary_spec {nodes : List SymNode} {params effVals : List UInt64}
    {op : BinOpV2} {opTy : IntTy} {lhs rhs : Nat} {lv rv : UInt64}
    (hWF : ArenaWF nodes)
    (hlLt : lhs < nodes.length) (hrLt : rhs < nodes.length)
    (hlTy : ∃ nl, nodes[lhs]? = some nl ∧ symNodeTy nl = opTy)
    (hrTy : ∃ nr, nodes[rhs]? = some nr ∧ symNodeTy nr = opTy)
    (hlv : evalSym nodes params effVals lhs = some lv)
    (hrv : evalSym nodes params effVals rhs = some rv)
    (hlMask : maskVal opTy lv = lv) (hrMask : maskVal opTy rv = rv)
    (hParamMask : ∀ (idx : Nat) ty w, params[idx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.param idx ty)) → maskVal ty w = w)
    (hEffMask : ∀ (eidx : Nat) ty w, effVals[eidx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.effectVal eidx ty)) → maskVal ty w = w) :
    let res := mkSymBinary nodes op opTy lhs rhs
    ArenaExt nodes res.1 ∧ ArenaWF res.1 ∧ res.2 < res.1.length ∧
    (∃ nd, res.1[res.2]? = some nd ∧ symNodeTy nd = op.resultTy opTy) ∧
    evalSym res.1 params effVals res.2 = some (evalBinOpV2 op opTy lv rv) := by
  have hP := planSymBinary_spec (rawOp := op) (opTy := opTy) hWF hlLt hrLt hlTy hrTy hlv hrv hlMask hrMask hParamMask hEffMask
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
  | reassocConst rop rty base c =>
      rw [hp] at hP
      rcases hP with ⟨hResTy, hrty, hMask, hBaseLt, ⟨nb, hnb, htb⟩, hEv⟩
      subst hrty
      rcases arenaIntern_spec hWF (node := .const rty c) hMask with ⟨hExt1, hWF1, hCLt, hCGet⟩
      let nodes1 := (arenaIntern nodes (.const rty c)).1
      let cid := (arenaIntern nodes (.const rty c)).2
      have hBaseLt1 : base < nodes1.length := Nat.lt_of_lt_of_le hBaseLt hExt1.1
      have hnb1 : nodes1[base]? = some nb := by rw [hExt1.2 base hBaseLt]; exact hnb
      rcases arenaIntern_spec hWF1 (node := .binary rop rty base cid)
        ⟨hBaseLt1, hCLt, ⟨nb, hnb1, htb⟩, ⟨.const rty c, hCGet, rfl⟩⟩ with ⟨hExt2, hWF2, hBLt, hBGet⟩
      refine ⟨ArenaExt.trans hExt1 hExt2, hWF2, hBLt, ⟨.binary rop rty base cid, hBGet, hResTy⟩, ?_⟩
      rw [evalSym_binary hWF2 hBGet, evalSym_ext hWF1 hExt2 hBaseLt1, evalSym_ext hWF hExt1 hBaseLt,
          evalSym_ext hWF1 hExt2 hCLt, evalSym_const hCGet]
      cases hbe : evalSym nodes params effVals base <;> simp [hbe] at hEv ⊢; exact hEv
  | node op' opTy' nl nr =>
      rw [hp] at hP
      rcases hP with ⟨hResTy, hTyEq, hnl, hnr, htnl, htnr, hEv⟩
      subst hTyEq
      rcases arenaIntern_spec hWF (node := .binary op' opTy' nl nr) ⟨hnl, hnr, htnl, htnr⟩ with ⟨hExt, hWF', hLt, hGet⟩
      refine ⟨hExt, hWF', hLt, ⟨.binary op' opTy' nl nr, hGet, hResTy⟩, ?_⟩
      rw [evalSym_binary hWF' hGet, evalSym_ext hWF hExt hnl, evalSym_ext hWF hExt hnr]
      exact hEv

private def SymCastPlanOK (nodes : List SymNode) (params effVals : List UInt64)
    (op : CastOp) (srcTy dstTy : IntTy) (sv : UInt64) : SymCastPlan → Prop
  | .existing id =>
      id < nodes.length ∧
      (∃ nd, nodes[id]? = some nd ∧ symNodeTy nd = dstTy) ∧
      evalSym nodes params effVals id = some (evalCastV2 op srcTy dstTy sv)
  | .const ty val =>
      maskVal ty val = val ∧ ty = dstTy ∧ val = evalCastV2 op srcTy dstTy sv
  | .node cop sty dty s =>
      dty = dstTy ∧ castOpValid cop sty dty = true ∧
      s < nodes.length ∧
      (∃ ns, nodes[s]? = some ns ∧ symNodeTy ns = sty) ∧
      (match evalSym nodes params effVals s with
       | some v => some (evalCastV2 cop sty dty v)
       | none => none) = some (evalCastV2 op srcTy dstTy sv)

private theorem planSymCast_spec {nodes : List SymNode} {params effVals : List UInt64}
    {op : CastOp} {srcTy dstTy : IntTy} {src : Nat} {sv : UInt64}
    (hWF : ArenaWF nodes)
    (hValid : castOpValid op srcTy dstTy = true)
    (hsLt : src < nodes.length)
    (hsTy : ∃ ns, nodes[src]? = some ns ∧ symNodeTy ns = srcTy)
    (hsv : evalSym nodes params effVals src = some sv)
    (hsMask : maskVal srcTy sv = sv)
    (hParamMask : ∀ (idx : Nat) ty w, params[idx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.param idx ty)) → maskVal ty w = w)
    (hEffMask : ∀ (eidx : Nat) ty w, effVals[eidx]? = some w → (∃ j : Nat, nodes[j]? = some (SymNode.effectVal eidx ty)) → maskVal ty w = w) :
    SymCastPlanOK nodes params effVals op srcTy dstTy sv (planSymCast nodes op srcTy dstTy src) := by
  have hNode : SymCastPlanOK nodes params effVals op srcTy dstTy sv (.node op srcTy dstTy src) :=
    ⟨rfl, hValid, hsLt, hsTy, by rw [hsv]⟩
  unfold planSymCast
  cases hsc : arenaGetConst nodes src with
  | some p =>
      rcases p with ⟨_, v⟩
      have hv : sv = v := by rw [evalSym_const (arenaGetConst_some hsc)] at hsv; cases hsv; rfl
      exact ⟨maskVal_idem dstTy _, rfl, by rw [evalCastV2_masked, hv]⟩
  | none =>
      dsimp only
      split
      · rename_i hbc
        simp only [Bool.and_eq_true, beq_iff_eq] at hbc
        rcases hbc with ⟨rfl, rfl⟩
        exact ⟨hsLt, hsTy, by rw [hsv]; simp [evalCastV2, hsMask]⟩
      · cases hns : nodes[src]? with
        | none => exact hNode
        | some nd =>
            cases nd with
            | cast innerOp innerSrcTy innerDstTy innerSrc =>
                dsimp only
                split
                · rename_i hmd
                  have hmid : innerDstTy = srcTy := beq_iff_eq.mp hmd
                  subst hmid
                  rcases hWF src _ hns with ⟨hInnerLt, hInnerValid, ⟨nin, hnin, htin⟩⟩
                  have hInnerLtN : innerSrc < nodes.length := Nat.lt_trans hInnerLt hsLt
                  rw [evalSym_cast hWF hns] at hsv
                  cases hinEv : evalSym nodes params effVals innerSrc with
                  | none => rw [hinEv] at hsv; cases hsv
                  | some inv =>
                      rw [hinEv] at hsv; cases hsv
                      have hInvMask : maskVal innerSrcTy inv = inv := by
                        have hm := evalSym_masked hWF (innerSrc + 1) innerSrc nin inv hnin hParamMask hEffMask hinEv
                        rwa [htin] at hm
                      cases op with
                      | trunc =>
                          cases innerOp with
                          | zext =>
                              dsimp only; split
                              · rename_i heq; have hEq := beq_iff_eq.mp heq; subst hEq
                                exact ⟨hInnerLtN, ⟨nin, hnin, htin⟩, by rw [hinEv, evalCastV2_trunc_ext .zext innerSrcTy innerDstTy inv (Or.inl rfl) hInnerValid hInvMask]⟩
                              · exact hNode
                          | sext =>
                              dsimp only; split
                              · rename_i heq; have hEq := beq_iff_eq.mp heq; subst hEq
                                exact ⟨hInnerLtN, ⟨nin, hnin, htin⟩, by rw [hinEv, evalCastV2_trunc_ext .sext innerSrcTy innerDstTy inv (Or.inr rfl) hInnerValid hInvMask]⟩
                              · exact hNode
                          | trunc =>
                              dsimp only; split
                              · rename_i hbw
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hbw
                                have hcv : castOpValid .trunc innerSrcTy dstTy = true := by
                                  simp [castOpValid]; omega
                                exact ⟨rfl, hcv, hInnerLtN, ⟨nin, hnin, htin⟩, by
                                  rw [hinEv, evalCastV2_trunc_trunc innerSrcTy innerDstTy dstTy inv hbw.1]⟩
                              · exact hNode
                          | bitcast => exact hNode
                      | bitcast =>
                          cases innerOp with
                          | bitcast =>
                              dsimp only; split
                              · rename_i heq; have hEq := beq_iff_eq.mp heq; subst hEq
                                exact ⟨hInnerLtN, ⟨nin, hnin, htin⟩, by rw [hinEv, evalCastV2_bitcast_bitcast innerSrcTy innerDstTy inv hInnerValid hInvMask]⟩
                              · exact hNode
                          | _ => exact hNode
                      | zext =>
                          cases innerOp with
                          | zext =>
                              dsimp only; split
                              · rename_i hbw
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hbw
                                have hcv : castOpValid .zext innerSrcTy dstTy = true := by
                                  simp [castOpValid]; omega
                                exact ⟨rfl, hcv, hInnerLtN, ⟨nin, hnin, htin⟩, by
                                  rw [hinEv, evalCastV2_zext_zext innerSrcTy innerDstTy dstTy inv hbw.1]⟩
                              · exact hNode
                          | _ => exact hNode
                      | sext =>
                          cases innerOp with
                          | sext =>
                              dsimp only; split
                              · rename_i hbw
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hbw
                                have hcv : castOpValid .sext innerSrcTy dstTy = true := by
                                  simp [castOpValid]; omega
                                exact ⟨rfl, hcv, hInnerLtN, ⟨nin, hnin, htin⟩, by
                                  rw [hinEv, evalCastV2_sext_sext innerSrcTy innerDstTy dstTy inv hbw.1]⟩
                              · exact hNode
                          | _ => exact hNode
                · exact hNode
            | _ => exact hNode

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
  have hP := planSymCast_spec hWF hValid hsLt hsTy hsv hsMask hParamMask hEffMask
  unfold mkSymCast
  cases hp : planSymCast nodes op srcTy dstTy src with
  | existing id =>
      rw [hp] at hP
      rcases hP with ⟨hlt, hty, hev⟩
      exact ⟨ArenaExt.refl nodes, hWF, hlt, hty, hev⟩
  | const ty val =>
      rw [hp] at hP
      rcases hP with ⟨hM, hTy, hVal⟩
      rcases arenaIntern_spec hWF (node := .const ty val) hM with ⟨hExt, hWF', hLt, hGet⟩
      exact ⟨hExt, hWF', hLt, ⟨.const ty val, hGet, hTy⟩, by rw [evalSym_const hGet, hVal]⟩
  | node cop sty dty s =>
      rw [hp] at hP
      rcases hP with ⟨hdty, hcv, hslt, hsty, hev⟩
      subst hdty
      rcases arenaIntern_spec hWF (node := .cast cop sty dty s) ⟨hslt, hcv, hsty⟩ with ⟨hExt, hWF', hLt, hGet⟩
      refine ⟨hExt, hWF', hLt, ⟨.cast cop sty dty s, hGet, rfl⟩, ?_⟩
      rw [evalSym_cast hWF' hGet, evalSym_ext hWF hExt hslt]
      exact hev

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
      | .trap => .error .trapped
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
      | .trap => 0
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
                              | .error .trapped =>
                                  w callee + evalV2CorePeak w m fuel' mem (.block callee 0 cenv)
                              | .error _ => 0
                              | .ok (retVal, mem2, remFuel) =>
                                  max (w callee + evalV2CorePeak w m fuel' mem (.block callee 0 cenv))
                                      (runSymBlockPeak w m f funcIdx nodes params term (min remFuel fuel') mem2 (effVals ++ [retVal]) rest)

/-- Exact reachability predicate recording whether executing `evalV2Core m fuel mem t`
    ever enters block `(targetFi, targetBi)` (across calls, jumps, and branches). -/
def evalV2CoreVisits (m : ModuleV2) (targetFi targetBi : Nat) (fuel : Nat) (mem : List UInt8) :
    EvalTarget → Bool
  | .block funcIdx blockIdx env =>
      (funcIdx == targetFi && blockIdx == targetBi) ||
      match m.functions[funcIdx]? with
      | none => false
      | some f =>
          match f.blocks[blockIdx]? with
          | none => false
          | some b => evalV2CoreVisits m targetFi targetBi fuel mem (.instrs funcIdx blockIdx b.instrs env)
  | .instrs funcIdx blockIdx [] env =>
      match m.functions[funcIdx]? with
      | none => false
      | some f =>
          match f.blocks[blockIdx]? with
          | none => false
          | some b =>
              match b.term with
              | .ret _ => false
              | .trap => false
              | .jump target args =>
                  match fuel with
                  | 0 => false
                  | fuel' + 1 =>
                      match f.blocks[target]? with
                      | none => false
                      | some tb =>
                          match gatherArgs env args with
                          | .error _ => false
                          | .ok nextArgs =>
                              match bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                              | .error _ => false
                              | .ok nextEnv =>
                                  evalV2CoreVisits m targetFi targetBi fuel' mem (.block funcIdx target nextEnv)
              | .brIf cond tt ta et ea =>
                  match fuel with
                  | 0 => false
                  | fuel' + 1 =>
                      match env[cond]? with
                      | none => false
                      | some cv =>
                          let (target, edgeArgs) := if cv != 0 then (tt, ta) else (et, ea)
                          match f.blocks[target]? with
                          | none => false
                          | some tb =>
                              match gatherArgs env edgeArgs with
                              | .error _ => false
                              | .ok nextArgs =>
                                  match bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                  | .error _ => false
                                  | .ok nextEnv =>
                                      evalV2CoreVisits m targetFi targetBi fuel' mem (.block funcIdx target nextEnv)
  | .instrs funcIdx blockIdx (instr :: rest) env =>
      match instr with
      | .const dst ty val =>
          if dst < env.length then
            evalV2CoreVisits m targetFi targetBi fuel mem (.instrs funcIdx blockIdx rest (env.set dst (maskVal ty val)))
          else false
      | .copy dst src =>
          match env[src]? with
          | some v =>
              if dst < env.length then
                evalV2CoreVisits m targetFi targetBi fuel mem (.instrs funcIdx blockIdx rest (env.set dst v))
              else false
          | none => false
      | .binary dst op opTy l r =>
          match env[l]?, env[r]? with
          | some lv, some rv =>
              if dst < env.length then
                evalV2CoreVisits m targetFi targetBi fuel mem (.instrs funcIdx blockIdx rest (env.set dst (evalBinOpV2 op opTy lv rv)))
              else false
          | _, _ => false
      | .cast dst op sTy dTy src =>
          match env[src]? with
          | some sv =>
              if dst < env.length then
                evalV2CoreVisits m targetFi targetBi fuel mem (.instrs funcIdx blockIdx rest (env.set dst (evalCastV2 op sTy dTy sv)))
              else false
          | none => false
      | .load dst width signed dstTy addr =>
          match env[addr]? with
          | some av =>
              if dst < env.length then
                match memLoadLE mem av.toUInt32 width with
                | .error _ => false
                | .ok raw =>
                    let loaded := if signed then maskVal dstTy (sextToU64 width.asIntTy raw) else maskVal dstTy raw
                    evalV2CoreVisits m targetFi targetBi fuel mem (.instrs funcIdx blockIdx rest (env.set dst loaded))
              else false
          | none => false
      | .store width addr val =>
          match env[addr]?, env[val]? with
          | some av, some vv =>
              match memStoreLE mem av.toUInt32 width vv with
              | .error _ => false
              | .ok mem' => evalV2CoreVisits m targetFi targetBi fuel mem' (.instrs funcIdx blockIdx rest env)
          | _, _ => false
      | .call dst callee args =>
          if dst < env.length then
            match gatherArgs env args with
            | .error _ => false
            | .ok callArgs =>
                match fuel with
                | 0 => false
                | fuel' + 1 =>
                    match m.functions[callee]? with
                    | none => false
                    | some cf =>
                        match cf.blocks[0]? with
                        | none => false
                        | some cb0 =>
                            match bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                            | .error _ => false
                            | .ok cenv =>
                                evalV2CoreVisits m targetFi targetBi fuel' mem (.block callee 0 cenv) ||
                                match evalV2Core m fuel' mem (.block callee 0 cenv) with
                                | .error _ => false
                                | .ok (retVal, mem2, remFuel) =>
                                    evalV2CoreVisits m targetFi targetBi (min remFuel fuel') mem2
                                      (.instrs funcIdx blockIdx rest (env.set dst retVal))
          else false
termination_by t => (fuel, match t with | .block _ _ _ => 1 | .instrs _ _ _ _ => 0, match t with | .block _ _ _ => 0 | .instrs _ _ rem _ => rem.length)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

/-- Whether invoking `funcIdx` with `(args, mem, fuel)` ever enters `(targetFi, targetBi)`. -/
def evalFuncV2Visits (m : ModuleV2) (funcIdx : Nat) (args : List UInt64)
    (mem : List UInt8) (fuel : Nat) (targetFi targetBi : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
      match m.functions[funcIdx]? with
      | none => false
      | some f =>
          match f.blocks[0]? with
          | none => false
          | some b0 =>
              match bindParams f.valueTypes.length f.valueTypes b0.params args with
              | .error _ => false
              | .ok env => evalV2CoreVisits m targetFi targetBi fuel' mem (.block funcIdx 0 env)

/-- Symbolic-block counterpart of `evalV2CoreVisits`. -/
def runSymBlockVisits (m : ModuleV2) (f : FunctionV2) (funcIdx targetFi targetBi : Nat)
    (nodes : List SymNode) (params : List UInt64) (term : CanonTerm) :
    Nat → List UInt8 → List UInt64 → List SymEffect → Bool
  | fuel, mem, effVals, [] =>
      match term with
      | .trap => false
      | .ret _ => false
      | .jump target sargs =>
          match fuel with
          | 0 => false
          | fuel' + 1 =>
              match f.blocks[target]? with
              | none => false
              | some tb =>
                  match evalSymList nodes params effVals sargs with
                  | none => false
                  | some nextArgs =>
                      match bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                      | .error _ => false
                      | .ok nextEnv => evalV2CoreVisits m targetFi targetBi fuel' mem (.block funcIdx target nextEnv)
      | .brIf sc tt sta et ea =>
          match fuel with
          | 0 => false
          | fuel' + 1 =>
              match evalSym nodes params effVals sc with
              | none => false
              | some cv =>
                  let (target, edgeSargs) := if cv != 0 then (tt, sta) else (et, ea)
                  match f.blocks[target]? with
                  | none => false
                  | some tb =>
                      match evalSymList nodes params effVals edgeSargs with
                      | none => false
                      | some nextArgs =>
                          match bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                          | .error _ => false
                          | .ok nextEnv => evalV2CoreVisits m targetFi targetBi fuel' mem (.block funcIdx target nextEnv)
  | fuel, mem, effVals, eff :: rest =>
      match eff with
      | .load width signed dstTy asid =>
          match evalSym nodes params effVals asid with
          | none => false
          | some av =>
              match memLoadLE mem av.toUInt32 width with
              | .error _ => false
              | .ok raw =>
                  let loaded := if signed then maskVal dstTy (sextToU64 width.asIntTy raw) else maskVal dstTy raw
                  runSymBlockVisits m f funcIdx targetFi targetBi nodes params term fuel mem (effVals ++ [loaded]) rest
      | .store width asid vsid =>
          match evalSym nodes params effVals asid, evalSym nodes params effVals vsid with
          | some av, some vv =>
              match memStoreLE mem av.toUInt32 width vv with
              | .error _ => false
              | .ok mem' =>
                  runSymBlockVisits m f funcIdx targetFi targetBi nodes params term fuel mem' (effVals ++ [0]) rest
          | _, _ => false
      | .call callee sargs =>
          match evalSymList nodes params effVals sargs with
          | none => false
          | some callArgs =>
              match fuel with
              | 0 => false
              | fuel' + 1 =>
                  match m.functions[callee]? with
                  | none => false
                  | some cf =>
                      match cf.blocks[0]? with
                      | none => false
                      | some cb0 =>
                          match bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                          | .error _ => false
                          | .ok cenv =>
                              evalV2CoreVisits m targetFi targetBi fuel' mem (.block callee 0 cenv) ||
                              match evalV2Core m fuel' mem (.block callee 0 cenv) with
                              | .error _ => false
                              | .ok (retVal, mem2, remFuel) =>
                                  runSymBlockVisits m f funcIdx targetFi targetBi nodes params term (min remFuel fuel') mem2 (effVals ++ [retVal]) rest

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
                | trap => simp only [hterm] at hev; cases hev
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
  | reassocConst _ rty _ c =>
      have h1 := arenaIntern_typed hT (node := .const rty c) ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      exact arenaIntern_typed h1 ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | node _ _ _ _ => exact arenaIntern_typed hT ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem mkSymCast_typed {paramTys : List IntTy} {effTys : List (Option IntTy)}
    {nodes : List SymNode} {op : CastOp} {sTy dTy : IntTy} {s : Nat}
    (hT : ArenaTyped paramTys effTys nodes) :
    ArenaTyped paramTys effTys (mkSymCast nodes op sTy dTy s).1 := by
  unfold mkSymCast
  cases planSymCast nodes op sTy dTy s with
  | existing _ => exact hT
  | const _ _ => exact arenaIntern_typed hT ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | node _ _ _ _ => exact arenaIntern_typed hT ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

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
        · exact ArenaExt.trans (arenaIntern_ext nodes _) (arenaIntern_ext _ _)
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
                    cases planSymCast nodes op sTy dTy ssid
                    · exact ArenaExt.refl nodes
                    · exact arenaIntern_ext nodes _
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

private def checkBlockTerm (m : ModuleV2) (f : FunctionV2) (defB : List Bool) (t : TermV2) : Bool :=
  match t with
  | .jump target args => checkEdgeArgs f defB target args
  | .brIf c tt ta et ea =>
      defB[c]? == some true && checkEdgeArgs f defB tt ta && checkEdgeArgs f defB et ea
  | .ret v => defB[v]? == some true && f.valueTypes[v]? == some f.retTy
  -- A trap terminator is only valid in a module that declares trap support.
  | .trap => m.featureFlags &&& 1 != 0

private def symExecTerm (nodes : List SymNode) (vm : List Nat) (vd : List Bool) (t : TermV2) :
    Option CanonTerm :=
  match t with
  | .trap => some .trap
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
private theorem evalInstrs_eq_runSymBlock (w : Nat → Nat) (tFi tBi : Nat) (m : ModuleV2) (f : FunctionV2) (b : BlockV2)
    (fi bi : Nat) (paramTys : List IntTy) (effTys : List (Option IntTy))
    (hf : m.functions[fi]? = some f)
    (hb : f.blocks[bi]? = some b)
    (_hModVal : validateModuleV2 m = true) :
    ∀ remInstrs nodes nodes2 vm vd vm2 vd2 env defG defB defG2 defB2 effsDone remEffs
      params effVals fuel mem term nodesFinal,
      (remEffs ≠ [] → effsDone.length = effVals.length) →
      (∀ (k : Nat) (e : SymEffect), (effsDone ++ remEffs)[k]? = some e → effTys[k]? = some (symEffectResultTy m e)) →
      validateBlockInstrs m f remInstrs defG defB = some (defG2, defB2) →
      checkBlockTerm m f defB2 b.term = true →
      symExecInstrs m nodes remInstrs vm vd effsDone = some (nodes2, vm2, vd2, effsDone ++ remEffs) →
      symExecTerm nodes2 vm2 vd2 b.term = some term →
      SymEnvRel f paramTys effTys nodes params effVals vm vd env defB →
      ArenaExt nodes2 nodesFinal →
      ArenaWF nodesFinal →
      evalV2Core m fuel mem (.instrs fi bi remInstrs env) =
        runSymBlock m f fi nodesFinal params term fuel mem effVals remEffs ∧
      evalV2CorePeak w m fuel mem (.instrs fi bi remInstrs env) =
        runSymBlockPeak w m f fi nodesFinal params term fuel mem effVals remEffs ∧
      evalV2CoreVisits m tFi tBi fuel mem (.instrs fi bi remInstrs env) =
        runSymBlockVisits m f fi tFi tBi nodesFinal params term fuel mem effVals remEffs := by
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
      unfold evalV2Core evalV2CorePeak evalV2CoreVisits
      simp only [hf, hb]
      cases hbt : b.term with
      | trap =>
          simp only [checkBlockTerm, symExecTerm, hbt] at hTermOk hTermSym
          cases hTermSym
          simp only [runSymBlock, runSymBlockPeak, runSymBlockVisits, and_self]
      | ret val =>
          simp only [checkBlockTerm, symExecTerm, hbt] at hTermOk hTermSym
          simp only [Bool.and_eq_true, beq_iff_eq] at hTermOk
          rcases hRel.agree val hTermOk.1 with ⟨hvd, sv, ty, v, nd, hvm, hLt, _, _, _, henv, _, hev⟩
          simp only [hvm, hvd] at hTermSym; cases hTermSym
          simp only [runSymBlock, runSymBlockPeak, runSymBlockVisits, henv, evalSym_ext hRel.wf hExtF hLt, hev, and_self]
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
              simp only [runSymBlock, runSymBlockPeak, runSymBlockVisits]
              cases fuel with
              | zero => exact ⟨rfl, rfl, rfl⟩
              | succ fuel' =>
                  dsimp only
                  cases htb : f.blocks[target]? with
                  | none => exact ⟨rfl, rfl, rfl⟩
                  | some tb =>
                      simp only [hga, evalSymList_ext hRel.wf hExtF sargs hSLt, hevl]
                      cases bindParams f.valueTypes.length f.valueTypes tb.params vs <;> simp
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
                        | zero => exact ⟨rfl, rfl, rfl⟩
                        | succ fuel' =>
                            simp only [runSymBlock, runSymBlockPeak, runSymBlockVisits, henvc, hcvEq, hnz, ↓reduceIte]
                            cases htb : f.blocks[tt]? with
                            | none => exact ⟨rfl, rfl, rfl⟩
                            | some tb =>
                                simp only [hgat, evalSymList_ext hRel.wf hExtF sta hTLt, hevlt]
                                cases bindParams f.valueTypes.length f.valueTypes tb.params tvs <;> simp
                      · have hnzF : (cvConst != 0) = false := Bool.eq_false_iff.mpr hnz
                        rw [hnzF] at hTermSym; simp only [Bool.false_eq_true, ↓reduceIte] at hTermSym; cases hTermSym
                        cases fuel with
                        | zero => exact ⟨rfl, rfl, rfl⟩
                        | succ fuel' =>
                            simp only [runSymBlock, runSymBlockPeak, runSymBlockVisits, henvc, hcvEq, hnzF, Bool.false_eq_true, ↓reduceIte]
                            cases htb : f.blocks[et]? with
                            | none => exact ⟨rfl, rfl, rfl⟩
                            | some tb =>
                                simp only [hgae, evalSymList_ext hRel.wf hExtF sea hELt, hevle]
                                cases bindParams f.valueTypes.length f.valueTypes tb.params evs <;> simp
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
                        | zero => exact ⟨rfl, rfl, rfl⟩
                        | succ fuel' =>
                            simp only [runSymBlock, runSymBlockPeak, runSymBlockVisits, henvc]
                            by_cases hcv : (cv != 0) = true
                            · simp only [hcv, ↓reduceIte]
                              cases htb : f.blocks[tt]? with
                              | none => exact ⟨rfl, rfl, rfl⟩
                              | some tb =>
                                  simp only [hgat, evalSymList_ext hRel.wf hExtF sta hTLt, hevlt]
                                  cases bindParams f.valueTypes.length f.valueTypes tb.params tvs <;> simp
                            · have hcvF : (cv != 0) = false := Bool.eq_false_iff.mpr hcv
                              simp only [hcvF, Bool.false_eq_true, ↓reduceIte]
                              cases htb : f.blocks[tt]? with
                              | none => exact ⟨rfl, rfl, rfl⟩
                              | some tb =>
                                  simp only [hgae, hArgsEq, evalSymList_ext hRel.wf hExtF sta hTLt, hevlt]
                                  cases bindParams f.valueTypes.length f.valueTypes tb.params tvs <;> simp
                      · cases hTermSym
                        cases fuel with
                        | zero => exact ⟨rfl, rfl, rfl⟩
                        | succ fuel' =>
                            simp only [runSymBlock, runSymBlockPeak, runSymBlockVisits, henvc, evalSym_ext hRel.wf hExtF hScLt, hevc]
                            by_cases hcv : (cv != 0) = true
                            · simp only [hcv, ↓reduceIte]
                              cases htb : f.blocks[tt]? with
                              | none => exact ⟨rfl, rfl, rfl⟩
                              | some tb =>
                                  simp only [hgat, evalSymList_ext hRel.wf hExtF sta hTLt, hevlt]
                                  cases bindParams f.valueTypes.length f.valueTypes tb.params tvs <;> simp
                            · have hcvF : (cv != 0) = false := Bool.eq_false_iff.mpr hcv
                              simp only [hcvF, Bool.false_eq_true, ↓reduceIte]
                              cases htb : f.blocks[et]? with
                              | none => exact ⟨rfl, rfl, rfl⟩
                              | some tb =>
                                  simp only [hgae, evalSymList_ext hRel.wf hExtF sea hELt, hevle]
                                  cases bindParams f.valueTypes.length f.valueTypes tb.params evs <;> simp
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
                runSymBlockPeak w m f fi nodesFinal params term fuel mem effVals remEffs ∧
              evalV2CoreVisits m tFi tBi fuel mem (.instrs fi bi rest (env.set dst val)) =
                runSymBlockVisits m f fi tFi tBi nodesFinal params term fuel mem effVals remEffs := by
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
          unfold evalV2Core evalV2CorePeak evalV2CoreVisits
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
                                                    have hBin := mkSymBinary_spec (op := op) (opTy := opTy) hRel.wf hLLt hRLt ⟨ndL, hndL, htyL⟩ ⟨ndR, hndR, htyR⟩ hevl hevr hmlv hmrv hRel.paramMask hRel.effMask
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
                                          simp only [runSymBlock, runSymBlockPeak, runSymBlockVisits, evalSym_ext hRel.wf hExtF0 hALt, heva, henva, hRel.len_env, hDstLt, ↓reduceIte]
                                          cases hld : memLoadLE mem av.toUInt32 width with
                                          | error e => exact ⟨rfl, rfl, rfl⟩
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
                                                  have hEL := hEffLen (by simp)
                                                  rw [← hEL] at het; rw [hCurEffTy] at het; cases het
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
                                                  have hEL := hEffLen (by simp)
                                                  rw [evalSym_effectVal hSidGet, hEL]; simp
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
                                                (fun _ => by have hEL := hEffLen (by simp); simp [hEL])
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
                                          simp only [runSymBlock, runSymBlockPeak, runSymBlockVisits, evalSym_ext hRel.wf hExtF0 hALt, heva,
                                            evalSym_ext hRel.wf hExtF0 hVLt, hevv, henva, henvv]
                                          cases hst : memStoreLE mem av.toUInt32 width vv with
                                          | error e => exact ⟨rfl, rfl, rfl⟩
                                          | ok mem' =>
                                              dsimp only
                                              have hEffM1 : ∀ (eidx : Nat) t w, effTys[eidx]? = some (some t) → (effVals ++ [0])[eidx]? = some w → maskVal t w = w := by
                                                intro eidx t w het hw
                                                by_cases hlt : eidx < effVals.length
                                                · rw [List.getElem?_append_left hlt] at hw; exact hRel.effM eidx t w het hw
                                                · have heq : eidx = effVals.length := by
                                                    have hlen := lt_of_getElem?_some hw
                                                    simp at hlen; omega
                                                  subst heq
                                                  have hEL := hEffLen (by simp)
                                                  rw [← hEL] at het; rw [hCurEffTy] at het; cases het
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
                                                (fun _ => by have hEL := hEffLen (by simp); simp [hEL])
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
                                        simp only [runSymBlock, runSymBlockPeak, runSymBlockVisits, evalSymList_ext hRel.wf hExtF0 sargs hSLt, hevl,
                                          hRel.len_env, hDstLt, ↓reduceIte, hga]
                                        cases fuel with
                                        | zero => exact ⟨rfl, rfl, rfl⟩
                                        | succ fuel' =>
                                            simp only [hcf, hcb0]
                                            cases hbp : bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                                            | error e => exact ⟨rfl, rfl, rfl⟩
                                            | ok cenv =>
                                                dsimp only
                                                cases hcal : evalV2Core m fuel' mem (.block callee 0 cenv) with
                                                | error e => cases e <;> exact ⟨rfl, rfl, rfl⟩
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
                                                        have hEL := hEffLen (by simp)
                                                        rw [← hEL] at het; rw [hCurEffTy] at het; cases het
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
                                                        have hEL := hEffLen (by simp)
                                                        rw [evalSym_effectVal hSidGet, hEL]; simp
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
                                                      (fun _ => by have hEL := hEffLen (by simp); simp [hEL])
                                                      (fun k e hk => hEffTys k e (by simpa [List.append_assoc] using hk))
                                                      hValI hTermOk
                                                      (by simpa [List.append_assoc] using hSymI)
                                                      hTermSym hRel1 hExtF hWFF
                                                    exact ⟨hih.1, congrArg (max _) hih.2.1, congrArg (_ || ·) hih.2.2⟩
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
  | .reassocConst rop rty base c =>
      rop.resultTy rty = op.resultTy lt ∧ rty = lt ∧ maskVal rty c = c ∧
      base < nds.length ∧ ∃ nb, nds[base]? = some nb ∧ symNodeTy nb = rty
  | .node op' ty' a b =>
      op'.resultTy ty' = op.resultTy lt ∧ ty' = lt ∧ a < nds.length ∧ b < nds.length ∧
      (∃ n, nds[a]? = some n ∧ symNodeTy n = lt) ∧ (∃ n, nds[b]? = some n ∧ symNodeTy n = lt)

private theorem SymBinPlanWF_of_resTy {nds : List SymNode} {op1 op2 : BinOpV2} {lt : IntTy} {p : SymBinPlan}
    (h : op1.resultTy lt = op2.resultTy lt) (hWF : SymBinPlanWF nds op1 lt p) :
    SymBinPlanWF nds op2 lt p := by
  cases p with
  | existing id => rcases hWF with ⟨hlt, nd, hnd, ht⟩; exact ⟨hlt, nd, hnd, by rw [ht, h]⟩
  | const t c => rcases hWF with ⟨hm, ht⟩; exact ⟨hm, by rw [ht, h]⟩
  | reassocConst rop rty base c => rcases hWF with ⟨hrt, hrty, hm, hb, hnb⟩; exact ⟨by rw [hrt, h], hrty, hm, hb, hnb⟩
  | node op' ty' a b => rcases hWF with ⟨hrt, hty, ha, hb, hta, htb⟩; exact ⟨by rw [hrt, h], hty, ha, hb, hta, htb⟩

private theorem tryReassocRightConst_wf {nds : List SymNode} {op : BinOpV2} {lt : IntTy}
    {nl : Nat} {c2 : UInt64} {p : SymBinPlan}
    (hWF : ArenaWF nds) (hLLt : nl < nds.length)
    (hTry : tryReassocRightConst nds op lt nl c2 = some p) :
    SymBinPlanWF nds op lt p := by
  unfold tryReassocRightConst at hTry
  cases hnl : nds[nl]? with
  | none => rw [hnl] at hTry; cases hTry
  | some nd =>
      rw [hnl] at hTry
      cases nd with
      | binary innerOp innerTy x y =>
          dsimp only at hTry
          by_cases hty : (innerTy != lt) = true
          · rw [hty] at hTry; simp at hTry
          · have htyEq : innerTy = lt := by
              cases hb : (innerTy != lt) with
              | true => exact absurd hb hty
              | false => exact bne_eq_false_iff_eq.mp hb
            subst htyEq
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hTry
            cases hyc : arenaGetConst nds y with
            | none => rw [hyc] at hTry; cases hTry
            | some cy =>
                rcases cy with ⟨_, raw⟩; rw [hyc] at hTry; dsimp only at hTry
                rcases hWF nl _ hnl with ⟨hxLt, _, ⟨nx, hnx, htx⟩, _⟩
                have hxLtN : x < nds.length := Nat.lt_trans hxLt hLLt
                cases op <;> try (simp at hTry; done)
                all_goals (
                  cases innerOp <;> try (simp at hTry; done)
                  all_goals (
                    dsimp only at hTry
                    split at hTry
                    · cases hTry; first | exact ⟨hxLtN, nx, hnx, htx⟩ | exact ⟨maskVal_zero innerTy, rfl⟩
                    · first
                      | (split at hTry;
                         · (cases hTry; first | exact ⟨hxLtN, nx, hnx, htx⟩ | exact ⟨maskVal_mask innerTy, rfl⟩)
                         · (cases hTry; exact ⟨rfl, rfl, maskVal_idem _ _, hxLtN, nx, hnx, htx⟩))
                      | (cases hTry; exact ⟨rfl, rfl, maskVal_idem _ _, hxLtN, nx, hnx, htx⟩)
                      | (cases hTry; exact ⟨by simp [BinOpV2.resultTy], rfl, maskVal_idem _ _, hxLtN, nx, hnx, htx⟩)))
      | _ => simp at hTry

private theorem tryVarCancelLeft_wf {nds : List SymNode} {op : BinOpV2} {lt : IntTy}
    {nl nr : Nat} {p : SymBinPlan}
    (hWF : ArenaWF nds) (hLLt : nl < nds.length)
    (hLT : ∃ n, nds[nl]? = some n ∧ symNodeTy n = lt)
    (hTry : tryVarCancelLeft nds op lt nl nr = some p) :
    SymBinPlanWF nds op lt p := by
  unfold tryVarCancelLeft at hTry
  cases hnl : nds[nl]? with
  | none => rw [hnl] at hTry; cases hTry
  | some nd =>
      rw [hnl] at hTry
      cases nd with
      | binary iop ity x y =>
          dsimp only at hTry
          by_cases hty : (ity != lt) = true
          · rw [hty] at hTry; simp at hTry
          · have htyEq : ity = lt := by
              cases hb : (ity != lt) with
              | true => exact absurd hb hty
              | false => exact bne_eq_false_iff_eq.mp hb
            subst htyEq
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hTry
            rcases hWF nl _ hnl with ⟨hxLt, hyLt, ⟨nx, hnx, htx⟩, ⟨ny, hny, htyn⟩⟩
            have hxLtN : x < nds.length := Nat.lt_trans hxLt hLLt
            have hyLtN : y < nds.length := Nat.lt_trans hyLt hLLt
            cases op <;> try (simp at hTry; done)
            all_goals
              cases iop <;> try (simp at hTry; done)
              dsimp only at hTry
              split at hTry
              · cases hTry; first | exact ⟨hxLtN, nx, hnx, htx⟩ | exact ⟨hLLt, hLT⟩
              · try (split at hTry; · (cases hTry; exact ⟨hyLtN, ny, hny, htyn⟩))
                cases hTry
      | _ => simp at hTry

private theorem tryVarCancelRight_wf {nds : List SymNode} {op : BinOpV2} {lt : IntTy}
    {nl nr : Nat} {p : SymBinPlan}
    (hWF : ArenaWF nds) (hRLt : nr < nds.length)
    (hRT : ∃ n, nds[nr]? = some n ∧ symNodeTy n = lt)
    (hTry : tryVarCancelRight nds op lt nl nr = some p) :
    SymBinPlanWF nds op lt p := by
  unfold tryVarCancelRight at hTry
  cases hnr : nds[nr]? with
  | none => rw [hnr] at hTry; cases hTry
  | some nd =>
      rw [hnr] at hTry
      cases nd with
      | binary iop ity x y =>
          dsimp only at hTry
          by_cases hty : (ity != lt) = true
          · rw [hty] at hTry; simp at hTry
          · have htyEq : ity = lt := by
              cases hb : (ity != lt) with
              | true => exact absurd hb hty
              | false => exact bne_eq_false_iff_eq.mp hb
            subst htyEq
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hTry
            rcases hWF nr _ hnr with ⟨hxLt, hyLt, ⟨nx, hnx, htx⟩, ⟨ny, hny, htyn⟩⟩
            have hxLtN : x < nds.length := Nat.lt_trans hxLt hRLt
            have hyLtN : y < nds.length := Nat.lt_trans hyLt hRLt
            cases op <;> try (simp at hTry; done)
            all_goals
              cases iop <;> try (simp at hTry; done)
              dsimp only at hTry
              split at hTry
              · cases hTry; first | exact ⟨hxLtN, nx, hnx, htx⟩ | exact ⟨hRLt, hRT⟩
              · try (split at hTry; · (cases hTry; exact ⟨hyLtN, ny, hny, htyn⟩))
                cases hTry
      | _ => simp at hTry

private theorem planSymBinaryAfterComm_wf {nds : List SymNode} {op : BinOpV2} {lt : IntTy}
    {nl nr : Nat} (hWF : ArenaWF nds)
    (hLLt : nl < nds.length) (hRLt : nr < nds.length)
    (hLT : ∃ n, nds[nl]? = some n ∧ symNodeTy n = lt)
    (hRT : ∃ n, nds[nr]? = some n ∧ symNodeTy n = lt) :
    SymBinPlanWF nds op lt
      (planSymBinaryAfterComm nds op lt nl nr (arenaGetConst nds nl) (arenaGetConst nds nr)) := by
  have hN : SymBinPlanWF nds op lt (.node op lt nl nr) := ⟨rfl, rfl, hLLt, hRLt, hLT, hRT⟩
  have hEL : op.resultTy lt = lt → SymBinPlanWF nds op lt (.existing nl) := fun h => by
    rcases hLT with ⟨n, hn, ht⟩; exact ⟨hLLt, n, hn, by rw [ht, h]⟩
  have hVC : ∀ p, (match tryVarCancel nds op lt nl nr with | some q => q | none => .node op lt nl nr) = p →
      SymBinPlanWF nds op lt p := by
    intro p hp
    cases h : tryVarCancel nds op lt nl nr with
    | none => rw [h] at hp; subst hp; exact hN
    | some q =>
        rw [h] at hp; subst hp
        unfold tryVarCancel at h
        cases hl : tryVarCancelLeft nds op lt nl nr with
        | some q1 => rw [hl] at h; cases h; exact tryVarCancelLeft_wf hWF hLLt hLT hl
        | none => rw [hl] at h; exact tryVarCancelRight_wf hWF hRLt hRT h
  have hLeftOrVC : ∀ p,
      (match (match arenaGetConst nds nl with
              | some (_, cRaw) =>
                  if maskVal lt cRaw == 0 then
                    match op with | .shl | .shrU | .shrS => some (.const lt 0) | _ => none
                  else none
              | none => none) with
       | some q => q
       | none => match tryVarCancel nds op lt nl nr with | some q => q | none => .node op lt nl nr) = p →
      SymBinPlanWF nds op lt p := by
    intro p hp
    cases hlc : arenaGetConst nds nl with
    | none => rw [hlc] at hp; exact hVC p hp
    | some lp =>
        rcases lp with ⟨_, cRaw⟩; rw [hlc] at hp; dsimp only at hp
        by_cases hz : (maskVal lt cRaw == 0) = true
        · rw [hz] at hp; simp only [↓reduceIte] at hp
          cases op <;> dsimp only at hp
          all_goals first | (cases hp; exact ⟨maskVal_zero lt, rfl⟩) | exact hVC p hp
        · rw [Bool.eq_false_iff.mpr hz] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
          exact hVC p hp
  unfold planSymBinaryAfterComm
  cases hrc : arenaGetConst nds nr with
  | none => exact hLeftOrVC _ rfl
  | some rp =>
      rcases rp with ⟨_, cRaw⟩; dsimp only
      have hIdOr : ∀ (idRes : Option SymBinPlan),
          (∀ q, idRes = some q → SymBinPlanWF nds op lt q) →
          SymBinPlanWF nds op lt
            (match (match idRes with | some q => some q | none => tryReassocRightConst nds op lt nl (maskVal lt cRaw)) with
             | some q => q
             | none =>
                 match (match arenaGetConst nds nl with
                        | some (_, cRaw) =>
                            if maskVal lt cRaw == 0 then
                              match op with | .shl | .shrU | .shrS => some (.const lt 0) | _ => none
                            else none
                        | none => none) with
                 | some q => q
                 | none => match tryVarCancel nds op lt nl nr with | some q => q | none => .node op lt nl nr) := by
        intro idRes hId
        cases idRes with
        | some q => exact hId q rfl
        | none =>
            cases hre : tryReassocRightConst nds op lt nl (maskVal lt cRaw) with
            | some q => exact tryReassocRightConst_wf hWF hLLt hre
            | none => exact hLeftOrVC _ rfl
      apply hIdOr
      intro q hq
      cases op <;> dsimp only at hq
      all_goals try (cases hq; done)
      all_goals (
        split at hq
        · cases hq; first | exact hEL rfl | exact ⟨maskVal_zero lt, rfl⟩ | exact ⟨maskVal_mask lt, rfl⟩
        · first
          | (cases hq; done)
          | (split at hq
             · cases hq; first | exact hEL rfl | exact ⟨maskVal_zero lt, rfl⟩ | exact ⟨maskVal_mask lt, rfl⟩
             · cases hq))

private theorem planSymBinary_wf {nds : List SymNode} {op : BinOpV2} {lt : IntTy} {lsid rsid : Nat}
    (hWF : ArenaWF nds)
    (hLLt : lsid < nds.length) (hRLt : rsid < nds.length)
    (hLT : ∃ n, nds[lsid]? = some n ∧ symNodeTy n = lt)
    (hRT : ∃ n, nds[rsid]? = some n ∧ symNodeTy n = lt) :
    SymBinPlanWF nds op lt (planSymBinary nds op lt lsid rsid) := by
  have hStep : ∀ (cop : BinOpV2) (l r : Nat),
      cop.resultTy lt = op.resultTy lt →
      l < nds.length → r < nds.length →
      (∃ n, nds[l]? = some n ∧ symNodeTy n = lt) →
      (∃ n, nds[r]? = some n ∧ symNodeTy n = lt) →
      SymBinPlanWF nds op lt
        (let lc := arenaGetConst nds l
         let rc := arenaGetConst nds r
         let resTy := cop.resultTy lt
         match lc, rc with
         | some (_, a), some (_, b) => .const resTy (maskVal resTy (evalBinOpV2 cop lt a b))
         | _, _ =>
             if l == r then
               match cop with
               | .sub | .xor => .const lt 0
               | .and | .or => .existing l
               | .eq | .leU | .geU | .leS | .geS => .const .u32 1
               | .ne | .ltU | .gtU | .ltS | .gtS => .const .u32 0
               | _ =>
                   if shouldSwapComm cop lc.isSome rc.isSome l r then
                     planSymBinaryAfterComm nds cop lt r l rc lc
                   else
                     planSymBinaryAfterComm nds cop lt l r lc rc
             else
               if shouldSwapComm cop lc.isSome rc.isSome l r then
                 planSymBinaryAfterComm nds cop lt r l rc lc
               else
                 planSymBinaryAfterComm nds cop lt l r lc rc) := by
    intro cop l r hRTy hl hr hlt hrt
    apply SymBinPlanWF_of_resTy hRTy
    have hAfter : SymBinPlanWF nds cop lt
        (if shouldSwapComm cop (arenaGetConst nds l).isSome (arenaGetConst nds r).isSome l r then
          planSymBinaryAfterComm nds cop lt r l (arenaGetConst nds r) (arenaGetConst nds l)
        else
          planSymBinaryAfterComm nds cop lt l r (arenaGetConst nds l) (arenaGetConst nds r)) := by
      split
      · exact planSymBinaryAfterComm_wf hWF hr hl hrt hlt
      · exact planSymBinaryAfterComm_wf hWF hl hr hlt hrt
    have hEL : cop.resultTy lt = lt → SymBinPlanWF nds cop lt (.existing l) := fun h => by
      rcases hlt with ⟨n, hn, ht⟩; exact ⟨hl, n, hn, by rw [ht, h]⟩
    dsimp only
    cases hlc : arenaGetConst nds l with
    | some _ =>
        cases hrc : arenaGetConst nds r with
        | some _ => exact ⟨maskVal_idem _ _, rfl⟩
        | none =>
            by_cases hlr : (l == r) = true
            · simp only [hlr, ↓reduceIte]
              cases cop <;> first | exact ⟨maskVal_zero lt, rfl⟩ | exact ⟨maskVal_one_u32, rfl⟩ | exact ⟨maskVal_zero .u32, rfl⟩ | exact hEL rfl | simpa [hlc, hrc] using hAfter
            · simp only [Bool.eq_false_iff.mpr hlr, Bool.false_eq_true, ↓reduceIte]; simpa [hlc, hrc] using hAfter
    | none =>
        by_cases hlr : (l == r) = true
        · simp only [hlr, ↓reduceIte]
          cases cop <;> first | exact ⟨maskVal_zero lt, rfl⟩ | exact ⟨maskVal_one_u32, rfl⟩ | exact ⟨maskVal_zero .u32, rfl⟩ | exact hEL rfl | simpa [hlc] using hAfter
        · simp only [Bool.eq_false_iff.mpr hlr, Bool.false_eq_true, ↓reduceIte]; simpa [hlc] using hAfter
  unfold planSymBinary canonicalizeCmpOp
  cases op <;> dsimp only
  all_goals first
    | exact hStep _ lsid rsid rfl hLLt hRLt hLT hRT
    | exact hStep _ rsid lsid rfl hRLt hLLt hRT hLT

private def SymCastPlanWF (nds : List SymNode) (dstTy : IntTy) : SymCastPlan → Prop
  | .existing id => id < nds.length ∧ ∃ nd, nds[id]? = some nd ∧ symNodeTy nd = dstTy
  | .const t c => maskVal t c = c ∧ t = dstTy
  | .node cop sty dty s =>
      dty = dstTy ∧ castOpValid cop sty dty = true ∧
      s < nds.length ∧ ∃ ns, nds[s]? = some ns ∧ symNodeTy ns = sty

private theorem planSymCast_wf {nds : List SymNode} {op : CastOp} {st dt : IntTy} {ssid : Nat}
    (hWF : ArenaWF nds) (hcv : castOpValid op st dt = true)
    (hSLt : ssid < nds.length) (hST : ∃ n, nds[ssid]? = some n ∧ symNodeTy n = st) :
    SymCastPlanWF nds dt (planSymCast nds op st dt ssid) := by
  have hN : SymCastPlanWF nds dt (.node op st dt ssid) := ⟨rfl, hcv, hSLt, hST⟩
  unfold planSymCast
  cases arenaGetConst nds ssid with
  | some _ => exact ⟨maskVal_idem dt _, rfl⟩
  | none =>
      dsimp only
      split
      · rename_i hbc; simp only [Bool.and_eq_true, beq_iff_eq] at hbc; rcases hbc with ⟨_, rfl⟩
        exact ⟨hSLt, hST⟩
      · cases hns : nds[ssid]? with
        | none => exact hN
        | some nd =>
            cases nd with
            | cast innerOp innerSrcTy innerDstTy innerSrc =>
                dsimp only
                split
                · rename_i hmd; have hmid : innerDstTy = st := beq_iff_eq.mp hmd; subst hmid
                  rcases hWF ssid _ hns with ⟨hil, _, ⟨nin, hnin, htin⟩⟩
                  have hilN : innerSrc < nds.length := Nat.lt_trans hil hSLt
                  cases op with
                  | trunc =>
                      cases innerOp with
                      | zext | sext =>
                          dsimp only; split
                          · rename_i heq; have := beq_iff_eq.mp heq; subst this; exact ⟨hilN, nin, hnin, htin⟩
                          · exact hN
                      | trunc =>
                          dsimp only; split
                          · rename_i hbw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbw
                            exact ⟨rfl, by simp [castOpValid]; omega, hilN, nin, hnin, htin⟩
                          · exact hN
                      | bitcast => exact hN
                  | bitcast =>
                      cases innerOp with
                      | bitcast =>
                          dsimp only; split
                          · rename_i heq; have := beq_iff_eq.mp heq; subst this; exact ⟨hilN, nin, hnin, htin⟩
                          · exact hN
                      | _ => exact hN
                  | zext =>
                      cases innerOp with
                      | zext =>
                          dsimp only; split
                          · rename_i hbw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbw
                            exact ⟨rfl, by simp [castOpValid]; omega, hilN, nin, hnin, htin⟩
                          · exact hN
                      | _ => exact hN
                  | sext =>
                      cases innerOp with
                      | sext =>
                          dsimp only; split
                          · rename_i hbw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbw
                            exact ⟨rfl, by simp [castOpValid]; omega, hilN, nin, hnin, htin⟩
                          · exact hN
                      | _ => exact hN
                · exact hN
            | _ => exact hN

private def EdgeSargsWF (f : FunctionV2) (nodes : List SymNode) (target : Nat) (sargs : List Nat) : Prop :=
  ∃ tb, f.blocks[target]? = some tb ∧ sargs.length = tb.params.length ∧
    ∀ (k s p : Nat), sargs[k]? = some s → tb.params[k]? = some p →
      s < nodes.length ∧ ∃ ty nd, f.valueTypes[p]? = some ty ∧ nodes[s]? = some nd ∧ symNodeTy nd = ty

private def CanonTermWF (f : FunctionV2) (nodes : List SymNode) : CanonTerm → Prop
  | .trap => True
  | .ret sv => sv < nodes.length ∧ ∃ nd, nodes[sv]? = some nd ∧ symNodeTy nd = f.retTy
  | .jump target sargs => EdgeSargsWF f nodes target sargs
  | .brIf sc tt sta et ea => sc < nodes.length ∧ EdgeSargsWF f nodes tt sta ∧ EdgeSargsWF f nodes et ea

private theorem EdgeSargsWF_mono {f : FunctionV2} {a b : List SymNode} {target : Nat} {sargs : List Nat}
    (hExt : ArenaExt a b) (h : EdgeSargsWF f a target sargs) : EdgeSargsWF f b target sargs := by
  rcases h with ⟨tb, htb, hlen, hall⟩
  refine ⟨tb, htb, hlen, fun k s p hs hp => ?_⟩
  rcases hall k s p hs hp with ⟨hlt, ty, nd, hty, hnd, htynd⟩
  exact ⟨Nat.lt_of_lt_of_le hlt hExt.1, ty, nd, hty, by rw [hExt.2 s hlt]; exact hnd, htynd⟩

private theorem CanonTermWF_mono {f : FunctionV2} {a b : List SymNode} {term : CanonTerm}
    (hExt : ArenaExt a b) (h : CanonTermWF f a term) : CanonTermWF f b term := by
  cases term with
  | trap => trivial
  | ret sv =>
      rcases h with ⟨hlt, nd, hnd, hty⟩
      exact ⟨Nat.lt_of_lt_of_le hlt hExt.1, nd, by rw [hExt.2 sv hlt]; exact hnd, hty⟩
  | jump t sargs => exact EdgeSargsWF_mono hExt h
  | brIf sc tt sta et ea =>
      rcases h with ⟨hsc, ht, he⟩
      exact ⟨Nat.lt_of_lt_of_le hsc hExt.1, EdgeSargsWF_mono hExt ht, EdgeSargsWF_mono hExt he⟩

private theorem edgeSargsWF_of_checkEdgeArgs {f : FunctionV2} {nds : List SymNode}
    {vm : List Nat} {vd db : List Bool} {target : Nat} {args sargs : List Nat}
    (hEdge : checkEdgeArgs f db target args = true)
    (hMap : mapSymIds vm vd args = some sargs)
    (hTyMap : ∀ (v : Nat), db[v]? = some true → vd[v]? = some true ∧
      ∃ (sid : Nat) (ty : IntTy) (nd : SymNode), vm[v]? = some sid ∧ sid < nds.length ∧
        f.valueTypes[v]? = some ty ∧ nds[sid]? = some nd ∧ symNodeTy nd = ty) :
    EdgeSargsWF f nds target sargs := by
  unfold checkEdgeArgs at hEdge
  cases htb : f.blocks[target]? with
  | none => rw [htb] at hEdge; cases hEdge
  | some tb =>
      rw [htb] at hEdge
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hEdge
      rcases hEdge with ⟨hLen, hAll⟩
      have hMapLen : ∀ (as ss : List Nat), mapSymIds vm vd as = some ss →
          ss.length = as.length ∧ ∀ (k a s : Nat), as[k]? = some a → ss[k]? = some s → vm[a]? = some s ∧ vd[a]? = some true := by
        intro as
        induction as with
        | nil => intro ss h; simp [mapSymIds] at h; subst h; exact ⟨rfl, fun _ _ _ ha => by cases ha⟩
        | cons a rest ih =>
            intro ss h; simp only [mapSymIds] at h
            cases hvm : vm[a]? with
            | none => rw [hvm] at h; cases h
            | some s =>
                cases hvd : vd[a]? with
                | none => rw [hvm, hvd] at h; cases h
                | some bv =>
                    cases bv with
                    | false => rw [hvm, hvd] at h; cases h
                    | true =>
                        rw [hvm, hvd] at h
                        cases hr : mapSymIds vm vd rest with
                        | none => rw [hr] at h; cases h
                        | some srest =>
                            rw [hr] at h; cases h
                            rcases ih srest hr with ⟨hlenR, hallR⟩
                            refine ⟨by simp [hlenR], fun k a' s' ha' hs' => ?_⟩
                            cases k with
                            | zero => simp at ha' hs'; subst ha' hs'; exact ⟨hvm, hvd⟩
                            | succ k' => exact hallR k' a' s' ha' hs'
      rcases hMapLen args sargs hMap with ⟨hSlen, hSget⟩
      refine ⟨tb, htb, by omega, fun k s p hs hp => ?_⟩
      have hkLt : k < args.length := by have := lt_of_getElem?_some hs; omega
      have ha : args[k]? = some args[k] := List.getElem?_eq_getElem hkLt
      have hkp : k < tb.params.length := lt_of_getElem?_some hp
      have hpEq : tb.params[k] = p := by have := List.getElem?_eq_getElem hkp; rw [this] at hp; cases hp; rfl
      have hmem : (args[k], p) ∈ args.zip tb.params := by
        rw [List.mem_iff_getElem]
        exact ⟨k, by simp; omega, by simp [hpEq]⟩
      have hpair := hAll _ hmem
      cases hdb : db[args[k]]? with
      | none => rw [hdb] at hpair; cases hpair
      | some bb =>
          cases bb with
          | false => rw [hdb] at hpair; cases hpair
          | true =>
              rw [hdb] at hpair
              rcases hTyMap args[k] hdb with ⟨_, sid, ty, nd, hvm, hlt, htya, hnd, htynd⟩
              rcases hSget k args[k] s ha hs with ⟨hvms, _⟩
              rw [hvm] at hvms; cases hvms
              cases hta : f.valueTypes[args[k]]? with
              | none => rw [hta] at htya; cases htya
              | some ta =>
                  cases htp : f.valueTypes[p]? with
                  | none => rw [hta, htp] at hpair; cases hpair
                  | some tp =>
                      rw [hta, htp] at hpair
                      rw [hta] at htya; cases htya
                      have hteq : ty = tp := beq_iff_eq.mp hpair
                      subst hteq
                      exact ⟨hlt, ty, nd, rfl, hnd, htynd⟩

private theorem canonTermWF_of_symExecTerm {m : ModuleV2} {f : FunctionV2} {nds : List SymNode}
    {vm : List Nat} {vd db : List Bool} {t : TermV2} {term : CanonTerm}
    (hTermOk : checkBlockTerm m f db t = true)
    (hTermSym : symExecTerm nds vm vd t = some term)
    (hTyMap : ∀ (v : Nat), db[v]? = some true → vd[v]? = some true ∧
      ∃ (sid : Nat) (ty : IntTy) (nd : SymNode), vm[v]? = some sid ∧ sid < nds.length ∧
        f.valueTypes[v]? = some ty ∧ nds[sid]? = some nd ∧ symNodeTy nd = ty) :
    CanonTermWF f nds term := by
  cases t with
  | trap =>
      simp only [symExecTerm] at hTermSym
      cases hTermSym
      trivial
  | ret val =>
      simp only [checkBlockTerm, Bool.and_eq_true, beq_iff_eq] at hTermOk
      simp only [symExecTerm] at hTermSym
      rcases hTyMap val hTermOk.1 with ⟨hvd, sv, ty, nd, hvm, hlt, hty, hnd, htynd⟩
      rw [hvm, hvd] at hTermSym; cases hTermSym
      rw [hty] at hTermOk; cases hTermOk.2
      exact ⟨hlt, nd, hnd, htynd⟩
  | jump target args =>
      simp only [checkBlockTerm] at hTermOk
      simp only [symExecTerm] at hTermSym
      cases hma : mapSymIds vm vd args with
      | none => rw [hma] at hTermSym; cases hTermSym
      | some sargs =>
          rw [hma] at hTermSym; cases hTermSym
          exact edgeSargsWF_of_checkEdgeArgs hTermOk hma hTyMap
  | brIf cond tt ta et ea =>
      simp only [checkBlockTerm, Bool.and_eq_true, beq_iff_eq] at hTermOk
      rcases hTermOk with ⟨⟨hDefC, hET⟩, hEE⟩
      rcases hTyMap cond hDefC with ⟨hvdc, sc, _, _, hvmc, hScLt, _, _, _⟩
      simp only [symExecTerm, hvmc, hvdc] at hTermSym
      cases hmta : mapSymIds vm vd ta with
      | none => rw [hmta] at hTermSym; cases hTermSym
      | some sta =>
          cases hmea : mapSymIds vm vd ea with
          | none => rw [hmta, hmea] at hTermSym; cases hTermSym
          | some sea =>
              rw [hmta, hmea] at hTermSym
              have hWT := edgeSargsWF_of_checkEdgeArgs hET hmta hTyMap
              have hWE := edgeSargsWF_of_checkEdgeArgs hEE hmea hTyMap
              cases hgc : arenaGetConst nds sc with
              | some p =>
                  rcases p with ⟨_, cv⟩; simp only [hgc] at hTermSym
                  split at hTermSym <;> (cases hTermSym; first | exact hWT | exact hWE)
              | none =>
                  simp only [hgc] at hTermSym
                  split at hTermSym
                  · cases hTermSym; exact hWT
                  · cases hTermSym; exact ⟨hScLt, hWT, hWE⟩

private theorem symExecBlockBody_split {m : ModuleV2} {b : BlockV2} {nodes nodes2 : List SymNode}
    {vm : List Nat} {vdb : List Bool} {effs : List SymEffect} {term : CanonTerm}
    (h : symExecBlockBody m b nodes vm vdb = some (nodes2, effs, term)) :
    ∃ vm2 vd2, symExecInstrs m nodes b.instrs vm vdb [] = some (nodes2, vm2, vd2, effs) ∧
      symExecTerm nodes2 vm2 vd2 b.term = some term := by
  unfold symExecBlockBody at h
  cases hsi : symExecInstrs m nodes b.instrs vm vdb [] with
  | none => rw [hsi] at h; cases h
  | some s2 =>
      rcases s2 with ⟨nodes2', vm2, vd2, effs'⟩
      rw [hsi] at h
      refine ⟨vm2, vd2, ?_⟩
      cases hbt : b.term with
      | trap =>
          simp only [hbt, symExecTerm] at h ⊢
          cases h
          exact ⟨rfl, rfl⟩
      | jump target args =>
          simp only [hbt, symExecTerm] at h ⊢
          cases hma : mapSymIds vm2 vd2 args with
          | none => rw [hma] at h; cases h
          | some _ => rw [hma] at h; cases h; exact ⟨rfl, rfl⟩
      | brIf cond tt ta et ea =>
          simp only [hbt, symExecTerm] at h ⊢
          cases hvc : vm2[cond]? with
          | none => rw [hvc] at h; cases h
          | some sc =>
              cases hvdc : vd2[cond]? with
              | none => rw [hvc, hvdc] at h; cases h
              | some bc =>
                  cases bc with
                  | false => rw [hvc, hvdc] at h; cases h
                  | true =>
                      cases hmta : mapSymIds vm2 vd2 ta with
                      | none => rw [hvc, hvdc, hmta] at h; cases h
                      | some _ =>
                          cases hmea : mapSymIds vm2 vd2 ea with
                          | none => rw [hvc, hvdc, hmta, hmea] at h; cases h
                          | some _ =>
                              simp only [hvc, hvdc, hmta, hmea] at h ⊢
                              cases hgc : arenaGetConst nodes2' sc with
                              | some p => rcases p with ⟨_, _⟩; simp only [hgc] at h ⊢; split at h <;> (rename_i hcond; cases h; simp [hgc, hcond])
                              | none => simp only [hgc] at h ⊢; split at h <;> (rename_i hcond; cases h; simp [hgc, hcond])
      | ret val =>
          simp only [hbt, symExecTerm] at h ⊢
          cases hvv : vm2[val]? with
          | none => rw [hvv] at h; cases h
          | some _ =>
              cases hvdv : vd2[val]? with
              | none => rw [hvv, hvdv] at h; cases h
              | some bv =>
                  cases bv with
                  | false => rw [hvv, hvdv] at h; cases h
                  | true => simp only [hvv, hvdv] at h ⊢; cases h; exact ⟨rfl, rfl⟩

private theorem symExecInstrs_wf_ext (m : ModuleV2) (f : FunctionV2)
    (paramTys : List IntTy) (effTys : List (Option IntTy)) :
    ∀ is nds vm vd ef nds' vm' vd' ef' dg db dg' db',
      ArenaWF nds →
      ArenaTyped paramTys effTys nds →
      (∀ (k : Nat) (e : SymEffect), ef'[k]? = some e → effTys[k]? = some (symEffectResultTy m e)) →
      (∀ (v : Nat), db[v]? = some true → vd[v]? = some true ∧
        ∃ (sid : Nat) (ty : IntTy) (nd : SymNode), vm[v]? = some sid ∧ sid < nds.length ∧
          f.valueTypes[v]? = some ty ∧ nds[sid]? = some nd ∧ symNodeTy nd = ty) →
      validateBlockInstrs m f is dg db = some (dg', db') →
      symExecInstrs m nds is vm vd ef = some (nds', vm', vd', ef') →
      ArenaWF nds' ∧ ArenaTyped paramTys effTys nds' ∧
      (∀ (v : Nat), db'[v]? = some true → vd'[v]? = some true ∧
        ∃ (sid : Nat) (ty : IntTy) (nd : SymNode), vm'[v]? = some sid ∧ sid < nds'.length ∧
          f.valueTypes[v]? = some ty ∧ nds'[sid]? = some nd ∧ symNodeTy nd = ty) := by
  intro is
  induction is with
  | nil =>
      intro nds vm vd _ nds' vm' vd' _ _ db _ db' hwf htyp _ htymap hv hs
      simp [validateBlockInstrs] at hv; rcases hv with ⟨rfl, rfl⟩
      simp [symExecInstrs] at hs; rcases hs with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨hwf, htyp, htymap⟩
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
              ArenaExt nds n1 → ArenaWF n1 → ArenaTyped paramTys effTys n1 → sid < n1.length →
              n1[sid]? = some nd → symNodeTy nd = ty →
              validateBlockInstrs m f rest (dg.set dst true) (db.set dst true) = some (dg', db') →
              ArenaWF nds' ∧ ArenaTyped paramTys effTys nds' ∧
              (∀ (v : Nat), db'[v]? = some true → vd'[v]? = some true ∧
                ∃ (sid : Nat) (ty : IntTy) (nd : SymNode), vm'[v]? = some sid ∧ sid < nds'.length ∧
                  f.valueTypes[v]? = some ty ∧ nds'[sid]? = some nd ∧ symNodeTy nd = ty) := by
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
                                                        have hPWF := planSymBinary_wf (op := op) (lt := lt) hwf hLLt hRLt ⟨ndL, hndL, htyL⟩ ⟨ndR, hndR, htyR⟩
                                                        unfold mkSymBinary
                                                        cases hpl : planSymBinary nds op lt lsid rsid with
                                                        | existing id =>
                                                            rw [hpl] at hPWF; exact ⟨ArenaExt.refl nds, hwf, hPWF.1, hPWF.2⟩
                                                        | const t c =>
                                                            rw [hpl] at hPWF
                                                            rcases arenaIntern_spec hwf (node := .const t c) hPWF.1 with ⟨hE, hW, hL, hG⟩
                                                            exact ⟨hE, hW, hL, _, hG, hPWF.2⟩
                                                        | reassocConst rop rty base c =>
                                                            rw [hpl] at hPWF
                                                            rcases hPWF with ⟨hres, _, hm, hb, ⟨nb, hnb, htb⟩⟩
                                                            rcases arenaIntern_spec hwf (node := .const rty c) hm with ⟨hE1, hW1, hL1, hG1⟩
                                                            have hb1 : base < (arenaIntern nds (.const rty c)).1.length := Nat.lt_of_lt_of_le hb hE1.1
                                                            have hnb1 : (arenaIntern nds (.const rty c)).1[base]? = some nb := by rw [hE1.2 base hb]; exact hnb
                                                            rcases arenaIntern_spec hW1 (node := .binary rop rty base (arenaIntern nds (.const rty c)).2)
                                                              ⟨hb1, hL1, ⟨nb, hnb1, htb⟩, ⟨_, hG1, rfl⟩⟩ with ⟨hE2, hW2, hL2, hG2⟩
                                                            exact ⟨ArenaExt.trans hE1 hE2, hW2, hL2, _, hG2, hres⟩
                                                        | node op' ty' a b =>
                                                            rw [hpl] at hPWF
                                                            rcases hPWF with ⟨hres, ht0, ha, hb, hta, htb⟩
                                                            subst ht0
                                                            rcases arenaIntern_spec hwf (node := .binary op' ty' a b) ⟨ha, hb, hta, htb⟩ with ⟨hE, hW, hL, hG⟩
                                                            exact ⟨hE, hW, hL, _, hG, hres⟩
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
                                            have hPWF := planSymCast_wf hwf hcv hSLt ⟨ndS, hndS, htyS⟩
                                            unfold mkSymCast
                                            cases hpl : planSymCast nds op st dt ssid with
                                            | existing id => rw [hpl] at hPWF; exact ⟨ArenaExt.refl nds, hwf, hPWF.1, hPWF.2⟩
                                            | const t c =>
                                                rw [hpl] at hPWF
                                                rcases arenaIntern_spec hwf (node := .const t c) hPWF.1 with ⟨hE, hW, hL, hG⟩
                                                exact ⟨hE, hW, hL, _, hG, hPWF.2⟩
                                            | node cop sty dty s =>
                                                rw [hpl] at hPWF
                                                rcases hPWF with ⟨hd, hcv', hsl, hsty⟩; subst hd
                                                rcases arenaIntern_spec hwf (node := .cast cop sty dty s) ⟨hsl, hcv', hsty⟩ with ⟨hE, hW, hL, hG⟩
                                                exact ⟨hE, hW, hL, _, hG, rfl⟩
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

private theorem symExecBlock_wf_ext {m : ModuleV2} {f : FunctionV2} {b : BlockV2}
    {nodes0 nodes2 : List SymNode} {effs : List SymEffect} {term : CanonTerm}
    {defG defG' : List Bool} {effTys : List (Option IntTy)}
    (hWF0 : ArenaWF nodes0)
    (hTyped0 : ArenaTyped (blockParamTys f b.params) effTys nodes0)
    (hEffTys : ∀ (k : Nat) (e : SymEffect), effs[k]? = some e → effTys[k]? = some (symEffectResultTy m e))
    (hDgLen : defG.length = f.valueTypes.length)
    (hValB : validateSingleBlockV2 m f b defG = some defG')
    (hSymB : symExecBlock m f b nodes0 = some (nodes2, effs, term)) :
    ArenaExt nodes0 nodes2 ∧ ArenaWF nodes2 ∧ ArenaTyped (blockParamTys f b.params) effTys nodes2 ∧
    CanonTermWF f nodes2 term := by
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
          have hTermOk : checkBlockTerm m f db2 b.term = true := (ite_some_eq_some hValB).1
          cases hsp : bindBlockSymParams f nodes0 b.params 0 (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length false) with
          | none => simp only [hsp] at hSymB; cases hSymB
          | some s1 =>
              rcases s1 with ⟨nodes1, vm1, vd1⟩; simp only [hsp] at hSymB
              rcases symExecBlockBody_split hSymB with ⟨vm2, vd2, hsi, hts⟩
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
                                    have hqLt : q < f.valueTypes.length := by rw [← hdl]; exact lt_of_getElem?_some hgq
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
              have hExt12 := symExecInstrs_ext m b.instrs nodes1 vm1 vd1 [] nodes2 vm2 vd2 effs hsi
              rcases symExecInstrs_wf_ext m f (blockParamTys f b.params) effTys
                b.instrs nodes1 vm1 vd1 [] nodes2 vm2 vd2 effs dg1 db1 dg2 db2
                hB1.2.wf hB1.2.typed hEffTys
                (fun v hv => by
                  rcases hB1.2.agree v hv with ⟨hvd, sid, ty, _, nd, hvm, hlt, hty, hnd, htynd, _⟩
                  exact ⟨hvd, sid, ty, nd, hvm, hlt, hty, hnd, htynd⟩)
                hvi hsi with ⟨hWF2, hTyped2, hTyMap2⟩
              exact ⟨ArenaExt.trans hB1.1 hExt12, hWF2, hTyped2, canonTermWF_of_symExecTerm hTermOk hts hTyMap2⟩

private theorem bindBlockSymArgs_tyMap (f : FunctionV2) (nodes : List SymNode) :
    ∀ params argSids vm vd defG defB vm' vd' defG' defB',
      params.length = argSids.length →
      vm.length = f.valueTypes.length →
      vd.length = f.valueTypes.length →
      defG.length = f.valueTypes.length →
      defB.length = f.valueTypes.length →
      (∀ (k s p : Nat), argSids[k]? = some s → params[k]? = some p →
        s < nodes.length ∧ ∃ ty nd, f.valueTypes[p]? = some ty ∧ nodes[s]? = some nd ∧ symNodeTy nd = ty) →
      validateBlockParams f.valueTypes.length params defG defB = some (defG', defB') →
      bindBlockSymArgs params argSids vm vd = some (vm', vd') →
      (∀ (v : Nat), defB[v]? = some true → vd[v]? = some true ∧
        ∃ (sid : Nat) (ty : IntTy) (nd : SymNode), vm[v]? = some sid ∧ sid < nodes.length ∧
          f.valueTypes[v]? = some ty ∧ nodes[sid]? = some nd ∧ symNodeTy nd = ty) →
      (∀ (v : Nat), defB'[v]? = some true → vd'[v]? = some true ∧
        ∃ (sid : Nat) (ty : IntTy) (nd : SymNode), vm'[v]? = some sid ∧ sid < nodes.length ∧
          f.valueTypes[v]? = some ty ∧ nodes[sid]? = some nd ∧ symNodeTy nd = ty) := by
  intro params
  induction params with
  | nil =>
      intro argSids vm vd defG defB vm' vd' defG' defB' _ _ _ _ _ _ hVal hSym hAgr
      simp [validateBlockParams] at hVal; rcases hVal with ⟨rfl, rfl⟩
      simp [bindBlockSymArgs] at hSym; rcases hSym with ⟨rfl, rfl⟩
      exact hAgr
  | cons p ps ih =>
      intro argSids vm vd defG defB vm' vd' defG' defB' hLen hvm hvd hdg hdb hArgWF hVal hSym hAgr
      cases argSids with
      | nil => simp at hLen
      | cons s ss =>
          simp only [validateBlockParams, hdg, hdb, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hVal
          cases hgp : defG[p]? with
          | none => rw [hgp] at hVal; cases hVal
          | some bb =>
              cases bb with
              | true => rw [hgp] at hVal; cases hVal
              | false =>
                  rw [hgp] at hVal
                  have hpLt : p < f.valueTypes.length := by rw [← hdg]; exact lt_of_getElem?_some hgp
                  simp only [bindBlockSymArgs, hvm, hvd, hpLt, decide_true, Bool.and_self, ↓reduceIte] at hSym
                  rcases hArgWF 0 s p rfl rfl with ⟨hsLt, ty, nd, hty, hnd, htynd⟩
                  apply ih ss (vm.set p s) (vd.set p true) (defG.set p true) (defB.set p true) vm' vd' defG' defB'
                    (by simp at hLen; exact hLen) (by simp [hvm]) (by simp [hvd]) (by simp [hdg]) (by simp [hdb])
                    (fun k s' p' hs' hp' => hArgWF (k + 1) s' p' hs' hp') hVal hSym
                  intro u hu
                  by_cases hup : u = p
                  · subst u
                    exact ⟨by rw [List.getElem?_set_self (by omega)], s, ty, nd,
                      by rw [List.getElem?_set_self (by omega)], hsLt, hty, hnd, htynd⟩
                  · rw [List.getElem?_set_ne (Ne.symm hup)] at hu
                    rcases hAgr u hu with ⟨hvdu, sid, ty', nd', hvmu, hlt, htyu, hndu, htynd'⟩
                    exact ⟨by rw [List.getElem?_set_ne (Ne.symm hup)]; exact hvdu,
                      sid, ty', nd', by rw [List.getElem?_set_ne (Ne.symm hup)]; exact hvmu,
                      hlt, htyu, hndu, htynd'⟩

private theorem symExecBlockWithArgs_wf_ext {m : ModuleV2} {f : FunctionV2} {b : BlockV2}
    {fi bi : Nat} {nodes0 nodes2 : List SymNode} {argSids : List Nat} {term : CanonTerm}
    {paramTys : List IntTy} {effTys : List (Option IntTy)}
    (hModVal : validateModuleV2 m = true)
    (hf : m.functions[fi]? = some f)
    (hb : f.blocks[bi]? = some b)
    (hWF0 : ArenaWF nodes0)
    (hTyped0 : ArenaTyped paramTys effTys nodes0)
    (hArgsWF : EdgeSargsWF f nodes0 bi argSids)
    (hSym : symExecBlockWithArgs m f b nodes0 argSids = some (nodes2, [], term)) :
    ArenaExt nodes0 nodes2 ∧ ArenaWF nodes2 ∧ ArenaTyped paramTys effTys nodes2 ∧
    CanonTermWF f nodes2 term := by
  have hFuncVal : validateFunctionV2 m f = true := by
    unfold validateModuleV2 at hModVal
    simp only [Bool.and_eq_true, List.all_eq_true] at hModVal
    exact hModVal.2 f (List.mem_of_getElem? hf)
  rcases validateFunctionV2_blocks hFuncVal bi b hb with ⟨dg0, dg', hDgLen, hValB⟩
  unfold validateSingleBlockV2 at hValB
  cases hvp : validateBlockParams f.valueTypes.length b.params dg0 (List.replicate f.valueTypes.length false) with
  | none => simp only [hvp] at hValB; cases hValB
  | some p1 =>
      rcases p1 with ⟨dg1, db1⟩; simp only [hvp] at hValB
      cases hvi : validateBlockInstrs m f b.instrs dg1 db1 with
      | none => simp only [hvi] at hValB; cases hValB
      | some p2 =>
          rcases p2 with ⟨dg2, db2⟩; simp only [hvi] at hValB
          have hTermOk : checkBlockTerm m f db2 b.term = true := (ite_some_eq_some hValB).1
          unfold symExecBlockWithArgs at hSym
          split at hSym
          · cases hSym
          · cases hba : bindBlockSymArgs b.params argSids (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length false) with
            | none => simp only [hba] at hSym; cases hSym
            | some s1 =>
                rcases s1 with ⟨vm1, vd1⟩; simp only [hba] at hSym
                rcases symExecBlockBody_split hSym with ⟨vm2, vd2, hsi, hts⟩
                rcases hArgsWF with ⟨tb, htb, hSLen, hSAll⟩
                rw [hb] at htb; cases htb
                have hTyMap1 := bindBlockSymArgs_tyMap f nodes0 b.params argSids
                  (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length false)
                  dg0 (List.replicate f.valueTypes.length false) vm1 vd1 dg1 db1
                  hSLen.symm (by simp) (by simp) hDgLen (by simp) hSAll hvp hba
                  (fun _ hv => by simp [List.getElem?_replicate] at hv)
                have hExt12 := symExecInstrs_ext m b.instrs nodes0 vm1 vd1 [] nodes2 vm2 vd2 [] hsi
                rcases symExecInstrs_wf_ext m f paramTys effTys b.instrs nodes0 vm1 vd1 [] nodes2 vm2 vd2 []
                  dg1 db1 dg2 db2 hWF0 hTyped0 (fun _ _ h => by cases h) hTyMap1 hvi hsi with ⟨hWF2, hTyped2, hTyMap2⟩
                exact ⟨hExt12, hWF2, hTyped2, canonTermWF_of_symExecTerm hTermOk hts hTyMap2⟩

private theorem bindBlockSymArgs_spec (f : FunctionV2) (paramTys : List IntTy) (effTys : List (Option IntTy))
    (nodes : List SymNode) (allParams effVals : List UInt64) :
    ∀ params argSids vals vm vd env defG defB,
      params.length = argSids.length →
      params.length = vals.length →
      vm.length = f.valueTypes.length →
      vd.length = f.valueTypes.length →
      env.length = f.valueTypes.length →
      defG.length = f.valueTypes.length →
      defB.length = f.valueTypes.length →
      ArenaWF nodes →
      ArenaTyped paramTys effTys nodes →
      (∀ (i : Nat) (ty : IntTy) (w : UInt64), paramTys[i]? = some ty → allParams[i]? = some w → maskVal ty w = w) →
      (∀ (eidx : Nat) (ty : IntTy) (w : UInt64), effTys[eidx]? = some (some ty) → effVals[eidx]? = some w → maskVal ty w = w) →
      (∀ (k s p : Nat) (v : UInt64), argSids[k]? = some s → params[k]? = some p → vals[k]? = some v →
        s < nodes.length ∧ ∃ ty nd, f.valueTypes[p]? = some ty ∧ nodes[s]? = some nd ∧ symNodeTy nd = ty ∧
          evalSym nodes allParams effVals s = some v) →
      ∀ vm' vd' env' defG' defB',
        validateBlockParams f.valueTypes.length params defG defB = some (defG', defB') →
        bindBlockSymArgs params argSids vm vd = some (vm', vd') →
        bindParams.go f.valueTypes params vals env = .ok env' →
        (∀ (v : Nat), defB[v]? = some true →
          vd[v]? = some true ∧
          ∃ (sid : Nat) (ty : IntTy) (val : UInt64) (nd : SymNode),
            vm[v]? = some sid ∧ sid < nodes.length ∧
            f.valueTypes[v]? = some ty ∧
            nodes[sid]? = some nd ∧ symNodeTy nd = ty ∧
            env[v]? = some val ∧ maskVal ty val = val ∧
            evalSym nodes allParams effVals sid = some val) →
        SymEnvRel f paramTys effTys nodes allParams effVals vm' vd' env' defB' := by
  intro params
  induction params with
  | nil =>
      intro argSids vals vm vd env defG defB hLS hLV hvm hvd henv hdg hdb hWF hTyped hPM hEM _
            vm' vd' env' defG' defB' hVal hSym hBind hAgr
      cases vals with
      | cons _ _ => simp at hLV
      | nil =>
          simp [validateBlockParams] at hVal; rcases hVal with ⟨rfl, rfl⟩
          simp [bindBlockSymArgs] at hSym; rcases hSym with ⟨rfl, rfl⟩
          simp [bindParams.go] at hBind; cases hBind
          exact ⟨hvm, hvd, henv, hdb, hWF, hTyped, hPM, hEM, hAgr⟩
  | cons p ps ih =>
      intro argSids vals vm vd env defG defB hLS hLV hvm hvd henv hdg hdb hWF hTyped hPM hEM hArgEv
            vm' vd' env' defG' defB' hVal hSym hBind hAgr
      cases argSids with
      | nil => simp at hLS
      | cons s ss =>
          cases vals with
          | nil => simp at hLV
          | cons v vs =>
              simp only [validateBlockParams, hdg, hdb, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hVal
              cases hgp : defG[p]? with
              | none => rw [hgp] at hVal; cases hVal
              | some bb =>
                  cases bb with
                  | true => rw [hgp] at hVal; cases hVal
                  | false =>
                      rw [hgp] at hVal
                      have hpLt : p < f.valueTypes.length := by rw [← hdg]; exact lt_of_getElem?_some hgp
                      simp only [bindBlockSymArgs, hvm, hvd, hpLt, decide_true, Bool.and_self, ↓reduceIte] at hSym
                      rcases hArgEv 0 s p v rfl rfl rfl with ⟨hsLt, ty, nd, hty, hnd, htynd, hevs⟩
                      simp only [bindParams.go, henv, hpLt, ↓reduceIte, hty] at hBind
                      have hvmask : maskVal ty v = v := by
                        have hpm' : ∀ (idx : Nat) (ty0 : IntTy) (w : UInt64), allParams[idx]? = some w → (∃ (j : Nat), nodes[j]? = some (SymNode.param idx ty0)) → maskVal ty0 w = w := by
                          intro idx ty0 w hw ⟨j, hj⟩; exact hPM idx ty0 w (hTyped.1 j idx ty0 hj) hw
                        have hem' : ∀ (eidx : Nat) (ty0 : IntTy) (w : UInt64), effVals[eidx]? = some w → (∃ (j : Nat), nodes[j]? = some (SymNode.effectVal eidx ty0)) → maskVal ty0 w = w := by
                          intro eidx ty0 w hw ⟨j, hj⟩; exact hEM eidx ty0 w (hTyped.2 j eidx ty0 hj) hw
                        have hm := evalSym_masked hWF (s + 1) s nd v hnd hpm' hem' hevs
                        rwa [htynd] at hm
                      apply ih ss vs (vm.set p s) (vd.set p true) (env.set p (maskVal ty v))
                        (defG.set p true) (defB.set p true)
                        (by simp at hLS; exact hLS) (by simp at hLV; exact hLV)
                        (by simp [hvm]) (by simp [hvd]) (by simp [henv]) (by simp [hdg]) (by simp [hdb])
                        hWF hTyped hPM hEM (fun k s' p' v' hs' hp' hv' => hArgEv (k + 1) s' p' v' hs' hp' hv')
                        vm' vd' env' defG' defB' hVal hSym hBind
                      intro u hu
                      by_cases hup : u = p
                      · subst u
                        refine ⟨by rw [List.getElem?_set_self (by omega)],
                          s, ty, maskVal ty v, nd,
                          by rw [List.getElem?_set_self (by omega)], hsLt, hty, hnd, htynd,
                          by rw [List.getElem?_set_self (by omega)], maskVal_idem ty v, ?_⟩
                        rw [hvmask]; exact hevs
                      · rw [List.getElem?_set_ne (Ne.symm hup)] at hu
                        rcases hAgr u hu with ⟨hvdu, sid, ty', val, nd', hvmu, hlt, htyu, hndu, htynd', henvu, hmval, hevu⟩
                        exact ⟨by rw [List.getElem?_set_ne (Ne.symm hup)]; exact hvdu,
                          sid, ty', val, nd', by rw [List.getElem?_set_ne (Ne.symm hup)]; exact hvmu,
                          hlt, htyu, hndu, htynd',
                          by rw [List.getElem?_set_ne (Ne.symm hup)]; exact henvu, hmval, hevu⟩

private theorem evalBlock_eq_runSymBlock (w : Nat → Nat) (tFi tBi : Nat) {m : ModuleV2} {f : FunctionV2} {b : BlockV2}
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
      runSymBlockPeak w m f fi nodesFinal (maskParamList f b.params vals) term fuel mem [] effs ∧
    evalV2CoreVisits m tFi tBi fuel mem (.block fi bi env0) =
      ((fi == tFi && bi == tBi) ||
        runSymBlockVisits m f fi tFi tBi nodesFinal (maskParamList f b.params vals) term fuel mem [] effs) := by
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
          have hTermOk : checkBlockTerm m f db2 b.term = true := (ite_some_eq_some hValB).1
          cases hsp : bindBlockSymParams f nodes0 b.params 0 (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length false) with
          | none => simp only [hsp] at hSymB; cases hSymB
          | some s1 =>
              rcases s1 with ⟨nodes1, vm1, vd1⟩; simp only [hsp] at hSymB
              rcases symExecBlockBody_split hSymB with ⟨vm2, vd2, hsi, hTS⟩
              unfold bindParams at hBind
              split at hBind
              · cases hBind
              · rename_i hLenNotNe
                have hLenEq : b.params.length = vals.length := by simp at hLenNotNe; exact hLenNotNe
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
                                      have hqLt : q < f.valueTypes.length := by rw [← hdl]; exact lt_of_getElem?_some hgq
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
                unfold evalV2Core evalV2CorePeak evalV2CoreVisits
                simp only [hf, hb]
                have hIns := evalInstrs_eq_runSymBlock w tFi tBi m f b fi bi (blockParamTys f b.params) effTys hf hb hModVal
                  b.instrs nodes1 nodes2 vm1 vd1 vm2 vd2 env0 dg1 db1 dg2 db2 [] effs
                  (maskParamList f b.params vals) [] fuel mem term nodesFinal
                  (fun _ => rfl) (by simpa using hEffTys) hvi hTermOk (by simpa using hsi) hTS hB1.2 hExtF hWFF
                exact ⟨hIns.1, hIns.2.1, congrArg (_ || ·) hIns.2.2⟩

private theorem evalSymList_getElem {nodes : List SymNode} {params effVals : List UInt64} :
    ∀ sargs vals, evalSymList nodes params effVals sargs = some vals →
      vals.length = sargs.length ∧
      ∀ (k s : Nat) (v : UInt64), sargs[k]? = some s → vals[k]? = some v → evalSym nodes params effVals s = some v
  | [], vals, h => by simp [evalSymList] at h; subst h; exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | s :: ss, vals, h => by
      simp only [evalSymList] at h
      cases h1 : evalSym nodes params effVals s with
      | none => rw [h1] at h; cases h
      | some v =>
          cases h2 : evalSymList nodes params effVals ss with
          | none => rw [h1, h2] at h; cases h
          | some vs =>
              rw [h1, h2] at h; cases h
              rcases evalSymList_getElem ss vs h2 with ⟨hlen, hall⟩
              refine ⟨by simp [hlen], fun k s' v' hs' hv' => ?_⟩
              cases k with
              | zero => simp at hs' hv'; subst hs' hv'; exact h1
              | succ k' => exact hall k' s' v' hs' hv'

private theorem evalBlockWithArgs_eq_runSymBlock (w : Nat → Nat) (tFi tBi : Nat) {m : ModuleV2} {f : FunctionV2} {b : BlockV2}
    {fi bi : Nat} {nodes0 nodes2 nodesFinal : List SymNode}
    {argSids : List Nat} {term : CanonTerm} {paramTys : List IntTy} {effTys : List (Option IntTy)}
    {allParams effVals vals : List UInt64} {env0 : List UInt64} {fuel : Nat} {mem : List UInt8}
    (hModVal : validateModuleV2 m = true)
    (hf : m.functions[fi]? = some f)
    (hb : f.blocks[bi]? = some b)
    (hWF0 : ArenaWF nodes0)
    (hTyped0 : ArenaTyped paramTys effTys nodes0)
    (hPM : ∀ (i : Nat) (ty : IntTy) (w : UInt64), paramTys[i]? = some ty → allParams[i]? = some w → maskVal ty w = w)
    (hEM : ∀ (eidx : Nat) (ty : IntTy) (w : UInt64), effTys[eidx]? = some (some ty) → effVals[eidx]? = some w → maskVal ty w = w)
    (hArgsWF : EdgeSargsWF f nodes0 bi argSids)
    (hArgsEv : evalSymList nodes0 allParams effVals argSids = some vals)
    (hSymB : symExecBlockWithArgs m f b nodes0 argSids = some (nodes2, [], term))
    (hExtF : ArenaExt nodes2 nodesFinal)
    (hWFF : ArenaWF nodesFinal)
    (hBind : bindParams f.valueTypes.length f.valueTypes b.params vals = .ok env0) :
    evalV2Core m fuel mem (.block fi bi env0) =
      runSymBlock m f fi nodesFinal allParams term fuel mem effVals [] ∧
    evalV2CorePeak w m fuel mem (.block fi bi env0) =
      runSymBlockPeak w m f fi nodesFinal allParams term fuel mem effVals [] ∧
    evalV2CoreVisits m tFi tBi fuel mem (.block fi bi env0) =
      ((fi == tFi && bi == tBi) ||
        runSymBlockVisits m f fi tFi tBi nodesFinal allParams term fuel mem effVals []) := by
  have hFuncVal : validateFunctionV2 m f = true := by
    unfold validateModuleV2 at hModVal
    simp only [Bool.and_eq_true, List.all_eq_true] at hModVal
    exact hModVal.2 f (List.mem_of_getElem? hf)
  rcases validateFunctionV2_blocks hFuncVal bi b hb with ⟨defG, defG', hDgLen, hValB⟩
  unfold validateSingleBlockV2 at hValB
  cases hvp : validateBlockParams f.valueTypes.length b.params defG (List.replicate f.valueTypes.length false) with
  | none => simp only [hvp] at hValB; cases hValB
  | some p1 =>
      rcases p1 with ⟨dg1, db1⟩; simp only [hvp] at hValB
      cases hvi : validateBlockInstrs m f b.instrs dg1 db1 with
      | none => simp only [hvi] at hValB; cases hValB
      | some p2 =>
          rcases p2 with ⟨dg2, db2⟩; simp only [hvi] at hValB
          have hTermOk : checkBlockTerm m f db2 b.term = true := (ite_some_eq_some hValB).1
          unfold symExecBlockWithArgs at hSymB
          split at hSymB
          · cases hSymB
          · cases hba : bindBlockSymArgs b.params argSids (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length false) with
            | none => simp only [hba] at hSymB; cases hSymB
            | some s1 =>
                rcases s1 with ⟨vm1, vd1⟩; simp only [hba] at hSymB
                rcases symExecBlockBody_split hSymB with ⟨vm2, vd2, hsi, hTS⟩
                rcases hArgsWF with ⟨tb, htb, hSLen, hSAll⟩
                rw [hb] at htb; cases htb
                rcases evalSymList_getElem argSids vals hArgsEv with ⟨hVLen, hVAll⟩
                unfold bindParams at hBind
                split at hBind
                · cases hBind
                · have hRel1 := bindBlockSymArgs_spec f paramTys effTys nodes0 allParams effVals
                    b.params argSids vals
                    (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length false)
                    (List.replicate f.valueTypes.length 0) defG (List.replicate f.valueTypes.length false)
                    hSLen.symm (by omega) (by simp) (by simp) (by simp) hDgLen (by simp)
                    hWF0 hTyped0 hPM hEM
                    (fun k s p v hs hp hv => by
                      rcases hSAll k s p hs hp with ⟨hsl, ty, nd, hty, hnd, htynd⟩
                      exact ⟨hsl, ty, nd, hty, hnd, htynd, hVAll k s v hs hv⟩)
                    vm1 vd1 env0 dg1 db1 hvp hba hBind
                    (fun _ hv => by simp [List.getElem?_replicate] at hv)
                  unfold evalV2Core evalV2CorePeak evalV2CoreVisits
                  simp only [hf, hb]
                  have hIns := evalInstrs_eq_runSymBlock w tFi tBi m f b fi bi paramTys effTys hf hb hModVal
                    b.instrs nodes0 nodes2 vm1 vd1 vm2 vd2 env0 dg1 db1 dg2 db2 [] []
                    allParams effVals fuel mem term nodesFinal
                    (fun hne => absurd rfl hne) (fun _ _ h => by cases h)
                    hvi hTermOk (by simpa using hsi) hTS hRel1 hExtF hWFF
                  exact ⟨hIns.1, hIns.2.1, congrArg (_ || ·) hIns.2.2⟩

private theorem resolveEdgeHops_wf_ext {origM : ModuleV2} {origF : FunctionV2} {fcert : OptFuncCert}
    {fi : Nat} {paramTys : List IntTy} {effTys : List (Option IntTy)}
    (hModVal : validateModuleV2 origM = true)
    (hf : origM.functions[fi]? = some origF) :
    ∀ hops nodes target sargs nodes' destOrig destSargs,
      ArenaWF nodes →
      ArenaTyped paramTys effTys nodes →
      EdgeSargsWF origF nodes target sargs →
      resolveEdgeHops origM origF fcert nodes target sargs hops = some (nodes', destOrig, destSargs) →
      ArenaExt nodes nodes' ∧ ArenaWF nodes' ∧ ArenaTyped paramTys effTys nodes' ∧
      EdgeSargsWF origF nodes' destOrig destSargs := by
  intro hops
  induction hops with
  | nil =>
      intro nodes target sargs nodes' destOrig destSargs hWF hTyped hE hRes
      simp [resolveEdgeHops] at hRes
      rcases hRes with ⟨rfl, rfl, rfl⟩
      exact ⟨ArenaExt.refl nodes, hWF, hTyped, hE⟩
  | cons hop rest ih =>
      intro nodes target sargs nodes' destOrig destSargs hWF hTyped hE hRes
      simp only [resolveEdgeHops] at hRes
      split at hRes
      · cases hRes
      · rename_i hne
        have htEq : target = hop := by
          cases hb : (target != hop) with
          | true => exact absurd hb hne
          | false => exact bne_eq_false_iff_eq.mp hb
        subst htEq
        cases hhb : origF.blocks[target]? with
        | none => simp only [hhb] at hRes; cases hRes
        | some hopB =>
            cases hrl : fcert.blocks[target]? with
            | none => simp only [hhb, hrl] at hRes; cases hRes
            | some rule =>
                simp only [hhb, hrl] at hRes
                split at hRes
                · cases hRes
                · cases hsym : symExecBlockWithArgs origM origF hopB nodes sargs with
                  | none => simp only [hsym] at hRes; cases hRes
                  | some sr =>
                      rcases sr with ⟨nodes1, hopEffs, hopTerm⟩
                      simp only [hsym] at hRes
                      cases hopEffs with
                      | cons _ _ => cases hRes
                      | nil =>
                          cases hopTerm with
                          | ret _ | trap | brIf _ _ _ _ _ => cases hRes
                          | jump nextT nextArgs =>
                              rcases symExecBlockWithArgs_wf_ext hModVal hf hhb hWF hTyped hE hsym with
                                ⟨hExt1, hWF1, hTyped1, hCTWF1⟩
                              rcases ih nodes1 nextT nextArgs nodes' destOrig destSargs hWF1 hTyped1 hCTWF1 hRes with
                                ⟨hExt2, hWF2, hTyped2, hE2⟩
                              exact ⟨ArenaExt.trans hExt1 hExt2, hWF2, hTyped2, hE2⟩

private theorem remapOrigTerm_wf_ext {origM : ModuleV2} {origF : FunctionV2} {fcert : OptFuncCert}
    {fi : Nat} {paramTys : List IntTy} {effTys : List (Option IntTy)}
    {nodes nodes' : List SymNode} {origTerm mappedTerm : CanonTerm} {h1 h2 : List Nat}
    (hModVal : validateModuleV2 origM = true)
    (hf : origM.functions[fi]? = some origF)
    (hWF : ArenaWF nodes)
    (hTyped : ArenaTyped paramTys effTys nodes)
    (hCTWF : CanonTermWF origF nodes origTerm)
    (hRemap : remapOrigTerm origM origF fcert nodes origTerm h1 h2 = some (nodes', mappedTerm)) :
    ArenaExt nodes nodes' ∧ ArenaWF nodes' ∧ ArenaTyped paramTys effTys nodes' := by
  cases origTerm with
  | trap =>
      simp only [remapOrigTerm] at hRemap
      split at hRemap
      · cases hRemap; exact ⟨ArenaExt.refl nodes, hWF, hTyped⟩
      · cases hRemap
  | ret val =>
      simp only [remapOrigTerm] at hRemap
      split at hRemap
      · cases hRemap; exact ⟨ArenaExt.refl nodes, hWF, hTyped⟩
      · cases hRemap
  | jump target args =>
      simp only [remapOrigTerm] at hRemap
      split at hRemap
      · cases hRemap
      · cases hr : resolveEdgeHops origM origF fcert nodes target args h1 with
        | none => simp only [hr] at hRemap; cases hRemap
        | some r =>
            rcases r with ⟨nodes1, destOrig, destArgs⟩
            simp only [hr] at hRemap
            cases hl : lookupLiveOptBlock fcert destOrig with
            | none => simp only [hl] at hRemap; cases hRemap
            | some _ =>
                simp only [hl] at hRemap; cases hRemap
                rcases resolveEdgeHops_wf_ext hModVal hf h1 nodes target args nodes' destOrig destArgs hWF hTyped hCTWF hr with
                  ⟨hExt, hWF1, hTyped1, _⟩
                exact ⟨hExt, hWF1, hTyped1⟩
  | brIf cond tt ta et ea =>
      simp only [remapOrigTerm] at hRemap
      rcases hCTWF with ⟨_, hWT, hWE⟩
      cases hr1 : resolveEdgeHops origM origF fcert nodes tt ta h1 with
      | none => simp only [hr1] at hRemap; cases hRemap
      | some r1 =>
          rcases r1 with ⟨nodes1, ttOrig, ttArgs⟩
          simp only [hr1] at hRemap
          cases hl1 : lookupLiveOptBlock fcert ttOrig with
          | none => simp only [hl1] at hRemap; cases hRemap
          | some _ =>
              simp only [hl1] at hRemap
              rcases resolveEdgeHops_wf_ext hModVal hf h1 nodes tt ta nodes1 ttOrig ttArgs hWF hTyped hWT hr1 with
                ⟨hExt1, hWF1, hTyped1, _⟩
              cases hr2 : resolveEdgeHops origM origF fcert nodes1 et ea h2 with
              | none => simp only [hr2] at hRemap; cases hRemap
              | some r2 =>
                  rcases r2 with ⟨nodes2, etOrig, etArgs⟩
                  simp only [hr2] at hRemap
                  cases hl2 : lookupLiveOptBlock fcert etOrig with
                  | none => simp only [hl2] at hRemap; cases hRemap
                  | some _ =>
                      simp only [hl2] at hRemap
                      rcases resolveEdgeHops_wf_ext hModVal hf h2 nodes1 et ea nodes2 etOrig etArgs hWF1 hTyped1
                        (EdgeSargsWF_mono hExt1 hWE) hr2 with ⟨hExt2, hWF2, hTyped2, _⟩
                      split at hRemap <;> (cases hRemap; exact ⟨ArenaExt.trans hExt1 hExt2, hWF2, hTyped2⟩)

private theorem resolveEdgeHops_sound (w : Nat → Nat) {origM : ModuleV2} {origF : FunctionV2}
    {fcert : OptFuncCert} {fi : Nat} {paramTys : List IntTy} {effTys : List (Option IntTy)}
    {allParams effVals : List UInt64} {nodesFinal : List SymNode}
    (hModVal : validateModuleV2 origM = true)
    (hf : origM.functions[fi]? = some origF)
    (hWFF : ArenaWF nodesFinal)
    (hPM : ∀ (i : Nat) (ty : IntTy) (v : UInt64), paramTys[i]? = some ty → allParams[i]? = some v → maskVal ty v = v)
    (hEM : ∀ (eidx : Nat) (ty : IntTy) (v : UInt64), effTys[eidx]? = some (some ty) → effVals[eidx]? = some v → maskVal ty v = v) :
    ∀ hops nodes target sargs nodes' destOrig destSargs fuel mem startVals tbStart envStart retVal finalMem rem,
      ArenaWF nodes →
      ArenaTyped paramTys effTys nodes →
      EdgeSargsWF origF nodes target sargs →
      resolveEdgeHops origM origF fcert nodes target sargs hops = some (nodes', destOrig, destSargs) →
      ArenaExt nodes' nodesFinal →
      evalSymList nodes allParams effVals sargs = some startVals →
      origF.blocks[target]? = some tbStart →
      bindParams origF.valueTypes.length origF.valueTypes tbStart.params startVals = .ok envStart →
      evalV2Core origM fuel mem (.block fi target envStart) = .ok (retVal, finalMem, rem) →
      hops.length ≤ fuel ∧
      ∃ tbDest destVals envDest,
        origF.blocks[destOrig]? = some tbDest ∧
        evalSymList nodesFinal allParams effVals destSargs = some destVals ∧
        bindParams origF.valueTypes.length origF.valueTypes tbDest.params destVals = .ok envDest ∧
        evalV2Core origM (fuel - hops.length) mem (.block fi destOrig envDest) = .ok (retVal, finalMem, rem) ∧
        evalV2CorePeak w origM fuel mem (.block fi target envStart) =
          evalV2CorePeak w origM (fuel - hops.length) mem (.block fi destOrig envDest) := by
  intro hops
  induction hops with
  | nil =>
      intro nodes target sargs nodes' destOrig destSargs fuel mem startVals tbStart envStart retVal finalMem rem
            hWF _ hE hRes hExtF hEv hTb hBind hEval
      simp [resolveEdgeHops] at hRes
      rcases hRes with ⟨rfl, rfl, rfl⟩
      rcases hE with ⟨tb0, htb0, hSLen, hSAll⟩
      have hSLt : ∀ s ∈ sargs, s < nodes.length := by
        intro s hs
        rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
        have hkp : k < tb0.params.length := by omega
        exact (hSAll k sargs[k] tb0.params[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkp)).1
      refine ⟨Nat.zero_le _, tbStart, startVals, envStart, hTb, ?_, hBind, by simpa using hEval, by simp⟩
      rw [evalSymList_ext hWF hExtF sargs hSLt]; exact hEv
  | cons hop rest ih =>
      intro nodes target sargs nodes' destOrig destSargs fuel mem startVals tbStart envStart retVal finalMem rem
            hWF hTyped hE hRes hExtF hEv hTb hBind hEval
      simp only [resolveEdgeHops] at hRes
      split at hRes
      · cases hRes
      · rename_i hne
        have htEq : target = hop := by
          cases hb : (target != hop) with
          | true => exact absurd hb hne
          | false => exact bne_eq_false_iff_eq.mp hb
        subst htEq
        rw [hTb] at hRes
        cases hrl : fcert.blocks[target]? with
        | none => simp only [hrl] at hRes; cases hRes
        | some rule =>
            simp only [hrl] at hRes
            split at hRes
            · cases hRes
            · cases hsym : symExecBlockWithArgs origM origF tbStart nodes sargs with
              | none => simp only [hsym] at hRes; cases hRes
              | some sr =>
                  rcases sr with ⟨nodes1, hopEffs, hopTerm⟩
                  simp only [hsym] at hRes
                  cases hopEffs with
                  | cons _ _ => cases hRes
                  | nil =>
                      cases hopTerm with
                      | ret _ | trap | brIf _ _ _ _ _ => cases hRes
                      | jump nextT nextArgs =>
                          rcases symExecBlockWithArgs_wf_ext hModVal hf hTb hWF hTyped hE hsym with
                            ⟨hExt1, hWF1, hTyped1, hCTWF1⟩
                          rcases resolveEdgeHops_wf_ext hModVal hf rest nodes1 nextT nextArgs nodes' destOrig destSargs
                            hWF1 hTyped1 hCTWF1 hRes with ⟨hExt2, _, _, _⟩
                          have hExt1F : ArenaExt nodes1 nodesFinal := ArenaExt.trans hExt2 hExtF
                          have hStepEv := evalBlockWithArgs_eq_runSymBlock w 0 0 hModVal hf hTb hWF hTyped hPM hEM hE hEv hsym hExt1F hWFF hBind (fuel := fuel) (mem := mem)
                          rw [hStepEv.1] at hEval
                          cases fuel with
                          | zero => simp [runSymBlock] at hEval
                          | succ fuel' =>
                              simp only [runSymBlock] at hEval
                              cases htbN : origF.blocks[nextT]? with
                              | none => simp only [htbN] at hEval; cases hEval
                              | some tbNext =>
                                  simp only [htbN] at hEval
                                  cases hevN : evalSymList nodesFinal allParams effVals nextArgs with
                                  | none => simp only [hevN] at hEval; cases hEval
                                  | some nextVals =>
                                      simp only [hevN] at hEval
                                      cases hbpN : bindParams origF.valueTypes.length origF.valueTypes tbNext.params nextVals with
                                      | error _ => simp only [hbpN] at hEval; cases hEval
                                      | ok envNext =>
                                          simp only [hbpN] at hEval
                                          have hNextLt : ∀ s ∈ nextArgs, s < nodes1.length := by
                                            rcases hCTWF1 with ⟨tb0, _, hSLen, hSAll⟩
                                            intro s hs
                                            rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
                                            have hkp : k < tb0.params.length := by omega
                                            exact (hSAll k nextArgs[k] tb0.params[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkp)).1
                                          have hevN1 : evalSymList nodes1 allParams effVals nextArgs = some nextVals := by
                                            rwa [evalSymList_ext hWF1 hExt1F nextArgs hNextLt] at hevN
                                          rcases ih nodes1 nextT nextArgs nodes' destOrig destSargs fuel' mem nextVals tbNext envNext retVal finalMem rem
                                            hWF1 hTyped1 hCTWF1 hRes hExtF hevN1 htbN hbpN hEval with
                                            ⟨hRestLe, tbDest, destVals, envDest, hTbD, hEvD, hBpD, hEvalD, hPeakD⟩
                                          have hPeakStep : evalV2CorePeak w origM (fuel' + 1) mem (.block fi target envStart) =
                                              evalV2CorePeak w origM fuel' mem (.block fi nextT envNext) := by
                                            rw [hStepEv.2.1]
                                            simp [runSymBlockPeak, htbN, hevN, hbpN]
                                          refine ⟨by simp; omega, tbDest, destVals, envDest, hTbD, hEvD, hBpD, ?_, ?_⟩
                                          · simpa [Nat.succ_sub_succ] using hEvalD
                                          · rw [hPeakStep]; simpa [Nat.succ_sub_succ] using hPeakD

private theorem validateOptBlocksAt_getElem (origM : ModuleV2) (origF : FunctionV2)
    (optM : ModuleV2) (optF : FunctionV2) (fcert : OptFuncCert) :
    ∀ (base : Nat) (rules : List OptBlockRule),
      validateOptBlocksAt origM origF optM optF fcert base rules = true →
      ∀ (k : Nat) (rule : OptBlockRule),
        rules[k]? = some rule →
        validateOptBlockRule origM origF optM optF fcert (base + k) rule = true
  | _, [], _, _, _, hk => by cases hk
  | base, r :: rest, h, k, rule, hk => by
      simp only [validateOptBlocksAt, Bool.and_eq_true] at h
      cases k with
      | zero => simp at hk; subst hk; simpa using h.1
      | succ k' =>
          have hih := validateOptBlocksAt_getElem origM origF optM optF fcert (base + 1) rest h.2 k' rule hk
          simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hih

/-- Helper extracting per-function and per-block witness validation facts from `validateIrOpt`. -/
private structure ValidOptRel (orig opt : ModuleV2) (cert : OptCert) : Prop where
  valOrig  : validateModuleV2 orig = true
  valOpt   : validateModuleV2 opt = true
  memSize  : orig.memSize = opt.memSize
  entry    : orig.entryFunc = opt.entryFunc
  funcsLen : orig.functions.length = opt.functions.length
  certLen  : cert.funcs.length = orig.functions.length
  funcRel  : ∀ (fi : Nat) (origF optF : FunctionV2) (fcert : OptFuncCert),
      orig.functions[fi]? = some origF →
      opt.functions[fi]? = some optF →
      cert.funcs[fi]? = some fcert →
      origF.paramCount = optF.paramCount ∧
      origF.retTy = optF.retTy ∧
      fcert.blocks.length = origF.blocks.length ∧
      origF.blocks.length > 0 ∧
      optF.blocks.length > 0 ∧
      (∃ h1 h2, fcert.blocks[0]? = some (.live 0 h1 h2)) ∧
      (∀ (bi : Nat) (rule : OptBlockRule),
        fcert.blocks[bi]? = some rule →
        validateOptBlockRule orig origF opt optF fcert bi rule = true)

private theorem validOptRel_of_validateIrOpt {orig opt : ModuleV2} {cert : OptCert}
    (h : validateIrOpt orig opt cert = true) : ValidOptRel orig opt cert := by
  unfold validateIrOpt at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hvo, hvopt⟩, hmem⟩, hent⟩, hflen⟩, hclen⟩, hfall⟩
  refine ⟨hvo, hvopt, hmem, hent, hflen, hclen, ?_⟩
  intro fi origF optF fcert hof hopf hcf
  have hfiLt : fi < orig.functions.length := lt_of_getElem?_some hof
  have hfiLt2 : fi < opt.functions.length := by omega
  have hfiLt3 : fi < cert.funcs.length := by omega
  have hmemF : ((origF, optF), fcert) ∈ (orig.functions.zip opt.functions).zip cert.funcs := by
    rw [List.mem_iff_getElem]
    refine ⟨fi, by simp; omega, ?_⟩
    have h1 : orig.functions[fi] = origF := by
      have := List.getElem?_eq_getElem hfiLt; rw [this] at hof; cases hof; rfl
    have h2 : opt.functions[fi] = optF := by
      have := List.getElem?_eq_getElem hfiLt2; rw [this] at hopf; cases hopf; rfl
    have h3 : cert.funcs[fi] = fcert := by
      have := List.getElem?_eq_getElem hfiLt3; rw [this] at hcf; cases hcf; rfl
    simp [h1, h2, h3]
  have hfAll := hfall ((origF, optF), fcert) hmemF
  simp only at hfAll
  rcases hfAll with ⟨⟨⟨⟨⟨⟨hpc, hrt⟩, hblen⟩, hOEmpty⟩, hPEmpty⟩, hEntry⟩, hAt⟩
  have hOLen : origF.blocks.length > 0 := by
    cases hb : origF.blocks with
    | nil => simp [hb] at hOEmpty
    | cons _ _ => simp
  have hPLen : optF.blocks.length > 0 := by
    cases hb : optF.blocks with
    | nil => simp [hb] at hPEmpty
    | cons _ _ => simp
  have hEntryEx : ∃ h1 h2, fcert.blocks[0]? = some (.live 0 h1 h2) := by
    cases h0 : fcert.blocks[0]? with
    | none => simp [h0] at hEntry
    | some r =>
        rw [h0] at hEntry; dsimp only at hEntry
        cases r with
        | dead | foldedTrampoline => simp [isEntryRuleOk] at hEntry
        | live ob h1 h2 =>
            simp only [isEntryRuleOk, beq_iff_eq] at hEntry
            subst hEntry; exact ⟨h1, h2, rfl⟩
  refine ⟨hpc, hrt, hblen, hOLen, hPLen, hEntryEx, ?_⟩
  intro bi rule hbr
  have := validateOptBlocksAt_getElem orig origF opt optF fcert 0 fcert.blocks hAt bi rule hbr
  simpa using this

private theorem lookupLiveOptBlock_some {fcert : OptFuncCert} {bi ob : Nat}
    (h : lookupLiveOptBlock fcert bi = some ob) :
    ∃ h1 h2, fcert.blocks[bi]? = some (.live ob h1 h2) := by
  unfold lookupLiveOptBlock at h
  cases hb : fcert.blocks[bi]? with
  | none => rw [hb] at h; cases h
  | some r =>
      rw [hb] at h
      cases r with
      | dead | foldedTrampoline => cases h
      | live ob' h1 h2 => cases h; exact ⟨h1, h2, rfl⟩

/-- Forward bounded-fuel simulation of `runSymBlock` and exact peak equality across a validated
    live block pair `(origTerm, optTerm)` related by `remapOrigTerm`, with `fuelOrig ≤ fuelOpt`. -/
private theorem runSymBlock_sim (w : Nat → Nat) {orig opt : ModuleV2} {cert : OptCert}
    (hRel : ValidOptRel orig opt cert)
    {fi : Nat} {origF optF : FunctionV2} {fcert : OptFuncCert}
    (hof : orig.functions[fi]? = some origF)
    (hopf : opt.functions[fi]? = some optF)
    (hcf : cert.funcs[fi]? = some fcert)
    {paramTys : List IntTy} {effTys : List (Option IntTy)}
    {nodes1 nodes2 nodes3 : List SymNode}
    {params : List UInt64} {origTerm optTerm : CanonTerm} {h1 h2 : List Nat}
    (hWF1 : ArenaWF nodes1)
    (hTyped1 : ArenaTyped paramTys effTys nodes1)
    (hCTWF1 : CanonTermWF origF nodes1 origTerm)
    (hRemap : remapOrigTerm orig origF fcert nodes1 origTerm h1 h2 = some (nodes2, optTerm))
    (hExt12 : ArenaExt nodes1 nodes2)
    (hExt23 : ArenaExt nodes2 nodes3)
    (hWF3 : ArenaWF nodes3)
    (hPM : ∀ (i : Nat) (ty : IntTy) (v : UInt64), paramTys[i]? = some ty → params[i]? = some v → maskVal ty v = v) :
    ∀ remEffs fuelOrig fuelOpt mem effVals retVal finalMem remOrig,
      fuelOrig ≤ fuelOpt →
      (∀ (eidx : Nat) (ty : IntTy) (v : UInt64), effTys[eidx]? = some (some ty) → effVals[eidx]? = some v → maskVal ty v = v) →
      (∀ (k : Nat) (e : SymEffect), remEffs[k]? = some e → effTys[effVals.length + k]? = some (symEffectResultTy orig e)) →
      (∀ (fO' fP' : Nat), fO' < fuelOrig → fO' ≤ fP' →
        ∀ (fi' biO' biP' : Nat) (origF' optF' : FunctionV2) (fcert' : OptFuncCert)
          (origB' : BlockV2) (vals' : List UInt64) (mem' : List UInt8)
          (envO' : List UInt64) (rv' : UInt64) (fm' : List UInt8) (rmO' : Nat) (lh1 lh2 : List Nat),
          orig.functions[fi']? = some origF' →
          opt.functions[fi']? = some optF' →
          cert.funcs[fi']? = some fcert' →
          fcert'.blocks[biO']? = some (.live biP' lh1 lh2) →
          origF'.blocks[biO']? = some origB' →
          bindParams origF'.valueTypes.length origF'.valueTypes origB'.params vals' = .ok envO' →
          evalV2Core orig fO' mem' (.block fi' biO' envO') = .ok (rv', fm', rmO') →
          ∃ optB' envP' rmP',
            optF'.blocks[biP']? = some optB' ∧
            bindParams optF'.valueTypes.length optF'.valueTypes optB'.params vals' = .ok envP' ∧
            rmO' ≤ rmP' ∧
            evalV2Core opt fP' mem' (.block fi' biP' envP') = .ok (rv', fm', rmP') ∧
            evalV2CorePeak w opt fP' mem' (.block fi' biP' envP') =
              evalV2CorePeak w orig fO' mem' (.block fi' biO' envO')) →
      runSymBlock orig origF fi nodes3 params origTerm fuelOrig mem effVals remEffs = .ok (retVal, finalMem, remOrig) →
      ∃ remOpt,
        remOrig ≤ remOpt ∧
        runSymBlock opt optF fi nodes3 params optTerm fuelOpt mem effVals remEffs = .ok (retVal, finalMem, remOpt) ∧
        runSymBlockPeak w opt optF fi nodes3 params optTerm fuelOpt mem effVals remEffs =
          runSymBlockPeak w orig origF fi nodes3 params origTerm fuelOrig mem effVals remEffs := by
  rcases hRel.funcRel fi origF optF fcert hof hopf hcf with ⟨_, hRetEq, _, _, _, _, _⟩
  intro remEffs
  induction remEffs with
  | nil =>
      intro fuelOrig fuelOpt mem effVals retVal finalMem remOrig hFLe hEM _ hIH hRun
      cases origTerm with
      | trap =>
          simp only [remapOrigTerm] at hRemap
          split at hRemap
          · cases hRemap
            simp only [runSymBlock] at hRun
            cases hRun
          · cases hRemap
      | ret sv =>
          simp only [remapOrigTerm] at hRemap
          split at hRemap
          · cases hRemap
            simp only [runSymBlock, runSymBlockPeak] at hRun ⊢
            cases hev : evalSym nodes3 params effVals sv with
            | none => rw [hev] at hRun; cases hRun
            | some v =>
                rw [hev] at hRun; cases hRun
                exact ⟨fuelOpt, hFLe, by simp [hRetEq], trivial⟩
          · cases hRemap
      | jump target sargs =>
          simp only [remapOrigTerm] at hRemap
          split at hRemap
          · cases hRemap
          · cases hres : resolveEdgeHops orig origF fcert nodes1 target sargs h1 with
            | none => simp only [hres] at hRemap; cases hRemap
            | some r1 =>
                rcases r1 with ⟨nodes2', destOrig, destArgs⟩
                simp only [hres] at hRemap
                cases hlu : lookupLiveOptBlock fcert destOrig with
                | none => simp only [hlu] at hRemap; cases hRemap
                | some destOpt =>
                    simp only [hlu] at hRemap; cases hRemap
                    rcases lookupLiveOptBlock_some hlu with ⟨dh1, dh2, hDestLive⟩
                    cases fuelOrig with
                    | zero => simp [runSymBlock] at hRun
                    | succ fO' =>
                        obtain ⟨fP', rfl⟩ : ∃ fP', fuelOpt = fP' + 1 := ⟨fuelOpt - 1, by omega⟩
                        simp only [runSymBlock] at hRun
                        cases htb : origF.blocks[target]? with
                        | none => rw [htb] at hRun; cases hRun
                        | some tbStart =>
                            simp only [htb] at hRun
                            cases hev : evalSymList nodes3 params effVals sargs with
                            | none => simp only [hev] at hRun; cases hRun
                            | some startVals =>
                                simp only [hev] at hRun
                                cases hbp : bindParams origF.valueTypes.length origF.valueTypes tbStart.params startVals with
                                | error _ => simp only [hbp] at hRun; cases hRun
                                | ok envStart =>
                                    simp only [hbp] at hRun
                                    have hSLt : ∀ s ∈ sargs, s < nodes1.length := by
                                      rcases hCTWF1 with ⟨tb0, _, hSLen, hSAll⟩
                                      intro s hs
                                      rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
                                      have hkp : k < tb0.params.length := by omega
                                      exact (hSAll k sargs[k] tb0.params[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkp)).1
                                    have hev1 : evalSymList nodes1 params effVals sargs = some startVals := by
                                      rwa [evalSymList_ext hWF1 (ArenaExt.trans hExt12 hExt23) sargs hSLt] at hev
                                    rcases resolveEdgeHops_sound w hRel.valOrig hof hWF3 hPM hEM
                                      h1 nodes1 target sargs nodes2 destOrig destArgs fO' mem startVals tbStart envStart
                                      retVal finalMem remOrig hWF1 hTyped1 hCTWF1 hres hExt23 hev1 htb hbp hRun with
                                      ⟨hHopsLe, tbDest, destVals, envDest, hTbD, hEvD, hBpD, hEvalD, hPeakD⟩
                                    rcases hIH (fO' - h1.length) fP' (by omega) (by omega)
                                      fi destOrig destOpt origF optF fcert tbDest destVals mem envDest
                                      retVal finalMem remOrig dh1 dh2 hof hopf hcf hDestLive hTbD hBpD hEvalD with
                                      ⟨optBD, envPD, rmPD, hOptBD, hBpPD, hRmLe, hEvalPD, hPeakPD⟩
                                    refine ⟨rmPD, hRmLe, ?_, ?_⟩
                                    · simp [runSymBlock, hOptBD, hEvD, hBpPD, hEvalPD]
                                    · simp only [runSymBlockPeak, hOptBD, hEvD, hBpPD, htb, hev, hbp]
                                      rw [hPeakPD, ← hPeakD]
      | brIf sc tt sta et ea =>
          simp only [remapOrigTerm] at hRemap
          rcases hCTWF1 with ⟨hScLt, hWT, hWE⟩
          cases hr1 : resolveEdgeHops orig origF fcert nodes1 tt sta h1 with
          | none => simp only [hr1] at hRemap; cases hRemap
          | some r1 =>
              rcases r1 with ⟨nodes1', ttOrig, ttArgs⟩
              simp only [hr1] at hRemap
              cases hl1 : lookupLiveOptBlock fcert ttOrig with
              | none => simp only [hl1] at hRemap; cases hRemap
              | some ttOpt =>
                  simp only [hl1] at hRemap
                  rcases resolveEdgeHops_wf_ext hRel.valOrig hof h1 nodes1 tt sta nodes1' ttOrig ttArgs hWF1 hTyped1 hWT hr1 with
                    ⟨hExt11', hWF1', hTyped1', _⟩
                  cases hr2 : resolveEdgeHops orig origF fcert nodes1' et ea h2 with
                  | none => simp only [hr2] at hRemap; cases hRemap
                  | some r2 =>
                      rcases r2 with ⟨nodes2', etOrig, etArgs⟩
                      simp only [hr2] at hRemap
                      cases hl2 : lookupLiveOptBlock fcert etOrig with
                      | none => simp only [hl2] at hRemap; cases hRemap
                      | some etOpt =>
                          simp only [hl2] at hRemap
                          rcases resolveEdgeHops_wf_ext hRel.valOrig hof h2 nodes1' et ea nodes2' etOrig etArgs
                            hWF1' hTyped1' (EdgeSargsWF_mono hExt11' hWE) hr2 with ⟨hExt1'2, _, _, _⟩
                          rcases lookupLiveOptBlock_some hl1 with ⟨th1, th2, hTLive⟩
                          rcases lookupLiveOptBlock_some hl2 with ⟨eh1, eh2, hELive⟩
                          have hSameOrBr : (ttOpt = etOpt ∧ ttArgs = etArgs ∧ optTerm = .jump ttOpt ttArgs) ∨
                              optTerm = .brIf sc ttOpt ttArgs etOpt etArgs := by
                            split at hRemap
                            · rename_i hSame; cases hRemap
                              simp only [Bool.and_eq_true, beq_iff_eq] at hSame
                              exact Or.inl ⟨hSame.1, hSame.2, rfl⟩
                            · cases hRemap; exact Or.inr rfl
                          have hExt1'3 : ArenaExt nodes1' nodes3 := by
                            split at hRemap <;> (cases hRemap; exact ArenaExt.trans hExt1'2 hExt23)
                          have hExt2'3 : ArenaExt nodes2' nodes3 := by
                            split at hRemap <;> (cases hRemap; exact hExt23)
                          cases fuelOrig with
                          | zero => simp [runSymBlock] at hRun
                          | succ fO' =>
                              obtain ⟨fP', rfl⟩ : ∃ fP', fuelOpt = fP' + 1 := ⟨fuelOpt - 1, by omega⟩
                              simp only [runSymBlock] at hRun
                              cases hcv : evalSym nodes3 params effVals sc with
                              | none => rw [hcv] at hRun; cases hRun
                              | some cv =>
                                  rw [hcv] at hRun
                                  by_cases hnz : (cv != 0) = true
                                  · simp only [hnz, ↓reduceIte] at hRun
                                    cases htb : origF.blocks[tt]? with
                                    | none => rw [htb] at hRun; cases hRun
                                    | some tbStart =>
                                        simp only [htb] at hRun
                                        cases hev : evalSymList nodes3 params effVals sta with
                                        | none => simp only [hev] at hRun; cases hRun
                                        | some startVals =>
                                            simp only [hev] at hRun
                                            cases hbp : bindParams origF.valueTypes.length origF.valueTypes tbStart.params startVals with
                                            | error _ => simp only [hbp] at hRun; cases hRun
                                            | ok envStart =>
                                                simp only [hbp] at hRun
                                                have hSLt : ∀ s ∈ sta, s < nodes1.length := by
                                                  rcases hWT with ⟨tb0, _, hSLen, hSAll⟩
                                                  intro s hs
                                                  rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
                                                  have hkp : k < tb0.params.length := by omega
                                                  exact (hSAll k sta[k] tb0.params[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkp)).1
                                                have hev1 : evalSymList nodes1 params effVals sta = some startVals := by
                                                  rwa [evalSymList_ext hWF1 (ArenaExt.trans hExt11' hExt1'3) sta hSLt] at hev
                                                rcases resolveEdgeHops_sound w hRel.valOrig hof hWF3 hPM hEM
                                                  h1 nodes1 tt sta nodes1' ttOrig ttArgs fO' mem startVals tbStart envStart
                                                  retVal finalMem remOrig hWF1 hTyped1 hWT hr1 hExt1'3 hev1 htb hbp hRun with
                                                  ⟨_, tbDest, destVals, envDest, hTbD, hEvD, hBpD, hEvalD, hPeakD⟩
                                                rcases hIH (fO' - h1.length) fP' (by omega) (by omega)
                                                  fi ttOrig ttOpt origF optF fcert tbDest destVals mem envDest
                                                  retVal finalMem remOrig th1 th2 hof hopf hcf hTLive hTbD hBpD hEvalD with
                                                  ⟨optBD, envPD, rmPD, hOptBD, hBpPD, hRmLe, hEvalPD, hPeakPD⟩
                                                refine ⟨rmPD, hRmLe, ?_, ?_⟩
                                                · rcases hSameOrBr with ⟨_, _, rfl⟩ | rfl
                                                  · simp [runSymBlock, hOptBD, hEvD, hBpPD, hEvalPD]
                                                  · simp [runSymBlock, hcv, hnz, hOptBD, hEvD, hBpPD, hEvalPD]
                                                · rcases hSameOrBr with ⟨_, _, rfl⟩ | rfl
                                                  · simp only [runSymBlockPeak, hOptBD, hEvD, hBpPD, hcv, hnz, ↓reduceIte, htb, hev, hbp]
                                                    rw [hPeakPD, ← hPeakD]
                                                  · simp only [runSymBlockPeak, hcv, hnz, ↓reduceIte, hOptBD, hEvD, hBpPD, htb, hev, hbp]
                                                    rw [hPeakPD, ← hPeakD]
                                  · have hnzF : (cv != 0) = false := Bool.eq_false_iff.mpr hnz
                                    simp only [hnzF, Bool.false_eq_true, ↓reduceIte] at hRun
                                    cases htb : origF.blocks[et]? with
                                    | none => rw [htb] at hRun; cases hRun
                                    | some tbStart =>
                                        simp only [htb] at hRun
                                        cases hev : evalSymList nodes3 params effVals ea with
                                        | none => simp only [hev] at hRun; cases hRun
                                        | some startVals =>
                                            simp only [hev] at hRun
                                            cases hbp : bindParams origF.valueTypes.length origF.valueTypes tbStart.params startVals with
                                            | error _ => simp only [hbp] at hRun; cases hRun
                                            | ok envStart =>
                                                simp only [hbp] at hRun
                                                have hWE' := EdgeSargsWF_mono hExt11' hWE
                                                have hSLt : ∀ s ∈ ea, s < nodes1'.length := by
                                                  rcases hWE' with ⟨tb0, _, hSLen, hSAll⟩
                                                  intro s hs
                                                  rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
                                                  have hkp : k < tb0.params.length := by omega
                                                  exact (hSAll k ea[k] tb0.params[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkp)).1
                                                have hev1 : evalSymList nodes1' params effVals ea = some startVals := by
                                                  rwa [evalSymList_ext hWF1' hExt1'3 ea hSLt] at hev
                                                rcases resolveEdgeHops_sound w hRel.valOrig hof hWF3 hPM hEM
                                                  h2 nodes1' et ea nodes2' etOrig etArgs fO' mem startVals tbStart envStart
                                                  retVal finalMem remOrig hWF1' hTyped1' hWE' hr2 hExt2'3 hev1 htb hbp hRun with
                                                  ⟨_, tbDest, destVals, envDest, hTbD, hEvD, hBpD, hEvalD, hPeakD⟩
                                                rcases hIH (fO' - h2.length) fP' (by omega) (by omega)
                                                  fi etOrig etOpt origF optF fcert tbDest destVals mem envDest
                                                  retVal finalMem remOrig eh1 eh2 hof hopf hcf hELive hTbD hBpD hEvalD with
                                                  ⟨optBD, envPD, rmPD, hOptBD, hBpPD, hRmLe, hEvalPD, hPeakPD⟩
                                                refine ⟨rmPD, hRmLe, ?_, ?_⟩
                                                · rcases hSameOrBr with ⟨hTO, hTA, rfl⟩ | rfl
                                                  · rw [hTO, hTA]; simp [runSymBlock, hOptBD, hEvD, hBpPD, hEvalPD]
                                                  · simp [runSymBlock, hcv, hnzF, hOptBD, hEvD, hBpPD, hEvalPD]
                                                · rcases hSameOrBr with ⟨hTO, hTA, rfl⟩ | rfl
                                                  · rw [hTO, hTA]
                                                    simp only [runSymBlockPeak, hOptBD, hEvD, hBpPD, hcv, hnzF, Bool.false_eq_true, ↓reduceIte, htb, hev, hbp]
                                                    rw [hPeakPD, ← hPeakD]
                                                  · simp only [runSymBlockPeak, hcv, hnzF, Bool.false_eq_true, ↓reduceIte, hOptBD, hEvD, hBpPD, htb, hev, hbp]
                                                    rw [hPeakPD, ← hPeakD]
  | cons eff rest ih =>
      intro fuelOrig fuelOpt mem effVals retVal finalMem remOrig hFLe hEM hET hIH hRun
      cases eff with
      | load width signed dstTy asid =>
          simp only [runSymBlock, runSymBlockPeak] at hRun ⊢
          cases hev : evalSym nodes3 params effVals asid with
          | none => rw [hev] at hRun; cases hRun
          | some av =>
              rw [hev] at hRun; dsimp only at hRun ⊢
              cases hld : memLoadLE mem av.toUInt32 width with
              | error _ => rw [hld] at hRun; cases hRun
              | ok raw =>
                  rw [hld] at hRun; dsimp only at hRun ⊢
                  let loaded := if signed then maskVal dstTy (sextToU64 width.asIntTy raw) else maskVal dstTy raw
                  have hLM : maskVal dstTy loaded = loaded := by
                    dsimp only [loaded]; split <;> exact maskVal_idem dstTy _
                  have hCurET : effTys[effVals.length]? = some (some dstTy) := by
                    simpa [symEffectResultTy] using hET 0 (.load width signed dstTy asid) rfl
                  have hEM1 : ∀ (eidx : Nat) (ty : IntTy) (v : UInt64),
                      effTys[eidx]? = some (some ty) → (effVals ++ [loaded])[eidx]? = some v → maskVal ty v = v := by
                    intro eidx ty v het hv
                    by_cases hlt : eidx < effVals.length
                    · rw [List.getElem?_append_left hlt] at hv; exact hEM eidx ty v het hv
                    · have heq : eidx = effVals.length := by
                        have hlen := lt_of_getElem?_some hv; simp at hlen; omega
                      subst heq; simp at hv; subst hv
                      rw [hCurET] at het; cases het; exact hLM
                  exact ih fuelOrig fuelOpt mem (effVals ++ [loaded]) retVal finalMem remOrig hFLe hEM1
                    (fun k e hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hET (k + 1) e hk)
                    hIH hRun
      | store width asid vsid =>
          simp only [runSymBlock, runSymBlockPeak] at hRun ⊢
          cases heva : evalSym nodes3 params effVals asid with
          | none => rw [heva] at hRun; cases hRun
          | some av =>
              cases hevv : evalSym nodes3 params effVals vsid with
              | none => rw [heva, hevv] at hRun; cases hRun
              | some vv =>
                  rw [heva, hevv] at hRun; dsimp only at hRun ⊢
                  cases hst : memStoreLE mem av.toUInt32 width vv with
                  | error _ => rw [hst] at hRun; cases hRun
                  | ok mem' =>
                      rw [hst] at hRun; dsimp only at hRun ⊢
                      have hCurET : effTys[effVals.length]? = some none := by
                        simpa [symEffectResultTy] using hET 0 (.store width asid vsid) rfl
                      have hEM1 : ∀ (eidx : Nat) (ty : IntTy) (v : UInt64),
                          effTys[eidx]? = some (some ty) → (effVals ++ [0])[eidx]? = some v → maskVal ty v = v := by
                        intro eidx ty v het hv
                        by_cases hlt : eidx < effVals.length
                        · rw [List.getElem?_append_left hlt] at hv; exact hEM eidx ty v het hv
                        · have heq : eidx = effVals.length := by
                            have hlen := lt_of_getElem?_some hv; simp at hlen; omega
                          subst heq; rw [hCurET] at het; cases het
                      exact ih fuelOrig fuelOpt mem' (effVals ++ [0]) retVal finalMem remOrig hFLe hEM1
                        (fun k e hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hET (k + 1) e hk)
                        hIH hRun
      | call callee sargs =>
          simp only [runSymBlock, runSymBlockPeak] at hRun ⊢
          cases hevl : evalSymList nodes3 params effVals sargs with
          | none => rw [hevl] at hRun; cases hRun
          | some callArgs =>
              rw [hevl] at hRun; dsimp only at hRun ⊢
              cases fuelOrig with
              | zero => cases hRun
              | succ fO' =>
                  obtain ⟨fP', rfl⟩ : ∃ fP', fuelOpt = fP' + 1 := ⟨fuelOpt - 1, by omega⟩
                  dsimp only at hRun ⊢
                  cases hocf : orig.functions[callee]? with
                  | none => rw [hocf] at hRun; cases hRun
                  | some origCF =>
                      simp only [hocf] at hRun
                      have hcLt : callee < orig.functions.length := lt_of_getElem?_some hocf
                      have hcLt2 : callee < opt.functions.length := by have := hRel.funcsLen; omega
                      have hcLt3 : callee < cert.funcs.length := by have := hRel.certLen; omega
                      have hopcf : opt.functions[callee]? = some opt.functions[callee] := List.getElem?_eq_getElem hcLt2
                      have hccf : cert.funcs[callee]? = some cert.funcs[callee] := List.getElem?_eq_getElem hcLt3
                      rcases hRel.funcRel callee origCF opt.functions[callee] cert.funcs[callee] hocf hopcf hccf with
                        ⟨_, _, _, _, _, ⟨ch1, ch2, hCEntry⟩, _⟩
                      cases hob0 : origCF.blocks[0]? with
                      | none => simp only [hob0] at hRun; cases hRun
                      | some cb0 =>
                          simp only [hob0] at hRun
                          cases hbp : bindParams origCF.valueTypes.length origCF.valueTypes cb0.params callArgs with
                          | error _ => simp only [hbp] at hRun; cases hRun
                          | ok cenvO =>
                              simp only [hbp] at hRun
                              cases hcal : evalV2Core orig fO' mem (.block callee 0 cenvO) with
                              | error _ => simp only [hcal] at hRun; cases hRun
                              | ok cres =>
                                  rcases cres with ⟨retValC, mem2, remOrigC⟩
                                  simp only [hcal] at hRun
                                  rcases hIH fO' fP' (Nat.lt_succ_self _) (by omega)
                                    callee 0 0 origCF opt.functions[callee] cert.funcs[callee] cb0 callArgs mem cenvO
                                    retValC mem2 remOrigC ch1 ch2 hocf hopcf hccf hCEntry hob0 hbp hcal with
                                    ⟨optCB0, cenvP, remOptC, hOptCB0, hBpP, hRmCLe, hCalP, hPeakC⟩
                                  have hRetM : maskVal origCF.retTy retValC = retValC :=
                                    evalV2Core_result_masked orig fO' mem (.block callee 0 cenvO) retValC mem2 remOrigC origCF hcal hocf
                                  have hCurET : effTys[effVals.length]? = some (some origCF.retTy) := by
                                    simpa [symEffectResultTy, hocf] using hET 0 (.call callee sargs) rfl
                                  have hEM1 : ∀ (eidx : Nat) (ty : IntTy) (v : UInt64),
                                      effTys[eidx]? = some (some ty) → (effVals ++ [retValC])[eidx]? = some v → maskVal ty v = v := by
                                    intro eidx ty v het hv
                                    by_cases hlt : eidx < effVals.length
                                    · rw [List.getElem?_append_left hlt] at hv; exact hEM eidx ty v het hv
                                    · have heq : eidx = effVals.length := by
                                        have hlen := lt_of_getElem?_some hv; simp at hlen; omega
                                      subst heq; simp at hv; subst hv
                                      rw [hCurET] at het; cases het; exact hRetM
                                  have hRest := ih (min remOrigC fO') (min remOptC fP') mem2 (effVals ++ [retValC])
                                    retVal finalMem remOrig (by omega) hEM1
                                    (fun k e hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hET (k + 1) e hk)
                                    (fun fO'' fP'' hlt => hIH fO'' fP'' (by omega)) hRun
                                  rcases hRest with ⟨remOpt, hRmLe, hRestRun, hRestPeak⟩
                                  refine ⟨remOpt, hRmLe, ?_, ?_⟩
                                  · simp [hopcf, hOptCB0, hBpP, hCalP, hRestRun]
                                  · simp only [hopcf, hOptCB0, hBpP, hCalP, hob0, hbp, hcal]
                                    rw [hPeakC, hRestPeak]

/-- Strong induction over `fuelOrig`: every validated live block pair simulates `orig` into `opt`
    for any `fuelOrig ≤ fuelOpt`, preserving return value, final memory, and exact active
    call-stack peak weight. -/
private theorem evalBlockPair_sim (w : Nat → Nat) {orig opt : ModuleV2} {cert : OptCert}
    (hRel : ValidOptRel orig opt cert) :
    ∀ (fuelOrig fuelOpt fi biO biP : Nat) (origF optF : FunctionV2) (fcert : OptFuncCert)
      (origB : BlockV2) (vals : List UInt64) (mem : List UInt8)
      (envO : List UInt64) (retVal : UInt64) (finalMem : List UInt8) (remOrig : Nat) (h1 h2 : List Nat),
      fuelOrig ≤ fuelOpt →
      orig.functions[fi]? = some origF →
      opt.functions[fi]? = some optF →
      cert.funcs[fi]? = some fcert →
      fcert.blocks[biO]? = some (.live biP h1 h2) →
      origF.blocks[biO]? = some origB →
      bindParams origF.valueTypes.length origF.valueTypes origB.params vals = .ok envO →
      evalV2Core orig fuelOrig mem (.block fi biO envO) = .ok (retVal, finalMem, remOrig) →
      ∃ optB envP remOpt,
        optF.blocks[biP]? = some optB ∧
        bindParams optF.valueTypes.length optF.valueTypes optB.params vals = .ok envP ∧
        remOrig ≤ remOpt ∧
        evalV2Core opt fuelOpt mem (.block fi biP envP) = .ok (retVal, finalMem, remOpt) ∧
        evalV2CorePeak w opt fuelOpt mem (.block fi biP envP) =
          evalV2CorePeak w orig fuelOrig mem (.block fi biO envO) := by
  intro fuelOrig
  induction fuelOrig using Nat.strongRecOn with
  | ind fuelOrig ih =>
      intro fuelOpt fi biO biP origF optF fcert origB vals mem envO retVal finalMem remOrig h1 h2
            hFLe hof hopf hcf hLive hob hBO hEvalO
      rcases hRel.funcRel fi origF optF fcert hof hopf hcf with ⟨_, _, _, _, _, _, hRuleAll⟩
      have hRule := hRuleAll biO (.live biP h1 h2) hLive
      simp only [validateOptBlockRule, hob] at hRule
      unfold validateOptLiveBlock at hRule
      cases hopb : optF.blocks[biP]? with
      | none => simp only [hopb] at hRule; cases hRule
      | some optB =>
          simp only [hopb] at hRule
          split at hRule
          · cases hRule
          · rename_i hPTNotF
            have hPT : paramTypesMatch origF origB.params optF optB.params = true := by
              cases hm : paramTypesMatch origF origB.params optF optB.params <;> simp [hm] at hPTNotF ⊢
            have hParamsLen : origB.params.length = optB.params.length := by
              unfold paramTypesMatch at hPT
              simp only [Bool.and_eq_true, beq_iff_eq] at hPT
              exact hPT.1
            cases hs1 : symExecBlock orig origF origB [] with
            | none => simp only [hs1] at hRule; cases hRule
            | some r1 =>
                rcases r1 with ⟨nodes1, origEff, origTerm⟩
                simp only [hs1] at hRule
                cases hrm : remapOrigTerm orig origF fcert nodes1 origTerm h1 h2 with
                | none => simp only [hrm] at hRule; cases hRule
                | some r2 =>
                    rcases r2 with ⟨nodes2, mappedOrigTerm⟩
                    simp only [hrm] at hRule
                    cases hs2 : symExecBlock opt optF optB nodes2 with
                    | none => simp only [hs2] at hRule; cases hRule
                    | some r3 =>
                        rcases r3 with ⟨nodes3, optEff, optTerm⟩
                        simp only [hs2] at hRule
                        simp only [Bool.and_eq_true, beq_iff_eq] at hRule
                        rcases hRule with ⟨hEffEq, hTermEq⟩
                        subst hEffEq hTermEq
                        have hFuncOrig : validateFunctionV2 orig origF = true := by
                          have hvo := hRel.valOrig; unfold validateModuleV2 at hvo
                          simp only [Bool.and_eq_true, List.all_eq_true] at hvo
                          exact hvo.2 origF (List.mem_of_getElem? hof)
                        have hFuncOpt : validateFunctionV2 opt optF = true := by
                          have hvopt := hRel.valOpt; unfold validateModuleV2 at hvopt
                          simp only [Bool.and_eq_true, List.all_eq_true] at hvopt
                          exact hvopt.2 optF (List.mem_of_getElem? hopf)
                        rcases validateFunctionV2_blocks hFuncOrig biO origB hob with ⟨dgO, _, hDgOLen, hValBO⟩
                        rcases validateFunctionV2_blocks hFuncOpt biP optB hopb with ⟨dgP, _, hDgPLen, hValBP⟩
                        have hLenV : origB.params.length = vals.length := by
                          unfold bindParams at hBO
                          cases hne : (origB.params.length != vals.length) with
                          | true => simp [hne] at hBO
                          | false => exact bne_eq_false_iff_eq.mp hne
                        have hBindOpt : ∃ envP, bindParams optF.valueTypes.length optF.valueTypes optB.params vals = .ok envP := by
                          unfold bindParams
                          have hLenP : optB.params.length = vals.length := by omega
                          simp only [hLenP, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                          unfold validateSingleBlockV2 at hValBP; dsimp only at hValBP
                          cases hvp : validateBlockParams optF.valueTypes.length optB.params dgP (List.replicate optF.valueTypes.length false) with
                          | none => simp only [hvp] at hValBP; cases hValBP
                          | some p =>
                              rcases p with ⟨dg1, db1⟩
                              exact bindParams_ok_of_valid optF optB.params vals dgP _ dg1 db1
                                (List.replicate optF.valueTypes.length 0) hLenP (by simp) hDgPLen (by simp) hvp
                        rcases hBindOpt with ⟨envP, hBP⟩
                        let effTys := origEff.map (symEffectResultTy orig)
                        have hEffTysOrig : ∀ (k : Nat) (e : SymEffect), origEff[k]? = some e → effTys[k]? = some (symEffectResultTy orig e) := by
                          intro k e hk; simp [effTys, hk]
                        have hEffTysOpt : ∀ (k : Nat) (e : SymEffect), origEff[k]? = some e → effTys[k]? = some (symEffectResultTy opt e) := by
                          intro k e hk
                          have h1' := hEffTysOrig k e hk
                          suffices symEffectResultTy orig e = symEffectResultTy opt e by rw [← this]; exact h1'
                          cases e with
                          | load _ _ _ _ | store _ _ _ => rfl
                          | call callee _ =>
                              simp only [symEffectResultTy]
                              by_cases hc : callee < orig.functions.length
                              · have hc2 : callee < opt.functions.length := by have := hRel.funcsLen; omega
                                have hc3 : callee < cert.funcs.length := by have := hRel.certLen; omega
                                have hcf1 : orig.functions[callee]? = some orig.functions[callee] := List.getElem?_eq_getElem hc
                                have hcf2 : opt.functions[callee]? = some opt.functions[callee] := List.getElem?_eq_getElem hc2
                                have hcf3 : cert.funcs[callee]? = some cert.funcs[callee] := List.getElem?_eq_getElem hc3
                                rw [hcf1, hcf2]
                                rcases hRel.funcRel callee _ _ _ hcf1 hcf2 hcf3 with ⟨_, hrt, _, _, _, _, _⟩
                                simp [hrt]
                              · have hc2 : ¬ callee < opt.functions.length := by have := hRel.funcsLen; omega
                                rw [List.getElem?_eq_none (Nat.le_of_not_lt hc), List.getElem?_eq_none (Nat.le_of_not_lt hc2)]
                        have hWF0 : ArenaWF [] := fun _ _ h => by cases h
                        have hTyped0 : ArenaTyped (blockParamTys origF origB.params) effTys [] :=
                          ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
                        rcases symExecBlock_wf_ext hWF0 hTyped0 hEffTysOrig hDgOLen hValBO hs1 with
                          ⟨_, hWF1, hTyped1, hCTWF1⟩
                        rcases remapOrigTerm_wf_ext hRel.valOrig hof hWF1 hTyped1 hCTWF1 hrm with
                          ⟨hExt12, hWF2, hTyped2⟩
                        have hPTysEq := blockParamTys_eq_of_paramTypesMatch origF optF origB.params optB.params hPT
                        have hTyped2Opt : ArenaTyped (blockParamTys optF optB.params) effTys nodes2 := by
                          rw [← hPTysEq]; exact hTyped2
                        rcases symExecBlock_wf_ext hWF2 hTyped2Opt hEffTysOpt hDgPLen hValBP hs2 with
                          ⟨hExt23, hWF3, _, _⟩
                        have hOrigEv := evalBlock_eq_runSymBlock w 0 0 hRel.valOrig hof hob hWF0 hTyped0 hEffTysOrig
                          hs1 (ArenaExt.trans hExt12 hExt23) hWF3 hBO (fuel := fuelOrig) (mem := mem)
                        have hOptEv := evalBlock_eq_runSymBlock w 0 0 hRel.valOpt hopf hopb hWF2 hTyped2Opt hEffTysOpt
                          hs2 (ArenaExt.refl nodes3) hWF3 hBP (fuel := fuelOpt) (mem := mem)
                        have hParamsMaskEq := maskParamList_eq_of_paramTypesMatch origF optF origB.params optB.params vals hPT
                        have hPTys0 : ∀ (k p : Nat), origB.params[k]? = some p → ∃ ty, origF.valueTypes[p]? = some ty := by
                          unfold validateSingleBlockV2 at hValBO; dsimp only at hValBO
                          cases hvp : validateBlockParams origF.valueTypes.length origB.params dgO (List.replicate origF.valueTypes.length false) with
                          | none => simp only [hvp] at hValBO; cases hValBO
                          | some p1 =>
                              rcases p1 with ⟨dg1, db1⟩
                              have hGo : ∀ ps dg db dg' db', dg.length = origF.valueTypes.length →
                                  validateBlockParams origF.valueTypes.length ps dg db = some (dg', db') →
                                  ∀ (k p : Nat), ps[k]? = some p → ∃ ty, origF.valueTypes[p]? = some ty := by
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
                                                  have hqLt : q < origF.valueTypes.length := by rw [← hdl]; exact lt_of_getElem?_some hgq
                                                  exact ⟨origF.valueTypes[q], by simp [hqLt]⟩
                                              | succ k' => exact ihq _ _ _ _ (by simp [hdl]) hv k' p hk
                              exact hGo origB.params dgO _ dg1 db1 hDgOLen hvp
                        have hPM : ∀ (i : Nat) (ty : IntTy) (v : UInt64),
                            (blockParamTys origF origB.params)[i]? = some ty →
                            (maskParamList origF origB.params vals)[i]? = some v → maskVal ty v = v :=
                          fun i ty v hpt hv => maskParamList_masked origF origB.params vals i ty v hPTys0 hpt hv
                        rw [hOrigEv.1] at hEvalO
                        rcases runSymBlock_sim w hRel hof hopf hcf hWF1 hTyped1 hCTWF1 hrm hExt12 hExt23 hWF3 hPM
                          origEff fuelOrig fuelOpt mem [] retVal finalMem remOrig hFLe
                          (fun _ _ _ _ h => by cases h) (by simpa using hEffTysOrig)
                          (fun fO' fP' hlt hle fi' biO' biP' origF' optF' fcert' origB' vals' mem' envO' rv' fm' rmO' lh1 lh2 =>
                            ih fO' hlt fP' fi' biO' biP' origF' optF' fcert' origB' vals' mem' envO' rv' fm' rmO' lh1 lh2 hle)
                          hEvalO with
                          ⟨remOpt, hRmLe, hOptRun, hOptPeak⟩
                        refine ⟨optB, envP, remOpt, rfl, hBP, hRmLe, ?_, ?_⟩
                        · rw [hOptEv.1, ← hParamsMaskEq]; exact hOptRun
                        · rw [hOptEv.2.1, hOrigEv.2.1, ← hParamsMaskEq]; exact hOptPeak

/-- **Gate 1 Soundness Theorem (`validateIrOpt_sound`)**:
    Forward bounded-fuel semantic preservation: if `validateIrOpt orig opt cert = true` and
    `evalModuleV2 orig` succeeds with `.ok (retVal, finalMem)` at `fuel`, then
    `evalModuleV2 opt` succeeds with the exact same `(retVal, finalMem)` at the same `fuel`. -/
theorem validateIrOpt_sound (orig opt : ModuleV2) (cert : OptCert)
    (hVal : validateIrOpt orig opt cert = true)
    (funcIdx : Nat) (args : List UInt64) (initMem : List UInt8) (fuel : Nat)
    {retVal : UInt64} {finalMem : List UInt8}
    (hOrig : evalModuleV2 orig funcIdx args initMem fuel = .ok (retVal, finalMem)) :
    evalModuleV2 opt funcIdx args initMem fuel = .ok (retVal, finalMem) := by
  have hRel := validOptRel_of_validateIrOpt hVal
  unfold evalModuleV2 at hOrig ⊢
  simp only [hRel.valOrig, hRel.valOpt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOrig ⊢
  cases hof : orig.functions[funcIdx]? with
  | none => rw [hof] at hOrig; cases hOrig
  | some origF =>
      rw [hof] at hOrig
      have hfiLt : funcIdx < orig.functions.length := lt_of_getElem?_some hof
      have hfiLt2 : funcIdx < opt.functions.length := by have := hRel.funcsLen; omega
      have hfiLt3 : funcIdx < cert.funcs.length := by have := hRel.certLen; omega
      have hopf : opt.functions[funcIdx]? = some opt.functions[funcIdx] := List.getElem?_eq_getElem hfiLt2
      have hcf : cert.funcs[funcIdx]? = some cert.funcs[funcIdx] := List.getElem?_eq_getElem hfiLt3
      rw [hopf]
      rcases hRel.funcRel funcIdx origF opt.functions[funcIdx] cert.funcs[funcIdx] hof hopf hcf with
        ⟨hPC, _, _, _, _, ⟨eh1, eh2, hEntry⟩, _⟩
      simp only [hPC, hRel.memSize] at hOrig ⊢
      split at hOrig
      · cases hOrig
      · split at hOrig
        · cases hOrig
        · rename_i hne1 hne2
          simp only [hne1, hne2]
          unfold evalFuncV2 at hOrig ⊢
          cases fuel with
          | zero => cases hOrig
          | succ fuel' =>
              simp only [hof, hopf] at hOrig ⊢
              cases hob0 : origF.blocks[0]? with
              | none => simp only [hob0] at hOrig; cases hOrig
              | some origB0 =>
                  simp only [hob0] at hOrig
                  cases hbo : bindParams origF.valueTypes.length origF.valueTypes origB0.params args with
                  | error _ => simp only [hbo] at hOrig; cases hOrig
                  | ok envO =>
                      simp only [hbo] at hOrig
                      cases hev : evalV2Core orig fuel' initMem (.block funcIdx 0 envO) with
                      | error _ => simp only [hev] at hOrig; cases hOrig
                      | ok resO =>
                          rcases resO with ⟨rvO, fmO, rmO⟩
                          simp only [hev] at hOrig; cases hOrig
                          rcases evalBlockPair_sim (fun _ => 1) hRel fuel' fuel' funcIdx 0 0
                            origF opt.functions[funcIdx] cert.funcs[funcIdx] origB0 args initMem envO
                            retVal finalMem rmO eh1 eh2 (Nat.le_refl _) hof hopf hcf hEntry hob0 hbo hev with
                            ⟨optB0, envP, rmP, hOptB0, hBpP, _, hEvalP, _⟩
                          simp [hOptB0, hBpP, hEvalP]

/-- **Gate 1 Peak Call-Stack Preservation (`validateIrOpt_peak_eq`)**:
    Because folded trampolines perform zero calls/effects and live blocks preserve exact call
    sequences, `opt` and `orig` have the exact same peak active call-stack weight under any
    per-function weight `w` on every terminating execution. -/
theorem validateIrOpt_peak_eq (orig opt : ModuleV2) (cert : OptCert) (w : Nat → Nat)
    (hVal : validateIrOpt orig opt cert = true)
    (funcIdx : Nat) (args : List UInt64) (initMem : List UInt8) (fuel : Nat)
    {retVal : UInt64} {finalMem : List UInt8}
    (hOrig : evalModuleV2 orig funcIdx args initMem fuel = .ok (retVal, finalMem)) :
    evalFuncV2Peak w opt funcIdx args initMem fuel =
    evalFuncV2Peak w orig funcIdx args initMem fuel := by
  have hRel := validOptRel_of_validateIrOpt hVal
  unfold evalModuleV2 at hOrig
  simp only [hRel.valOrig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOrig
  cases hof : orig.functions[funcIdx]? with
  | none => simp only [hof] at hOrig; cases hOrig
  | some origF =>
      simp only [hof] at hOrig
      have hfiLt : funcIdx < orig.functions.length := lt_of_getElem?_some hof
      have hfiLt2 : funcIdx < opt.functions.length := by have := hRel.funcsLen; omega
      have hfiLt3 : funcIdx < cert.funcs.length := by have := hRel.certLen; omega
      have hopf : opt.functions[funcIdx]? = some opt.functions[funcIdx] := List.getElem?_eq_getElem hfiLt2
      have hcf : cert.funcs[funcIdx]? = some cert.funcs[funcIdx] := List.getElem?_eq_getElem hfiLt3
      rcases hRel.funcRel funcIdx origF opt.functions[funcIdx] cert.funcs[funcIdx] hof hopf hcf with
        ⟨_, _, _, _, _, ⟨eh1, eh2, hEntry⟩, _⟩
      split at hOrig
      · cases hOrig
      · split at hOrig
        · cases hOrig
        · unfold evalFuncV2 at hOrig
          unfold evalFuncV2Peak
          cases fuel with
          | zero => cases hOrig
          | succ fuel' =>
              simp only [hof, hopf] at hOrig ⊢
              cases hob0 : origF.blocks[0]? with
              | none => simp only [hob0] at hOrig; cases hOrig
              | some origB0 =>
                  simp only [hob0] at hOrig
                  cases hbo : bindParams origF.valueTypes.length origF.valueTypes origB0.params args with
                  | error _ => simp only [hbo] at hOrig; cases hOrig
                  | ok envO =>
                      simp only [hbo] at hOrig
                      cases hev : evalV2Core orig fuel' initMem (.block funcIdx 0 envO) with
                      | error _ => simp only [hev] at hOrig; cases hOrig
                      | ok resO =>
                          rcases resO with ⟨rvO, fmO, rmO⟩
                          simp only [hev] at hOrig; cases hOrig
                          rcases evalBlockPair_sim w hRel fuel' fuel' funcIdx 0 0
                            origF opt.functions[funcIdx] cert.funcs[funcIdx] origB0 args initMem envO
                            retVal finalMem rmO eh1 eh2 (Nat.le_refl _) hof hopf hcf hEntry hob0 hbo hev with
                            ⟨optB0, envP, _, hOptB0, hBpP, _, _, hPeakP⟩
                          simp only [hOptB0, hBpP, hbo, hPeakP]

private theorem memLoadLE_ne_trapped (mem : List UInt8) (addr : UInt32) (w : MemWidth) :
    ∀ e, memLoadLE mem addr w = .error e → e ≠ .trapped := by
  intro e h
  unfold memLoadLE at h
  dsimp only at h
  split at h
  · cases h; decide
  · split at h
    · cases h; decide
    · cases h

private theorem memStoreLE_ne_trapped (mem : List UInt8) (addr : UInt32) (w : MemWidth) (val : UInt64) :
    ∀ e, memStoreLE mem addr w val = .error e → e ≠ .trapped := by
  intro e h
  unfold memStoreLE at h
  dsimp only at h
  split at h
  · cases h; decide
  · split at h
    · cases h; decide
    · cases h

private theorem bindParams_go_ne_trapped (vts : List IntTy) :
    ∀ ps vs env e, bindParams.go vts ps vs env = .error e → e ≠ .trapped
  | [], [], _, _, h => by simp [bindParams.go] at h
  | [], _ :: _, _, _, h => by simp [bindParams.go] at h; cases h; decide
  | _ :: _, [], _, _, h => by simp [bindParams.go] at h; cases h; decide
  | p :: ps, v :: vs, env, e, h => by
      simp only [bindParams.go] at h
      split at h
      · cases hvt : vts[p]? with
        | none => simp [hvt] at h; cases h; decide
        | some ty => simp [hvt] at h; exact bindParams_go_ne_trapped vts ps vs _ e h
      · cases h; decide

private theorem bindParams_ne_trapped (n : Nat) (vts : List IntTy) (ps : List Nat) (vs : List UInt64) :
    ∀ e, bindParams n vts ps vs = .error e → e ≠ .trapped := by
  intro e h
  unfold bindParams at h
  split at h
  · cases h; decide
  · exact bindParams_go_ne_trapped vts ps vs _ e h

/-- Forward simulation of a symbolic block whose execution terminates in `.error .trapped`.
    Reuses `runSymBlock_sim` / `evalBlockPair_sim` for any `.ok` sub-call preceding the trap,
    and proves that both `.error .trapped` and exact peak call-stack weight are preserved. -/
private theorem resolveEdgeHops_sound_trapped (w : Nat → Nat) {origM : ModuleV2} {origF : FunctionV2}
    {fcert : OptFuncCert} {fi : Nat} {paramTys : List IntTy} {effTys : List (Option IntTy)}
    {allParams effVals : List UInt64} {nodesFinal : List SymNode}
    (hModVal : validateModuleV2 origM = true)
    (hf : origM.functions[fi]? = some origF)
    (hWFF : ArenaWF nodesFinal)
    (hPM : ∀ (i : Nat) (ty : IntTy) (v : UInt64), paramTys[i]? = some ty → allParams[i]? = some v → maskVal ty v = v)
    (hEM : ∀ (eidx : Nat) (ty : IntTy) (v : UInt64), effTys[eidx]? = some (some ty) → effVals[eidx]? = some v → maskVal ty v = v) :
    ∀ hops nodes target sargs nodes' destOrig destSargs fuel mem startVals tbStart envStart,
      ArenaWF nodes →
      ArenaTyped paramTys effTys nodes →
      EdgeSargsWF origF nodes target sargs →
      resolveEdgeHops origM origF fcert nodes target sargs hops = some (nodes', destOrig, destSargs) →
      ArenaExt nodes' nodesFinal →
      evalSymList nodes allParams effVals sargs = some startVals →
      origF.blocks[target]? = some tbStart →
      bindParams origF.valueTypes.length origF.valueTypes tbStart.params startVals = .ok envStart →
      evalV2Core origM fuel mem (.block fi target envStart) = .error .trapped →
      hops.length ≤ fuel ∧
      ∃ tbDest destVals envDest,
        origF.blocks[destOrig]? = some tbDest ∧
        evalSymList nodesFinal allParams effVals destSargs = some destVals ∧
        bindParams origF.valueTypes.length origF.valueTypes tbDest.params destVals = .ok envDest ∧
        evalV2Core origM (fuel - hops.length) mem (.block fi destOrig envDest) = .error .trapped ∧
        evalV2CorePeak w origM fuel mem (.block fi target envStart) =
          evalV2CorePeak w origM (fuel - hops.length) mem (.block fi destOrig envDest) := by
  intro hops
  induction hops with
  | nil =>
      intro nodes target sargs nodes' destOrig destSargs fuel mem startVals tbStart envStart
            hWF _ hE hRes hExtF hEv hTb hBind hEval
      simp [resolveEdgeHops] at hRes
      rcases hRes with ⟨rfl, rfl, rfl⟩
      rcases hE with ⟨tb0, htb0, hSLen, hSAll⟩
      have hSLt : ∀ s ∈ sargs, s < nodes.length := by
        intro s hs
        rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
        have hkp : k < tb0.params.length := by omega
        exact (hSAll k sargs[k] tb0.params[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkp)).1
      refine ⟨Nat.zero_le _, tbStart, startVals, envStart, hTb, ?_, hBind, by simpa using hEval, by simp⟩
      rw [evalSymList_ext hWF hExtF sargs hSLt]; exact hEv
  | cons hop rest ih =>
      intro nodes target sargs nodes' destOrig destSargs fuel mem startVals tbStart envStart
            hWF hTyped hE hRes hExtF hEv hTb hBind hEval
      simp only [resolveEdgeHops] at hRes
      split at hRes
      · cases hRes
      · rename_i hne
        have htEq : target = hop := by
          cases hb : (target != hop) with
          | true => exact absurd hb hne
          | false => exact bne_eq_false_iff_eq.mp hb
        subst htEq
        rw [hTb] at hRes
        cases hrl : fcert.blocks[target]? with
        | none => simp only [hrl] at hRes; cases hRes
        | some rule =>
            simp only [hrl] at hRes
            split at hRes
            · cases hRes
            · cases hsym : symExecBlockWithArgs origM origF tbStart nodes sargs with
              | none => simp only [hsym] at hRes; cases hRes
              | some sr =>
                  rcases sr with ⟨nodes1, hopEffs, hopTerm⟩
                  simp only [hsym] at hRes
                  cases hopEffs with
                  | cons _ _ => cases hRes
                  | nil =>
                      cases hopTerm with
                      | ret _ | trap | brIf _ _ _ _ _ => cases hRes
                      | jump nextT nextArgs =>
                          rcases symExecBlockWithArgs_wf_ext hModVal hf hTb hWF hTyped hE hsym with
                            ⟨hExt1, hWF1, hTyped1, hCTWF1⟩
                          rcases resolveEdgeHops_wf_ext hModVal hf rest nodes1 nextT nextArgs nodes' destOrig destSargs
                            hWF1 hTyped1 hCTWF1 hRes with ⟨hExt2, _, _, _⟩
                          have hExt1F : ArenaExt nodes1 nodesFinal := ArenaExt.trans hExt2 hExtF
                          have hStepEv := evalBlockWithArgs_eq_runSymBlock w 0 0 hModVal hf hTb hWF hTyped hPM hEM hE hEv hsym hExt1F hWFF hBind (fuel := fuel) (mem := mem)
                          rw [hStepEv.1] at hEval
                          cases fuel with
                          | zero => simp [runSymBlock] at hEval
                          | succ fuel' =>
                              simp only [runSymBlock] at hEval
                              cases htbN : origF.blocks[nextT]? with
                              | none => simp only [htbN] at hEval; cases hEval
                              | some tbNext =>
                                  simp only [htbN] at hEval
                                  cases hevN : evalSymList nodesFinal allParams effVals nextArgs with
                                  | none => simp only [hevN] at hEval; cases hEval
                                  | some nextVals =>
                                      simp only [hevN] at hEval
                                      cases hbpN : bindParams origF.valueTypes.length origF.valueTypes tbNext.params nextVals with
                                      | error _ =>
                                          simp only [hbpN] at hEval; cases hEval
                                          exact absurd rfl (bindParams_ne_trapped _ _ _ _ _ hbpN)
                                      | ok envNext =>
                                          simp only [hbpN] at hEval
                                          have hNextLt : ∀ s ∈ nextArgs, s < nodes1.length := by
                                            rcases hCTWF1 with ⟨tb0, _, hSLen, hSAll⟩
                                            intro s hs
                                            rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
                                            have hkp : k < tb0.params.length := by omega
                                            exact (hSAll k nextArgs[k] tb0.params[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkp)).1
                                          have hevN1 : evalSymList nodes1 allParams effVals nextArgs = some nextVals := by
                                            rwa [evalSymList_ext hWF1 hExt1F nextArgs hNextLt] at hevN
                                          rcases ih nodes1 nextT nextArgs nodes' destOrig destSargs fuel' mem nextVals tbNext envNext
                                            hWF1 hTyped1 hCTWF1 hRes hExtF hevN1 htbN hbpN hEval with
                                            ⟨hRestLe, tbDest, destVals, envDest, hTbD, hEvD, hBpD, hEvalD, hPeakD⟩
                                          have hPeakStep : evalV2CorePeak w origM (fuel' + 1) mem (.block fi target envStart) =
                                              evalV2CorePeak w origM fuel' mem (.block fi nextT envNext) := by
                                            rw [hStepEv.2.1]
                                            simp [runSymBlockPeak, htbN, hevN, hbpN]
                                          refine ⟨by simp; omega, tbDest, destVals, envDest, hTbD, hEvD, hBpD, ?_, ?_⟩
                                          · simpa [Nat.succ_sub_succ] using hEvalD
                                          · rw [hPeakStep]; simpa [Nat.succ_sub_succ] using hPeakD

private theorem runSymBlock_sim_trapped (w : Nat → Nat) {orig opt : ModuleV2} {cert : OptCert}
    (hRel : ValidOptRel orig opt cert)
    {fi : Nat} {origF optF : FunctionV2} {fcert : OptFuncCert}
    (hof : orig.functions[fi]? = some origF)
    (hopf : opt.functions[fi]? = some optF)
    (hcf : cert.funcs[fi]? = some fcert)
    {paramTys : List IntTy} {effTys : List (Option IntTy)}
    {nodes1 nodes2 nodes3 : List SymNode}
    {params : List UInt64} {origTerm optTerm : CanonTerm} {h1 h2 : List Nat}
    (hWF1 : ArenaWF nodes1)
    (hTyped1 : ArenaTyped paramTys effTys nodes1)
    (hCTWF1 : CanonTermWF origF nodes1 origTerm)
    (hRemap : remapOrigTerm orig origF fcert nodes1 origTerm h1 h2 = some (nodes2, optTerm))
    (hExt12 : ArenaExt nodes1 nodes2)
    (hExt23 : ArenaExt nodes2 nodes3)
    (hWF3 : ArenaWF nodes3)
    (hPM : ∀ (i : Nat) (ty : IntTy) (v : UInt64), paramTys[i]? = some ty → params[i]? = some v → maskVal ty v = v) :
    ∀ remEffs fuelOrig fuelOpt mem effVals,
      fuelOrig ≤ fuelOpt →
      (∀ (eidx : Nat) (ty : IntTy) (v : UInt64), effTys[eidx]? = some (some ty) → effVals[eidx]? = some v → maskVal ty v = v) →
      (∀ (k : Nat) (e : SymEffect), remEffs[k]? = some e → effTys[effVals.length + k]? = some (symEffectResultTy orig e)) →
      (∀ (fO' fP' : Nat), fO' < fuelOrig → fO' ≤ fP' →
        ∀ (fi' biO' biP' : Nat) (origF' optF' : FunctionV2) (fcert' : OptFuncCert)
          (origB' : BlockV2) (vals' : List UInt64) (mem' : List UInt8)
          (envO' : List UInt64) (lh1 lh2 : List Nat),
          orig.functions[fi']? = some origF' →
          opt.functions[fi']? = some optF' →
          cert.funcs[fi']? = some fcert' →
          fcert'.blocks[biO']? = some (.live biP' lh1 lh2) →
          origF'.blocks[biO']? = some origB' →
          bindParams origF'.valueTypes.length origF'.valueTypes origB'.params vals' = .ok envO' →
          evalV2Core orig fO' mem' (.block fi' biO' envO') = .error .trapped →
          ∃ optB' envP',
            optF'.blocks[biP']? = some optB' ∧
            bindParams optF'.valueTypes.length optF'.valueTypes optB'.params vals' = .ok envP' ∧
            evalV2Core opt fP' mem' (.block fi' biP' envP') = .error .trapped ∧
            evalV2CorePeak w opt fP' mem' (.block fi' biP' envP') =
              evalV2CorePeak w orig fO' mem' (.block fi' biO' envO')) →
      runSymBlock orig origF fi nodes3 params origTerm fuelOrig mem effVals remEffs = .error .trapped →
      runSymBlock opt optF fi nodes3 params optTerm fuelOpt mem effVals remEffs = .error .trapped ∧
      runSymBlockPeak w opt optF fi nodes3 params optTerm fuelOpt mem effVals remEffs =
        runSymBlockPeak w orig origF fi nodes3 params origTerm fuelOrig mem effVals remEffs := by
  intro remEffs
  induction remEffs with
  | nil =>
      intro fuelOrig fuelOpt mem effVals hFLe hEM _ hIH hRun
      cases origTerm with
      | trap =>
          simp only [remapOrigTerm] at hRemap
          split at hRemap
          · cases hRemap
            simp only [runSymBlock, runSymBlockPeak, and_self]
          · cases hRemap
      | ret sv =>
          simp only [remapOrigTerm] at hRemap
          split at hRemap
          · cases hRemap
            simp only [runSymBlock] at hRun
            cases hev : evalSym nodes3 params effVals sv with
            | none => rw [hev] at hRun; cases hRun
            | some v => rw [hev] at hRun; cases hRun
          · cases hRemap
      | jump target sargs =>
          simp only [remapOrigTerm] at hRemap
          split at hRemap
          · cases hRemap
          · cases hres : resolveEdgeHops orig origF fcert nodes1 target sargs h1 with
            | none => simp only [hres] at hRemap; cases hRemap
            | some r1 =>
                rcases r1 with ⟨nodes2', destOrig, destArgs⟩
                simp only [hres] at hRemap
                cases hlu : lookupLiveOptBlock fcert destOrig with
                | none => simp only [hlu] at hRemap; cases hRemap
                | some destOpt =>
                    simp only [hlu] at hRemap; cases hRemap
                    rcases lookupLiveOptBlock_some hlu with ⟨dh1, dh2, hDestLive⟩
                    simp only [runSymBlock, runSymBlockPeak] at hRun ⊢
                    cases fuelOrig with
                    | zero => cases hRun
                    | succ fO' =>
                        obtain ⟨fP', rfl⟩ : ∃ fP', fuelOpt = fP' + 1 := ⟨fuelOpt - 1, by omega⟩
                        dsimp only at hRun ⊢
                        cases htb : origF.blocks[target]? with
                        | none => rw [htb] at hRun; cases hRun
                        | some tb =>
                            simp only [htb] at hRun
                            cases hevl : evalSymList nodes3 params effVals sargs with
                            | none => rw [hevl] at hRun; cases hRun
                            | some startVals =>
                                simp only [hevl] at hRun
                                cases hbp : bindParams origF.valueTypes.length origF.valueTypes tb.params startVals with
                                | error e =>
                                    simp only [hbp] at hRun; cases hRun
                                    exact absurd rfl (bindParams_ne_trapped _ _ _ _ _ hbp)
                                | ok startEnv =>
                                    simp only [hbp] at hRun
                                    rcases hCTWF1 with ⟨tb', htb', hLen, hEdgeTy⟩
                                    rw [htb] at htb'; cases htb'
                                    have hStartVals1 : evalSymList nodes1 params effVals sargs = some startVals := by
                                      have hAllLt : ∀ s ∈ sargs, s < nodes1.length := by
                                        intro s hs
                                        rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
                                        have hkl : k < tb.params.length := by omega
                                        exact (hEdgeTy k sargs[k] tb.params[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkl)).1
                                      rwa [evalSymList_ext hWF1 (ArenaExt.trans hExt12 hExt23) sargs hAllLt] at hevl
                                    rcases resolveEdgeHops_sound_trapped w hRel.valOrig hof hWF3 hPM hEM
                                      h1 nodes1 target sargs nodes2 destOrig destArgs fO' mem startVals tb startEnv
                                      hWF1 hTyped1 ⟨tb, htb, hLen, hEdgeTy⟩ hres hExt23 hStartVals1 htb hbp hRun with
                                      ⟨hRemHLe, destB, destVals, destEnv, hDestB, hDestEval3, hDestBP, hJumpRed, hJumpPeak⟩
                                    rcases hIH (fO' - h1.length) fP' (by omega) (by omega)
                                      fi destOrig destOpt origF optF fcert destB destVals mem destEnv dh1 dh2
                                      hof hopf hcf hDestLive hDestB hDestBP hJumpRed with
                                      ⟨optDestB, optDestEnv, hOptDestB, hOptDestBP, hOptRun, hOptPeak⟩
                                    simp only [hbp, hOptDestB, hDestEval3, hOptDestBP, hOptRun, hJumpPeak, hOptPeak, and_self]
      | brIf sc tt sta et ea =>
          simp only [remapOrigTerm] at hRemap
          rcases hCTWF1 with ⟨hScLt, hWT, hWE⟩
          cases hr1 : resolveEdgeHops orig origF fcert nodes1 tt sta h1 with
          | none => simp only [hr1] at hRemap; cases hRemap
          | some r1 =>
              rcases r1 with ⟨nodes1', ttOrig, ttArgs⟩
              simp only [hr1] at hRemap
              cases hl1 : lookupLiveOptBlock fcert ttOrig with
              | none => simp only [hl1] at hRemap; cases hRemap
              | some ttOpt =>
                  simp only [hl1] at hRemap
                  rcases resolveEdgeHops_wf_ext hRel.valOrig hof h1 nodes1 tt sta nodes1' ttOrig ttArgs hWF1 hTyped1 hWT hr1 with
                    ⟨hExtA, hWF1', hTyped1', _⟩
                  cases hr2 : resolveEdgeHops orig origF fcert nodes1' et ea h2 with
                  | none => simp only [hr2] at hRemap; cases hRemap
                  | some r2 =>
                      rcases r2 with ⟨nodes2', etOrig, etArgs⟩
                      simp only [hr2] at hRemap
                      cases hl2 : lookupLiveOptBlock fcert etOrig with
                      | none => simp only [hl2] at hRemap; cases hRemap
                      | some etOpt =>
                          simp only [hl2] at hRemap
                          have hExtB : ArenaExt nodes1' nodes2' :=
                            (resolveEdgeHops_wf_ext hRel.valOrig hof h2 nodes1' et ea nodes2' etOrig etArgs
                              hWF1' hTyped1' (EdgeSargsWF_mono hExtA hWE) hr2).1
                          rcases lookupLiveOptBlock_some hl1 with ⟨th1, th2, hTLive⟩
                          rcases lookupLiveOptBlock_some hl2 with ⟨eh1, eh2, hELive⟩
                          have hOptEq : optTerm = if ttOpt == etOpt && ttArgs == etArgs then .jump ttOpt ttArgs else .brIf sc ttOpt ttArgs etOpt etArgs := by
                            split at hRemap <;> (cases hRemap; simp_all)
                          have hN2Eq : nodes2' = nodes2 := by
                            split at hRemap <;> (cases hRemap; rfl)
                          have hExt2'3 : ArenaExt nodes2' nodes3 := hN2Eq ▸ hExt23
                          have hExt1'3 : ArenaExt nodes1' nodes3 := ArenaExt.trans hExtB hExt2'3
                          subst hOptEq
                          cases fuelOrig with
                          | zero => simp [runSymBlock] at hRun
                          | succ fO' =>
                              obtain ⟨fP', rfl⟩ : ∃ fP', fuelOpt = fP' + 1 := ⟨fuelOpt - 1, by omega⟩
                              simp only [runSymBlock] at hRun
                              cases hsc : evalSym nodes3 params effVals sc with
                              | none => rw [hsc] at hRun; cases hRun
                              | some cv =>
                                  simp only [hsc] at hRun
                                  by_cases hTaken : (cv != 0) = true
                                  · simp only [hTaken, ↓reduceIte] at hRun
                                    cases htb : origF.blocks[tt]? with
                                    | none => rw [htb] at hRun; cases hRun
                                    | some tb =>
                                        simp only [htb] at hRun
                                        cases hevl : evalSymList nodes3 params effVals sta with
                                        | none => rw [hevl] at hRun; cases hRun
                                        | some startVals =>
                                            simp only [hevl] at hRun
                                            cases hbp : bindParams origF.valueTypes.length origF.valueTypes tb.params startVals with
                                            | error e =>
                                                simp only [hbp] at hRun; cases hRun
                                                exact absurd rfl (bindParams_ne_trapped _ _ _ _ _ hbp)
                                            | ok startEnv =>
                                                simp only [hbp] at hRun
                                                rcases hWT with ⟨tb', htb', hLen, hEdgeTy⟩
                                                rw [htb] at htb'; cases htb'
                                                have hStartVals1 : evalSymList nodes1 params effVals sta = some startVals := by
                                                  have hAllLt : ∀ s ∈ sta, s < nodes1.length := by
                                                    intro s hs
                                                    rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
                                                    have hkl : k < tb.params.length := by omega
                                                    exact (hEdgeTy k sta[k] tb.params[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkl)).1
                                                  rwa [evalSymList_ext hWF1 (ArenaExt.trans hExt12 hExt23) sta hAllLt] at hevl
                                                rcases resolveEdgeHops_sound_trapped w hRel.valOrig hof hWF3 hPM hEM
                                                  h1 nodes1 tt sta nodes1' ttOrig ttArgs fO' mem startVals tb startEnv
                                                  hWF1 hTyped1 ⟨tb, htb, hLen, hEdgeTy⟩ hr1 hExt1'3 hStartVals1 htb hbp hRun with
                                                  ⟨hRemHLe, destB, destVals, destEnv, hDestB, hDestEval3, hDestBP, hJumpRed, hJumpPeak⟩
                                                rcases hIH (fO' - h1.length) fP' (by omega) (by omega)
                                                  fi ttOrig ttOpt origF optF fcert destB destVals mem destEnv th1 th2
                                                  hof hopf hcf hTLive hDestB hDestBP hJumpRed with
                                                  ⟨optDestB, optDestEnv, hOptDestB, hOptDestBP, hOptRun, hOptPeak⟩
                                                split
                                                · simp only [runSymBlock, runSymBlockPeak, hsc, hTaken, ↓reduceIte, htb, hevl, hbp, hOptDestB, hDestEval3, hOptDestBP, hOptRun, hJumpPeak, hOptPeak, and_self]
                                                · simp only [runSymBlock, runSymBlockPeak, hsc, hTaken, ↓reduceIte, htb, hevl, hbp, hOptDestB, hDestEval3, hOptDestBP, hOptRun, hJumpPeak, hOptPeak, and_self]
                                  · have hNotTaken : (cv != 0) = false := Bool.eq_false_iff.mpr hTaken
                                    simp only [hNotTaken, Bool.false_eq_true, ↓reduceIte] at hRun
                                    cases htb : origF.blocks[et]? with
                                    | none => rw [htb] at hRun; cases hRun
                                    | some tb =>
                                        simp only [htb] at hRun
                                        cases hevl : evalSymList nodes3 params effVals ea with
                                        | none => rw [hevl] at hRun; cases hRun
                                        | some startVals =>
                                            simp only [hevl] at hRun
                                            cases hbp : bindParams origF.valueTypes.length origF.valueTypes tb.params startVals with
                                            | error e =>
                                                simp only [hbp] at hRun; cases hRun
                                                exact absurd rfl (bindParams_ne_trapped _ _ _ _ _ hbp)
                                            | ok startEnv =>
                                                simp only [hbp] at hRun
                                                rcases hWE with ⟨tb', htb', hLen, hEdgeTy⟩
                                                rw [htb] at htb'; cases htb'
                                                have hStartVals1' : evalSymList nodes1' params effVals ea = some startVals := by
                                                  have hAllLt : ∀ s ∈ ea, s < nodes1'.length := by
                                                    intro s hs
                                                    rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
                                                    have hkl : k < tb.params.length := by omega
                                                    exact Nat.lt_of_lt_of_le (hEdgeTy k ea[k] tb.params[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkl)).1 hExtA.1
                                                  rwa [evalSymList_ext hWF1' hExt1'3 ea hAllLt] at hevl
                                                rcases resolveEdgeHops_sound_trapped w hRel.valOrig hof hWF3 hPM hEM
                                                  h2 nodes1' et ea nodes2' etOrig etArgs fO' mem startVals tb startEnv
                                                  hWF1' hTyped1' (EdgeSargsWF_mono hExtA ⟨tb, htb, hLen, hEdgeTy⟩) hr2 hExt2'3 hStartVals1' htb hbp hRun with
                                                  ⟨hRemHLe, destB, destVals, destEnv, hDestB, hDestEval3, hDestBP, hJumpRed, hJumpPeak⟩
                                                rcases hIH (fO' - h2.length) fP' (by omega) (by omega)
                                                  fi etOrig etOpt origF optF fcert destB destVals mem destEnv eh1 eh2
                                                  hof hopf hcf hELive hDestB hDestBP hJumpRed with
                                                  ⟨optDestB, optDestEnv, hOptDestB, hOptDestBP, hOptRun, hOptPeak⟩
                                                split
                                                · rename_i hFold
                                                  simp only [Bool.and_eq_true, beq_iff_eq] at hFold
                                                  rcases hFold with ⟨rfl, rfl⟩
                                                  simp only [runSymBlock, runSymBlockPeak, hsc, hNotTaken, Bool.false_eq_true, ↓reduceIte, htb, hevl, hbp, hOptDestB, hDestEval3, hOptDestBP, hOptRun, hJumpPeak, hOptPeak, and_self]
                                                · simp only [runSymBlock, runSymBlockPeak, hsc, hNotTaken, Bool.false_eq_true, ↓reduceIte, htb, hevl, hbp, hOptDestB, hDestEval3, hOptDestBP, hOptRun, hJumpPeak, hOptPeak, and_self]
  | cons eff rest ih =>
      intro fuelOrig fuelOpt mem effVals hFLe hEM hET hIH hRun
      cases eff with
      | load width signed dstTy asid =>
          simp only [runSymBlock, runSymBlockPeak] at hRun ⊢
          cases heva : evalSym nodes3 params effVals asid with
          | none => rw [heva] at hRun; cases hRun
          | some av =>
              rw [heva] at hRun; dsimp only at hRun ⊢
              cases hld : memLoadLE mem av.toUInt32 width with
              | error _ =>
                  rw [hld] at hRun; cases hRun
                  exact absurd rfl (memLoadLE_ne_trapped _ _ _ _ hld)
              | ok raw =>
                  rw [hld] at hRun; dsimp only at hRun ⊢
                  let loaded := if signed then maskVal dstTy (sextToU64 width.asIntTy raw) else maskVal dstTy raw
                  have hLM : maskVal dstTy loaded = loaded := by
                    dsimp only [loaded]; split <;> exact maskVal_idem dstTy _
                  have hCurET : effTys[effVals.length]? = some (some dstTy) := by
                    simpa [symEffectResultTy] using hET 0 (.load width signed dstTy asid) rfl
                  have hEM1 : ∀ (eidx : Nat) (ty : IntTy) (v : UInt64),
                      effTys[eidx]? = some (some ty) → (effVals ++ [loaded])[eidx]? = some v → maskVal ty v = v := by
                    intro eidx ty v het hv
                    by_cases hlt : eidx < effVals.length
                    · rw [List.getElem?_append_left hlt] at hv; exact hEM eidx ty v het hv
                    · have heq : eidx = effVals.length := by
                        have hlen := lt_of_getElem?_some hv; simp at hlen; omega
                      subst heq; simp at hv; subst hv
                      rw [hCurET] at het; cases het; exact hLM
                  exact ih fuelOrig fuelOpt mem (effVals ++ [loaded]) hFLe hEM1
                    (fun k e hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hET (k + 1) e hk)
                    hIH hRun
      | store width asid vsid =>
          simp only [runSymBlock, runSymBlockPeak] at hRun ⊢
          cases heva : evalSym nodes3 params effVals asid with
          | none => rw [heva] at hRun; cases hRun
          | some av =>
              cases hevv : evalSym nodes3 params effVals vsid with
              | none => rw [heva, hevv] at hRun; cases hRun
              | some vv =>
                  rw [heva, hevv] at hRun; dsimp only at hRun ⊢
                  cases hst : memStoreLE mem av.toUInt32 width vv with
                  | error _ =>
                      rw [hst] at hRun; cases hRun
                      exact absurd rfl (memStoreLE_ne_trapped _ _ _ _ _ hst)
                  | ok mem' =>
                      rw [hst] at hRun; dsimp only at hRun ⊢
                      have hCurET : effTys[effVals.length]? = some none := by
                        simpa [symEffectResultTy] using hET 0 (.store width asid vsid) rfl
                      have hEM1 : ∀ (eidx : Nat) (ty : IntTy) (v : UInt64),
                          effTys[eidx]? = some (some ty) → (effVals ++ [0])[eidx]? = some v → maskVal ty v = v := by
                        intro eidx ty v het hv
                        by_cases hlt : eidx < effVals.length
                        · rw [List.getElem?_append_left hlt] at hv; exact hEM eidx ty v het hv
                        · have heq : eidx = effVals.length := by
                            have hlen := lt_of_getElem?_some hv; simp at hlen; omega
                          subst heq; rw [hCurET] at het; cases het
                      exact ih fuelOrig fuelOpt mem' (effVals ++ [0]) hFLe hEM1
                        (fun k e hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hET (k + 1) e hk)
                        hIH hRun
      | call callee sargs =>
          simp only [runSymBlock, runSymBlockPeak] at hRun ⊢
          cases hevl : evalSymList nodes3 params effVals sargs with
          | none => rw [hevl] at hRun; cases hRun
          | some callArgs =>
              rw [hevl] at hRun; dsimp only at hRun ⊢
              cases fuelOrig with
              | zero => cases hRun
              | succ fO' =>
                  obtain ⟨fP', rfl⟩ : ∃ fP', fuelOpt = fP' + 1 := ⟨fuelOpt - 1, by omega⟩
                  dsimp only at hRun ⊢
                  cases hocf : orig.functions[callee]? with
                  | none => rw [hocf] at hRun; cases hRun
                  | some origCF =>
                      simp only [hocf] at hRun
                      have hcLt : callee < orig.functions.length := lt_of_getElem?_some hocf
                      have hcLt2 : callee < opt.functions.length := by have := hRel.funcsLen; omega
                      have hcLt3 : callee < cert.funcs.length := by have := hRel.certLen; omega
                      have hopcf : opt.functions[callee]? = some opt.functions[callee] := List.getElem?_eq_getElem hcLt2
                      have hccf : cert.funcs[callee]? = some cert.funcs[callee] := List.getElem?_eq_getElem hcLt3
                      rcases hRel.funcRel callee origCF opt.functions[callee] cert.funcs[callee] hocf hopcf hccf with
                        ⟨_, _, _, _, _, ⟨ch1, ch2, hCEntry⟩, _⟩
                      cases hob0 : origCF.blocks[0]? with
                      | none => simp only [hob0] at hRun; cases hRun
                      | some cb0 =>
                          simp only [hob0] at hRun
                          cases hbp : bindParams origCF.valueTypes.length origCF.valueTypes cb0.params callArgs with
                          | error e =>
                              simp only [hbp] at hRun; cases hRun
                              exact absurd rfl (bindParams_ne_trapped _ _ _ _ _ hbp)
                          | ok cenvO =>
                              simp only [hbp] at hRun
                              cases hcal : evalV2Core orig fO' mem (.block callee 0 cenvO) with
                              | error e =>
                                  simp only [hcal] at hRun
                                  cases hRun
                                  rcases hIH fO' fP' (Nat.lt_succ_self _) (by omega)
                                    callee 0 0 origCF opt.functions[callee] cert.funcs[callee] cb0 callArgs mem cenvO
                                    ch1 ch2 hocf hopcf hccf hCEntry hob0 hbp hcal with
                                    ⟨optCB0, cenvP, hOptCB0, hBpP, hCalP, hPeakC⟩
                                  simp only [hopcf, hOptCB0, hBpP, hCalP, hob0, hbp, hcal, hPeakC, and_self]
                              | ok cres =>
                                  rcases cres with ⟨retValC, mem2, remOrigC⟩
                                  simp only [hcal] at hRun
                                  rcases evalBlockPair_sim w hRel fO' fP' callee 0 0
                                    origCF opt.functions[callee] cert.funcs[callee] cb0 callArgs mem cenvO
                                    retValC mem2 remOrigC ch1 ch2 (by omega) hocf hopcf hccf hCEntry hob0 hbp hcal with
                                    ⟨optCB0, cenvP, remOptC, hOptCB0, hBpP, hRmCLe, hCalP, hPeakC⟩
                                  have hRetM : maskVal origCF.retTy retValC = retValC :=
                                    evalV2Core_result_masked orig fO' mem (.block callee 0 cenvO) retValC mem2 remOrigC origCF hcal hocf
                                  have hCurET : effTys[effVals.length]? = some (some origCF.retTy) := by
                                    simpa [symEffectResultTy, hocf] using hET 0 (.call callee sargs) rfl
                                  have hEM1 : ∀ (eidx : Nat) (ty : IntTy) (v : UInt64),
                                      effTys[eidx]? = some (some ty) → (effVals ++ [retValC])[eidx]? = some v → maskVal ty v = v := by
                                    intro eidx ty v het hv
                                    by_cases hlt : eidx < effVals.length
                                    · rw [List.getElem?_append_left hlt] at hv; exact hEM eidx ty v het hv
                                    · have heq : eidx = effVals.length := by
                                        have hlen := lt_of_getElem?_some hv; simp at hlen; omega
                                      subst heq; simp at hv; subst hv
                                      rw [hCurET] at het; cases het; exact hRetM
                                  have hRest := ih (min remOrigC fO') (min remOptC fP') mem2 (effVals ++ [retValC])
                                    (by omega) hEM1
                                    (fun k e hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hET (k + 1) e hk)
                                    (fun fO'' fP'' hlt => hIH fO'' fP'' (by omega)) hRun
                                  rcases hRest with ⟨hRestRun, hRestPeak⟩
                                  refine ⟨?_, ?_⟩
                                  · simp [hopcf, hOptCB0, hBpP, hCalP, hRestRun]
                                  · simp only [hopcf, hOptCB0, hBpP, hCalP, hob0, hbp, hcal]
                                    rw [hPeakC, hRestPeak]

private theorem evalBlockPair_sim_trapped (w : Nat → Nat) {orig opt : ModuleV2} {cert : OptCert}
    (hRel : ValidOptRel orig opt cert) :
    ∀ (fuelOrig fuelOpt fi biO biP : Nat) (origF optF : FunctionV2) (fcert : OptFuncCert)
      (origB : BlockV2) (vals : List UInt64) (mem : List UInt8)
      (envO : List UInt64) (h1 h2 : List Nat),
      fuelOrig ≤ fuelOpt →
      orig.functions[fi]? = some origF →
      opt.functions[fi]? = some optF →
      cert.funcs[fi]? = some fcert →
      fcert.blocks[biO]? = some (.live biP h1 h2) →
      origF.blocks[biO]? = some origB →
      bindParams origF.valueTypes.length origF.valueTypes origB.params vals = .ok envO →
      evalV2Core orig fuelOrig mem (.block fi biO envO) = .error .trapped →
      ∃ optB envP,
        optF.blocks[biP]? = some optB ∧
        bindParams optF.valueTypes.length optF.valueTypes optB.params vals = .ok envP ∧
        evalV2Core opt fuelOpt mem (.block fi biP envP) = .error .trapped ∧
        evalV2CorePeak w opt fuelOpt mem (.block fi biP envP) =
          evalV2CorePeak w orig fuelOrig mem (.block fi biO envO) := by
  intro fuelOrig
  induction fuelOrig using Nat.strongRecOn with
  | ind fuelOrig ih =>
      intro fuelOpt fi biO biP origF optF fcert origB vals mem envO h1 h2
            hFLe hof hopf hcf hLive hob hBO hEvalO
      rcases hRel.funcRel fi origF optF fcert hof hopf hcf with ⟨_, _, _, _, _, _, hRuleAll⟩
      have hRule := hRuleAll biO (.live biP h1 h2) hLive
      simp only [validateOptBlockRule, hob] at hRule
      unfold validateOptLiveBlock at hRule
      cases hopb : optF.blocks[biP]? with
      | none => simp only [hopb] at hRule; cases hRule
      | some optB =>
          simp only [hopb] at hRule
          split at hRule
          · cases hRule
          · rename_i hPTNotF
            have hPT : paramTypesMatch origF origB.params optF optB.params = true := by
              cases hm : paramTypesMatch origF origB.params optF optB.params <;> simp [hm] at hPTNotF ⊢
            have hParamsLen : origB.params.length = optB.params.length := by
              unfold paramTypesMatch at hPT
              simp only [Bool.and_eq_true, beq_iff_eq] at hPT
              exact hPT.1
            cases hs1 : symExecBlock orig origF origB [] with
            | none => simp only [hs1] at hRule; cases hRule
            | some r1 =>
                rcases r1 with ⟨nodes1, origEff, origTerm⟩
                simp only [hs1] at hRule
                cases hrm : remapOrigTerm orig origF fcert nodes1 origTerm h1 h2 with
                | none => simp only [hrm] at hRule; cases hRule
                | some r2 =>
                    rcases r2 with ⟨nodes2, mappedOrigTerm⟩
                    simp only [hrm] at hRule
                    cases hs2 : symExecBlock opt optF optB nodes2 with
                    | none => simp only [hs2] at hRule; cases hRule
                    | some r3 =>
                        rcases r3 with ⟨nodes3, optEff, optTerm⟩
                        simp only [hs2] at hRule
                        simp only [Bool.and_eq_true, beq_iff_eq] at hRule
                        rcases hRule with ⟨hEffEq, hTermEq⟩
                        subst hEffEq hTermEq
                        have hFuncOrig : validateFunctionV2 orig origF = true := by
                          have hvo := hRel.valOrig; unfold validateModuleV2 at hvo
                          simp only [Bool.and_eq_true, List.all_eq_true] at hvo
                          exact hvo.2 origF (List.mem_of_getElem? hof)
                        have hFuncOpt : validateFunctionV2 opt optF = true := by
                          have hvopt := hRel.valOpt; unfold validateModuleV2 at hvopt
                          simp only [Bool.and_eq_true, List.all_eq_true] at hvopt
                          exact hvopt.2 optF (List.mem_of_getElem? hopf)
                        rcases validateFunctionV2_blocks hFuncOrig biO origB hob with ⟨dgO, _, hDgOLen, hValBO⟩
                        rcases validateFunctionV2_blocks hFuncOpt biP optB hopb with ⟨dgP, _, hDgPLen, hValBP⟩
                        let effTys := origEff.map (symEffectResultTy orig)
                        have hEffTysOrig : ∀ (k : Nat) (e : SymEffect), origEff[k]? = some e → effTys[k]? = some (symEffectResultTy orig e) := by
                          intro k e hk; simp [effTys, hk]
                        have hEffTysOpt : ∀ (k : Nat) (e : SymEffect), origEff[k]? = some e → effTys[k]? = some (symEffectResultTy opt e) := by
                          intro k e hk
                          have h1' := hEffTysOrig k e hk
                          suffices symEffectResultTy orig e = symEffectResultTy opt e by rw [← this]; exact h1'
                          cases e with
                          | load _ _ _ _ | store _ _ _ => rfl
                          | call callee _ =>
                              simp only [symEffectResultTy]
                              by_cases hc : callee < orig.functions.length
                              · have hc2 : callee < opt.functions.length := by have := hRel.funcsLen; omega
                                have hc3 : callee < cert.funcs.length := by have := hRel.certLen; omega
                                have hcf1 : orig.functions[callee]? = some orig.functions[callee] := List.getElem?_eq_getElem hc
                                have hcf2 : opt.functions[callee]? = some opt.functions[callee] := List.getElem?_eq_getElem hc2
                                have hcf3 : cert.funcs[callee]? = some cert.funcs[callee] := List.getElem?_eq_getElem hc3
                                rw [hcf1, hcf2]
                                rcases hRel.funcRel callee _ _ _ hcf1 hcf2 hcf3 with ⟨_, hrt, _, _, _, _, _⟩
                                simp [hrt]
                              · have hc2 : ¬ callee < opt.functions.length := by have := hRel.funcsLen; omega
                                rw [List.getElem?_eq_none (Nat.le_of_not_lt hc), List.getElem?_eq_none (Nat.le_of_not_lt hc2)]
                        have hWF0 : ArenaWF [] := fun _ _ h => by cases h
                        have hTyped0 : ArenaTyped (blockParamTys origF origB.params) effTys [] :=
                          ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
                        rcases symExecBlock_wf_ext hWF0 hTyped0 hEffTysOrig hDgOLen hValBO hs1 with
                          ⟨_, hWF1, hTyped1, hCTWF1⟩
                        rcases remapOrigTerm_wf_ext hRel.valOrig hof hWF1 hTyped1 hCTWF1 hrm with
                          ⟨hExt12, hWF2, hTyped2⟩
                        have hPTysEq := blockParamTys_eq_of_paramTypesMatch origF optF origB.params optB.params hPT
                        have hTyped2Opt : ArenaTyped (blockParamTys optF optB.params) effTys nodes2 := by
                          rw [← hPTysEq]; exact hTyped2
                        rcases symExecBlock_wf_ext hWF2 hTyped2Opt hEffTysOpt hDgPLen hValBP hs2 with
                          ⟨hExt23, hWF3, _, _⟩
                        have hLenV : origB.params.length = vals.length := by
                          unfold bindParams at hBO
                          cases hne : (origB.params.length != vals.length) with
                          | true => simp [hne] at hBO
                          | false => exact bne_eq_false_iff_eq.mp hne
                        have hBindOpt : ∃ envP, bindParams optF.valueTypes.length optF.valueTypes optB.params vals = .ok envP := by
                          unfold bindParams
                          have hLenP : optB.params.length = vals.length := by omega
                          simp only [hLenP, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                          unfold validateSingleBlockV2 at hValBP; dsimp only at hValBP
                          cases hvp : validateBlockParams optF.valueTypes.length optB.params dgP (List.replicate optF.valueTypes.length false) with
                          | none => simp only [hvp] at hValBP; cases hValBP
                          | some p =>
                              rcases p with ⟨dg1, db1⟩
                              exact bindParams_ok_of_valid optF optB.params vals dgP _ dg1 db1
                                (List.replicate optF.valueTypes.length 0) hLenP (by simp) hDgPLen (by simp) hvp
                        rcases hBindOpt with ⟨envP, hBP⟩
                        have hOrigEv := evalBlock_eq_runSymBlock w 0 0 hRel.valOrig hof hob hWF0 hTyped0 hEffTysOrig
                          hs1 (ArenaExt.trans hExt12 hExt23) hWF3 hBO (fuel := fuelOrig) (mem := mem)
                        have hOptEv := evalBlock_eq_runSymBlock w 0 0 hRel.valOpt hopf hopb hWF2 hTyped2Opt hEffTysOpt
                          hs2 (ArenaExt.refl nodes3) hWF3 hBP (fuel := fuelOpt) (mem := mem)
                        have hParamsMaskEq := maskParamList_eq_of_paramTypesMatch origF optF origB.params optB.params vals hPT
                        have hPTys0 : ∀ (k p : Nat), origB.params[k]? = some p → ∃ ty, origF.valueTypes[p]? = some ty := by
                          unfold validateSingleBlockV2 at hValBO; dsimp only at hValBO
                          cases hvp : validateBlockParams origF.valueTypes.length origB.params dgO (List.replicate origF.valueTypes.length false) with
                          | none => simp only [hvp] at hValBO; cases hValBO
                          | some p1 =>
                              rcases p1 with ⟨dg1, db1⟩
                              have hGo : ∀ ps dg db dg' db', dg.length = origF.valueTypes.length →
                                  validateBlockParams origF.valueTypes.length ps dg db = some (dg', db') →
                                  ∀ (k p : Nat), ps[k]? = some p → ∃ ty, origF.valueTypes[p]? = some ty := by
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
                                                  have hqLt : q < origF.valueTypes.length := by rw [← hdl]; exact lt_of_getElem?_some hgq
                                                  exact ⟨origF.valueTypes[q], by simp [hqLt]⟩
                                              | succ k' => exact ihq _ _ _ _ (by simp [hdl]) hv k' p hk
                              exact hGo origB.params dgO _ dg1 db1 hDgOLen hvp
                        have hPM : ∀ (i : Nat) (ty : IntTy) (v : UInt64),
                            (blockParamTys origF origB.params)[i]? = some ty →
                            (maskParamList origF origB.params vals)[i]? = some v → maskVal ty v = v :=
                          fun i ty v hpt hv => maskParamList_masked origF origB.params vals i ty v hPTys0 hpt hv
                        rw [hOrigEv.1] at hEvalO
                        rcases runSymBlock_sim_trapped w hRel hof hopf hcf hWF1 hTyped1 hCTWF1 hrm hExt12 hExt23 hWF3 hPM
                          origEff fuelOrig fuelOpt mem [] hFLe
                          (fun _ _ _ _ h => by cases h) (by simpa using hEffTysOrig)
                          (fun fO' fP' hlt hle fi' biO' biP' origF' optF' fcert' origB' vals' mem' envO' lh1 lh2 =>
                            ih fO' hlt fP' fi' biO' biP' origF' optF' fcert' origB' vals' mem' envO' lh1 lh2 hle)
                          hEvalO with
                          ⟨hOptRun, hOptPeak⟩
                        refine ⟨optB, envP, rfl, hBP, ?_, ?_⟩
                        · rw [hOptEv.1, ← hParamsMaskEq]; exact hOptRun
                        · rw [hOptEv.2.1, hOrigEv.2.1, ← hParamsMaskEq]; exact hOptPeak

/-- **Gate 1 Trap Preservation Theorem (`validateIrOpt_sound_trapped`)**:
    Forward bounded-fuel preservation of explicit `.error .trapped` aborts: if
    `validateIrOpt orig opt cert = true` and `evalModuleV2 orig` traps at `fuel`,
    then `evalModuleV2 opt` also traps at the same `fuel`. -/
theorem validateIrOpt_sound_trapped (orig opt : ModuleV2) (cert : OptCert)
    (hVal : validateIrOpt orig opt cert = true)
    (funcIdx : Nat) (args : List UInt64) (initMem : List UInt8) (fuel : Nat)
    (hOrig : evalModuleV2 orig funcIdx args initMem fuel = .error .trapped) :
    evalModuleV2 opt funcIdx args initMem fuel = .error .trapped := by
  have hRel := validOptRel_of_validateIrOpt hVal
  unfold evalModuleV2 at hOrig ⊢
  simp only [hRel.valOrig, hRel.valOpt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOrig ⊢
  cases hof : orig.functions[funcIdx]? with
  | none => rw [hof] at hOrig; cases hOrig
  | some origF =>
      rw [hof] at hOrig
      have hfiLt : funcIdx < orig.functions.length := lt_of_getElem?_some hof
      have hfiLt2 : funcIdx < opt.functions.length := by have := hRel.funcsLen; omega
      have hfiLt3 : funcIdx < cert.funcs.length := by have := hRel.certLen; omega
      have hopf : opt.functions[funcIdx]? = some opt.functions[funcIdx] := List.getElem?_eq_getElem hfiLt2
      have hcf : cert.funcs[funcIdx]? = some cert.funcs[funcIdx] := List.getElem?_eq_getElem hfiLt3
      rw [hopf]
      rcases hRel.funcRel funcIdx origF opt.functions[funcIdx] cert.funcs[funcIdx] hof hopf hcf with
        ⟨hPC, _, _, _, _, ⟨eh1, eh2, hEntry⟩, _⟩
      simp only [hPC, hRel.memSize] at hOrig ⊢
      split at hOrig
      · cases hOrig
      · split at hOrig
        · cases hOrig
        · rename_i hne1 hne2
          simp only [hne1, hne2]
          unfold evalFuncV2 at hOrig ⊢
          cases fuel with
          | zero => cases hOrig
          | succ fuel' =>
              simp only [hof, hopf] at hOrig ⊢
              cases hob0 : origF.blocks[0]? with
              | none => simp only [hob0] at hOrig; cases hOrig
              | some origB0 =>
                  simp only [hob0] at hOrig
                  cases hbo : bindParams origF.valueTypes.length origF.valueTypes origB0.params args with
                  | error e =>
                      simp only [hbo] at hOrig; cases hOrig
                      exact absurd rfl (bindParams_ne_trapped _ _ _ _ _ hbo)
                  | ok envO =>
                      simp only [hbo] at hOrig
                      cases hev : evalV2Core orig fuel' initMem (.block funcIdx 0 envO) with
                      | error e =>
                          simp only [hev] at hOrig; cases hOrig
                          rcases evalBlockPair_sim_trapped (fun _ => 1) hRel fuel' fuel' funcIdx 0 0
                            origF opt.functions[funcIdx] cert.funcs[funcIdx] origB0 args initMem envO
                            eh1 eh2 (Nat.le_refl _) hof hopf hcf hEntry hob0 hbo hev with
                            ⟨optB0, envP, hOptB0, hBpP, hEvalP, _⟩
                          simp [hOptB0, hBpP, hEvalP]
                      | ok resO => rcases resO with ⟨_, _, _⟩; simp only [hev] at hOrig; cases hOrig

/-- **Gate 1 Peak Call-Stack Preservation on Trapping Runs (`validateIrOpt_peak_eq_trapped`)**:
    `opt` and `orig` have the exact same peak active call-stack weight under any per-function
    weight `w` on every trapping execution. -/
theorem validateIrOpt_peak_eq_trapped (orig opt : ModuleV2) (cert : OptCert) (w : Nat → Nat)
    (hVal : validateIrOpt orig opt cert = true)
    (funcIdx : Nat) (args : List UInt64) (initMem : List UInt8) (fuel : Nat)
    (hOrig : evalModuleV2 orig funcIdx args initMem fuel = .error .trapped) :
    evalFuncV2Peak w opt funcIdx args initMem fuel =
    evalFuncV2Peak w orig funcIdx args initMem fuel := by
  have hRel := validOptRel_of_validateIrOpt hVal
  unfold evalModuleV2 at hOrig
  simp only [hRel.valOrig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOrig
  cases hof : orig.functions[funcIdx]? with
  | none => simp only [hof] at hOrig; cases hOrig
  | some origF =>
      simp only [hof] at hOrig
      have hfiLt : funcIdx < orig.functions.length := lt_of_getElem?_some hof
      have hfiLt2 : funcIdx < opt.functions.length := by have := hRel.funcsLen; omega
      have hfiLt3 : funcIdx < cert.funcs.length := by have := hRel.certLen; omega
      have hopf : opt.functions[funcIdx]? = some opt.functions[funcIdx] := List.getElem?_eq_getElem hfiLt2
      have hcf : cert.funcs[funcIdx]? = some cert.funcs[funcIdx] := List.getElem?_eq_getElem hfiLt3
      rcases hRel.funcRel funcIdx origF opt.functions[funcIdx] cert.funcs[funcIdx] hof hopf hcf with
        ⟨_, _, _, _, _, ⟨eh1, eh2, hEntry⟩, _⟩
      split at hOrig
      · cases hOrig
      · split at hOrig
        · cases hOrig
        · unfold evalFuncV2 at hOrig
          unfold evalFuncV2Peak
          cases fuel with
          | zero => cases hOrig
          | succ fuel' =>
              simp only [hof, hopf] at hOrig ⊢
              cases hob0 : origF.blocks[0]? with
              | none => simp only [hob0] at hOrig; cases hOrig
              | some origB0 =>
                  simp only [hob0] at hOrig
                  cases hbo : bindParams origF.valueTypes.length origF.valueTypes origB0.params args with
                  | error e =>
                      simp only [hbo] at hOrig; cases hOrig
                      exact absurd rfl (bindParams_ne_trapped _ _ _ _ _ hbo)
                  | ok envO =>
                      simp only [hbo] at hOrig
                      cases hev : evalV2Core orig fuel' initMem (.block funcIdx 0 envO) with
                      | error e =>
                          simp only [hev] at hOrig; cases hOrig
                          rcases evalBlockPair_sim_trapped w hRel fuel' fuel' funcIdx 0 0
                            origF opt.functions[funcIdx] cert.funcs[funcIdx] origB0 args initMem envO
                            eh1 eh2 (Nat.le_refl _) hof hopf hcf hEntry hob0 hbo hev with
                            ⟨optB0, envP, hOptB0, hBpP, _, hPeakP⟩
                          simp only [hOptB0, hBpP, hbo, hPeakP]
                      | ok resO => rcases resO with ⟨_, _, _⟩; simp only [hev] at hOrig; cases hOrig

/-! ## Section 6: Dead-Block Unreachability & Target-Independent Branch Provenance -/

private theorem resolveEdgeHops_visits_false {origM : ModuleV2} {origF : FunctionV2}
    {fcert : OptFuncCert} {fi tFi tBi : Nat} {paramTys : List IntTy} {effTys : List (Option IntTy)}
    {allParams effVals : List UInt64} {nodesFinal : List SymNode}
    (hModVal : validateModuleV2 origM = true)
    (hf : origM.functions[fi]? = some origF)
    (hWFF : ArenaWF nodesFinal)
    (hPM : ∀ (i : Nat) (ty : IntTy) (v : UInt64), paramTys[i]? = some ty → allParams[i]? = some v → maskVal ty v = v)
    (hEM : ∀ (eidx : Nat) (ty : IntTy) (v : UInt64), effTys[eidx]? = some (some ty) → effVals[eidx]? = some v → maskVal ty v = v)
    (hDeadTarget : fi = tFi → fcert.blocks[tBi]? = some .dead) :
    ∀ hops nodes target sargs nodes' destOrig destSargs fuel mem startVals tbStart envStart,
      ArenaWF nodes →
      ArenaTyped paramTys effTys nodes →
      EdgeSargsWF origF nodes target sargs →
      resolveEdgeHops origM origF fcert nodes target sargs hops = some (nodes', destOrig, destSargs) →
      ArenaExt nodes' nodesFinal →
      evalSymList nodes allParams effVals sargs = some startVals →
      origF.blocks[target]? = some tbStart →
      bindParams origF.valueTypes.length origF.valueTypes tbStart.params startVals = .ok envStart →
      (∀ f' tbD dVals envD, f' ≤ fuel →
        origF.blocks[destOrig]? = some tbD →
        evalSymList nodesFinal allParams effVals destSargs = some dVals →
        bindParams origF.valueTypes.length origF.valueTypes tbD.params dVals = .ok envD →
        evalV2CoreVisits origM tFi tBi f' mem (.block fi destOrig envD) = false) →
      evalV2CoreVisits origM tFi tBi fuel mem (.block fi target envStart) = false := by
  intro hops
  induction hops with
  | nil =>
      intro nodes target sargs nodes' destOrig destSargs fuel mem startVals tbStart envStart
            hWF _ hE hRes hExtF hEv hTb hBind hDest
      simp [resolveEdgeHops] at hRes
      rcases hRes with ⟨rfl, rfl, rfl⟩
      rcases hE with ⟨tb0, _, hSLen, hSAll⟩
      have hSLt : ∀ s ∈ sargs, s < nodes.length := by
        intro s hs
        rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
        have hkp : k < tb0.params.length := by omega
        exact (hSAll k sargs[k] tb0.params[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkp)).1
      have hEvF : evalSymList nodesFinal allParams effVals sargs = some startVals := by
        rw [evalSymList_ext hWF hExtF sargs hSLt]; exact hEv
      exact hDest fuel tbStart startVals envStart (Nat.le_refl _) hTb hEvF hBind
  | cons hop rest ih =>
      intro nodes target sargs nodes' destOrig destSargs fuel mem startVals tbStart envStart
            hWF hTyped hE hRes hExtF hEv hTb hBind hDest
      simp only [resolveEdgeHops] at hRes
      split at hRes
      · cases hRes
      · rename_i hne
        have htEq : target = hop := by
          cases hb : (target != hop) with
          | true => exact absurd hb hne
          | false => exact bne_eq_false_iff_eq.mp hb
        subst htEq
        rw [hTb] at hRes
        cases hrl : fcert.blocks[target]? with
        | none => simp only [hrl] at hRes; cases hRes
        | some rule =>
            simp only [hrl] at hRes
            split at hRes
            · cases hRes
            · rename_i hNotDead
              have hNeqTarget : (fi == tFi && target == tBi) = false := by
                by_cases hfeq : fi = tFi
                · by_cases hteq : target = tBi
                  · subst hfeq hteq
                    have hd := hDeadTarget rfl
                    rw [hd] at hrl; cases hrl
                    simp [isDeadRule] at hNotDead
                  · simp [hteq]
                · simp [hfeq]
              cases hsym : symExecBlockWithArgs origM origF tbStart nodes sargs with
              | none => simp only [hsym] at hRes; cases hRes
              | some sr =>
                  rcases sr with ⟨nodes1, hopEffs, hopTerm⟩
                  simp only [hsym] at hRes
                  cases hopEffs with
                  | cons _ _ => cases hRes
                  | nil =>
                      cases hopTerm with
                      | ret _ | trap | brIf _ _ _ _ _ => cases hRes
                      | jump nextT nextArgs =>
                          rcases symExecBlockWithArgs_wf_ext hModVal hf hTb hWF hTyped hE hsym with
                            ⟨_, hWF1, hTyped1, hCTWF1⟩
                          rcases resolveEdgeHops_wf_ext hModVal hf rest nodes1 nextT nextArgs nodes' destOrig destSargs
                            hWF1 hTyped1 hCTWF1 hRes with ⟨hExt2, _, _, _⟩
                          have hExt1F : ArenaExt nodes1 nodesFinal := ArenaExt.trans hExt2 hExtF
                          have hStepEv := evalBlockWithArgs_eq_runSymBlock (fun _ => 1) tFi tBi hModVal hf hTb
                            hWF hTyped hPM hEM hE hEv hsym hExt1F hWFF hBind (fuel := fuel) (mem := mem)
                          rw [hStepEv.2.2, hNeqTarget, Bool.false_or]
                          cases fuel with
                          | zero => rfl
                          | succ fuel' =>
                              simp only [runSymBlockVisits]
                              cases htbN : origF.blocks[nextT]? with
                              | none => rfl
                              | some tbNext =>
                                  dsimp only
                                  cases hevN : evalSymList nodesFinal allParams effVals nextArgs with
                                  | none => rfl
                                  | some nextVals =>
                                      dsimp only
                                      cases hbpN : bindParams origF.valueTypes.length origF.valueTypes tbNext.params nextVals with
                                      | error _ => rfl
                                      | ok envNext =>
                                          dsimp only
                                          have hNextLt : ∀ s ∈ nextArgs, s < nodes1.length := by
                                            rcases hCTWF1 with ⟨tb0, _, hSLen, hSAll⟩
                                            intro s hs
                                            rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
                                            have hkp : k < tb0.params.length := by omega
                                            exact (hSAll k nextArgs[k] tb0.params[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkp)).1
                                          have hevN1 : evalSymList nodes1 allParams effVals nextArgs = some nextVals := by
                                            rwa [evalSymList_ext hWF1 hExt1F nextArgs hNextLt] at hevN
                                          exact ih nodes1 nextT nextArgs nodes' destOrig destSargs fuel' mem nextVals tbNext envNext
                                            hWF1 hTyped1 hCTWF1 hRes hExtF hevN1 htbN hbpN
                                            (fun f' tbD dVals envD hfle => hDest f' tbD dVals envD (by omega))

private theorem runSymBlockVisits_dead_false {orig opt : ModuleV2} {cert : OptCert}
    (hRel : ValidOptRel orig opt cert)
    {tFi tBi : Nat} {tCert : OptFuncCert}
    (htc : cert.funcs[tFi]? = some tCert)
    (htDead : tCert.blocks[tBi]? = some .dead)
    {fi : Nat} {origF optF : FunctionV2} {fcert : OptFuncCert}
    (hof : orig.functions[fi]? = some origF)
    (_hopf : opt.functions[fi]? = some optF)
    (hcf : cert.funcs[fi]? = some fcert)
    {paramTys : List IntTy} {effTys : List (Option IntTy)}
    {nodes1 nodes2 nodes3 : List SymNode}
    {params : List UInt64} {origTerm optTerm : CanonTerm} {h1 h2 : List Nat}
    (hWF1 : ArenaWF nodes1)
    (hTyped1 : ArenaTyped paramTys effTys nodes1)
    (hCTWF1 : CanonTermWF origF nodes1 origTerm)
    (hRemap : remapOrigTerm orig origF fcert nodes1 origTerm h1 h2 = some (nodes2, optTerm))
    (hExt12 : ArenaExt nodes1 nodes2)
    (hExt23 : ArenaExt nodes2 nodes3)
    (hWF3 : ArenaWF nodes3)
    (hPM : ∀ (i : Nat) (ty : IntTy) (v : UInt64), paramTys[i]? = some ty → params[i]? = some v → maskVal ty v = v) :
    ∀ remEffs fuel mem effVals,
      (∀ (eidx : Nat) (ty : IntTy) (v : UInt64), effTys[eidx]? = some (some ty) → effVals[eidx]? = some v → maskVal ty v = v) →
      (∀ (k : Nat) (e : SymEffect), remEffs[k]? = some e → effTys[effVals.length + k]? = some (symEffectResultTy orig e)) →
      (∀ (f' : Nat), f' < fuel →
        ∀ (fi' biO' biP' : Nat) (origF' : FunctionV2) (fcert' : OptFuncCert)
          (origB' : BlockV2) (vals' : List UInt64) (mem' : List UInt8) (envO' : List UInt64) (lh1 lh2 : List Nat),
          orig.functions[fi']? = some origF' →
          cert.funcs[fi']? = some fcert' →
          fcert'.blocks[biO']? = some (.live biP' lh1 lh2) →
          origF'.blocks[biO']? = some origB' →
          bindParams origF'.valueTypes.length origF'.valueTypes origB'.params vals' = .ok envO' →
          evalV2CoreVisits orig tFi tBi f' mem' (.block fi' biO' envO') = false) →
      runSymBlockVisits orig origF fi tFi tBi nodes3 params origTerm fuel mem effVals remEffs = false := by
  have hDeadHere : fi = tFi → fcert.blocks[tBi]? = some .dead := by
    intro hfeq; subst hfeq; rw [htc] at hcf; cases hcf; exact htDead
  intro remEffs
  induction remEffs with
  | nil =>
      intro fuel mem effVals hEM _ hIH
      cases origTerm with
      | ret _ | trap => rfl
      | jump target sargs =>
          simp only [remapOrigTerm] at hRemap
          split at hRemap
          · cases hRemap
          · cases hres : resolveEdgeHops orig origF fcert nodes1 target sargs h1 with
            | none => simp only [hres] at hRemap; cases hRemap
            | some r1 =>
                rcases r1 with ⟨nodes2', destOrig, destArgs⟩
                simp only [hres] at hRemap
                cases hlu : lookupLiveOptBlock fcert destOrig with
                | none => simp only [hlu] at hRemap; cases hRemap
                | some destOpt =>
                    simp only [hlu] at hRemap; cases hRemap
                    rcases lookupLiveOptBlock_some hlu with ⟨dh1, dh2, hDestLive⟩
                    simp only [runSymBlockVisits]
                    cases fuel with
                    | zero => rfl
                    | succ fuel' =>
                        cases htb : origF.blocks[target]? with
                        | none => rfl
                        | some tbStart =>
                            dsimp only
                            cases hev : evalSymList nodes3 params effVals sargs with
                            | none => rfl
                            | some startVals =>
                                dsimp only
                                cases hbp : bindParams origF.valueTypes.length origF.valueTypes tbStart.params startVals with
                                | error _ => rfl
                                | ok envStart =>
                                    dsimp only
                                    have hSLt : ∀ s ∈ sargs, s < nodes1.length := by
                                      rcases hCTWF1 with ⟨tb0, _, hSLen, hSAll⟩
                                      intro s hs
                                      rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
                                      have hkp : k < tb0.params.length := by omega
                                      exact (hSAll k sargs[k] tb0.params[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkp)).1
                                    have hev1 : evalSymList nodes1 params effVals sargs = some startVals := by
                                      rwa [evalSymList_ext hWF1 (ArenaExt.trans hExt12 hExt23) sargs hSLt] at hev
                                    exact resolveEdgeHops_visits_false hRel.valOrig hof hWF3 hPM hEM hDeadHere
                                      h1 nodes1 target sargs nodes2 destOrig destArgs fuel' mem startVals tbStart envStart
                                      hWF1 hTyped1 hCTWF1 hres hExt23 hev1 htb hbp
                                      (fun f' tbD dVals envD hfle htbD _ hbpD =>
                                        hIH f' (by omega) fi destOrig destOpt origF fcert tbD dVals mem envD dh1 dh2
                                          hof hcf hDestLive htbD hbpD)
      | brIf sc tt sta et ea =>
          simp only [remapOrigTerm] at hRemap
          rcases hCTWF1 with ⟨_, hWT, hWE⟩
          cases hr1 : resolveEdgeHops orig origF fcert nodes1 tt sta h1 with
          | none => simp only [hr1] at hRemap; cases hRemap
          | some r1 =>
              rcases r1 with ⟨nodes1', ttOrig, ttArgs⟩
              simp only [hr1] at hRemap
              cases hl1 : lookupLiveOptBlock fcert ttOrig with
              | none => simp only [hl1] at hRemap; cases hRemap
              | some ttOpt =>
                  simp only [hl1] at hRemap
                  rcases resolveEdgeHops_wf_ext hRel.valOrig hof h1 nodes1 tt sta nodes1' ttOrig ttArgs hWF1 hTyped1 hWT hr1 with
                    ⟨hExt11', hWF1', hTyped1', _⟩
                  cases hr2 : resolveEdgeHops orig origF fcert nodes1' et ea h2 with
                  | none => simp only [hr2] at hRemap; cases hRemap
                  | some r2 =>
                      rcases r2 with ⟨nodes2', etOrig, etArgs⟩
                      simp only [hr2] at hRemap
                      cases hl2 : lookupLiveOptBlock fcert etOrig with
                      | none => simp only [hl2] at hRemap; cases hRemap
                      | some etOpt =>
                          simp only [hl2] at hRemap
                          rcases resolveEdgeHops_wf_ext hRel.valOrig hof h2 nodes1' et ea nodes2' etOrig etArgs
                            hWF1' hTyped1' (EdgeSargsWF_mono hExt11' hWE) hr2 with ⟨hExt1'2, _, _, _⟩
                          rcases lookupLiveOptBlock_some hl1 with ⟨th1, th2, hTLive⟩
                          rcases lookupLiveOptBlock_some hl2 with ⟨eh1, eh2, hELive⟩
                          have hExt1'3 : ArenaExt nodes1' nodes3 := by
                            split at hRemap <;> (cases hRemap; exact ArenaExt.trans hExt1'2 hExt23)
                          have hExt2'3 : ArenaExt nodes2' nodes3 := by
                            split at hRemap <;> (cases hRemap; exact hExt23)
                          simp only [runSymBlockVisits]
                          cases fuel with
                          | zero => rfl
                          | succ fuel' =>
                              cases hcv : evalSym nodes3 params effVals sc with
                              | none => rfl
                              | some cv =>
                                  dsimp only
                                  by_cases hnz : (cv != 0) = true
                                  · simp only [hnz, ↓reduceIte]
                                    cases htb : origF.blocks[tt]? with
                                    | none => rfl
                                    | some tbStart =>
                                        dsimp only
                                        cases hev : evalSymList nodes3 params effVals sta with
                                        | none => rfl
                                        | some startVals =>
                                            dsimp only
                                            cases hbp : bindParams origF.valueTypes.length origF.valueTypes tbStart.params startVals with
                                            | error _ => rfl
                                            | ok envStart =>
                                                dsimp only
                                                have hSLt : ∀ s ∈ sta, s < nodes1.length := by
                                                  rcases hWT with ⟨tb0, _, hSLen, hSAll⟩
                                                  intro s hs
                                                  rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
                                                  have hkp : k < tb0.params.length := by omega
                                                  exact (hSAll k sta[k] tb0.params[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkp)).1
                                                have hev1 : evalSymList nodes1 params effVals sta = some startVals := by
                                                  rwa [evalSymList_ext hWF1 (ArenaExt.trans hExt11' hExt1'3) sta hSLt] at hev
                                                exact resolveEdgeHops_visits_false hRel.valOrig hof hWF3 hPM hEM hDeadHere
                                                  h1 nodes1 tt sta nodes1' ttOrig ttArgs fuel' mem startVals tbStart envStart
                                                  hWF1 hTyped1 hWT hr1 hExt1'3 hev1 htb hbp
                                                  (fun f' tbD dVals envD hfle htbD _ hbpD =>
                                                    hIH f' (by omega) fi ttOrig ttOpt origF fcert tbD dVals mem envD th1 th2
                                                      hof hcf hTLive htbD hbpD)
                                  · have hnzF : (cv != 0) = false := Bool.eq_false_iff.mpr hnz
                                    simp only [hnzF, Bool.false_eq_true, ↓reduceIte]
                                    cases htb : origF.blocks[et]? with
                                    | none => rfl
                                    | some tbStart =>
                                        dsimp only
                                        cases hev : evalSymList nodes3 params effVals ea with
                                        | none => rfl
                                        | some startVals =>
                                            dsimp only
                                            cases hbp : bindParams origF.valueTypes.length origF.valueTypes tbStart.params startVals with
                                            | error _ => rfl
                                            | ok envStart =>
                                                dsimp only
                                                have hWE' := EdgeSargsWF_mono hExt11' hWE
                                                have hSLt : ∀ s ∈ ea, s < nodes1'.length := by
                                                  rcases hWE' with ⟨tb0, _, hSLen, hSAll⟩
                                                  intro s hs
                                                  rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
                                                  have hkp : k < tb0.params.length := by omega
                                                  exact (hSAll k ea[k] tb0.params[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkp)).1
                                                have hev1 : evalSymList nodes1' params effVals ea = some startVals := by
                                                  rwa [evalSymList_ext hWF1' hExt1'3 ea hSLt] at hev
                                                exact resolveEdgeHops_visits_false hRel.valOrig hof hWF3 hPM hEM hDeadHere
                                                  h2 nodes1' et ea nodes2' etOrig etArgs fuel' mem startVals tbStart envStart
                                                  hWF1' hTyped1' hWE' hr2 hExt2'3 hev1 htb hbp
                                                  (fun f' tbD dVals envD hfle htbD _ hbpD =>
                                                    hIH f' (by omega) fi etOrig etOpt origF fcert tbD dVals mem envD eh1 eh2
                                                      hof hcf hELive htbD hbpD)
  | cons eff rest ih =>
      intro fuel mem effVals hEM hET hIH
      cases eff with
      | load width signed dstTy asid =>
          simp only [runSymBlockVisits]
          cases evalSym nodes3 params effVals asid with
          | none => rfl
          | some av =>
              dsimp only
              cases memLoadLE mem av.toUInt32 width with
              | error _ => rfl
              | ok raw =>
                  dsimp only
                  let loaded := if signed then maskVal dstTy (sextToU64 width.asIntTy raw) else maskVal dstTy raw
                  have hLM : maskVal dstTy loaded = loaded := by
                    dsimp only [loaded]; split <;> exact maskVal_idem dstTy _
                  have hCurET : effTys[effVals.length]? = some (some dstTy) := by
                    simpa [symEffectResultTy] using hET 0 (.load width signed dstTy asid) rfl
                  have hEM1 : ∀ (eidx : Nat) (ty : IntTy) (v : UInt64),
                      effTys[eidx]? = some (some ty) → (effVals ++ [loaded])[eidx]? = some v → maskVal ty v = v := by
                    intro eidx ty v het hv
                    by_cases hlt : eidx < effVals.length
                    · rw [List.getElem?_append_left hlt] at hv; exact hEM eidx ty v het hv
                    · have heq : eidx = effVals.length := by
                        have hlen := lt_of_getElem?_some hv; simp at hlen; omega
                      subst heq; simp at hv; subst hv; rw [hCurET] at het; cases het; exact hLM
                  exact ih fuel mem (effVals ++ [loaded]) hEM1
                    (fun k e hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hET (k + 1) e hk) hIH
      | store width asid vsid =>
          simp only [runSymBlockVisits]
          cases evalSym nodes3 params effVals asid with
          | none => rfl
          | some av =>
              cases evalSym nodes3 params effVals vsid with
              | none => rfl
              | some vv =>
                  dsimp only
                  cases memStoreLE mem av.toUInt32 width vv with
                  | error _ => rfl
                  | ok mem' =>
                      dsimp only
                      have hCurET : effTys[effVals.length]? = some none := by
                        simpa [symEffectResultTy] using hET 0 (.store width asid vsid) rfl
                      have hEM1 : ∀ (eidx : Nat) (ty : IntTy) (v : UInt64),
                          effTys[eidx]? = some (some ty) → (effVals ++ [0])[eidx]? = some v → maskVal ty v = v := by
                        intro eidx ty v het hv
                        by_cases hlt : eidx < effVals.length
                        · rw [List.getElem?_append_left hlt] at hv; exact hEM eidx ty v het hv
                        · have heq : eidx = effVals.length := by
                            have hlen := lt_of_getElem?_some hv; simp at hlen; omega
                          subst heq; rw [hCurET] at het; cases het
                      exact ih fuel mem' (effVals ++ [0]) hEM1
                        (fun k e hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hET (k + 1) e hk) hIH
      | call callee sargs =>
          simp only [runSymBlockVisits]
          cases evalSymList nodes3 params effVals sargs with
          | none => rfl
          | some callArgs =>
              dsimp only
              cases fuel with
              | zero => rfl
              | succ fuel' =>
                  dsimp only
                  cases hocf : orig.functions[callee]? with
                  | none => rfl
                  | some origCF =>
                      dsimp only
                      cases hob0 : origCF.blocks[0]? with
                      | none => rfl
                      | some cb0 =>
                          dsimp only
                          cases hbp : bindParams origCF.valueTypes.length origCF.valueTypes cb0.params callArgs with
                          | error _ => rfl
                          | ok cenvO =>
                              dsimp only
                              have hcLt : callee < orig.functions.length := lt_of_getElem?_some hocf
                              have hcLt2 : callee < opt.functions.length := by have := hRel.funcsLen; omega
                              have hcLt3 : callee < cert.funcs.length := by have := hRel.certLen; omega
                              have hopcf : opt.functions[callee]? = some opt.functions[callee] := List.getElem?_eq_getElem hcLt2
                              have hccf : cert.funcs[callee]? = some cert.funcs[callee] := List.getElem?_eq_getElem hcLt3
                              rcases hRel.funcRel callee origCF opt.functions[callee] cert.funcs[callee] hocf hopcf hccf with
                                ⟨_, _, _, _, _, ⟨ch1, ch2, hCEntry⟩, _⟩
                              have hCallFalse : evalV2CoreVisits orig tFi tBi fuel' mem (.block callee 0 cenvO) = false :=
                                hIH fuel' (Nat.lt_succ_self _) callee 0 0 origCF cert.funcs[callee] cb0 callArgs mem cenvO
                                  ch1 ch2 hocf hccf hCEntry hob0 hbp
                              rw [hCallFalse, Bool.false_or]
                              cases hcal : evalV2Core orig fuel' mem (.block callee 0 cenvO) with
                              | error _ => rfl
                              | ok cres =>
                                  rcases cres with ⟨retValC, mem2, remFuel⟩
                                  have hRetM : maskVal origCF.retTy retValC = retValC :=
                                    evalV2Core_result_masked orig fuel' mem (.block callee 0 cenvO) retValC mem2 remFuel origCF hcal hocf
                                  have hCurET : effTys[effVals.length]? = some (some origCF.retTy) := by
                                    simpa [symEffectResultTy, hocf] using hET 0 (.call callee sargs) rfl
                                  have hEM1 : ∀ (eidx : Nat) (ty : IntTy) (v : UInt64),
                                      effTys[eidx]? = some (some ty) → (effVals ++ [retValC])[eidx]? = some v → maskVal ty v = v := by
                                    intro eidx ty v het hv
                                    by_cases hlt : eidx < effVals.length
                                    · rw [List.getElem?_append_left hlt] at hv; exact hEM eidx ty v het hv
                                    · have heq : eidx = effVals.length := by
                                        have hlen := lt_of_getElem?_some hv; simp at hlen; omega
                                      subst heq; simp at hv; subst hv; rw [hCurET] at het; cases het; exact hRetM
                                  exact ih (min remFuel fuel') mem2 (effVals ++ [retValC]) hEM1
                                    (fun k e hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hET (k + 1) e hk)
                                    (fun f' hlt => hIH f' (by omega))

private theorem evalBlock_visits_dead_false {orig opt : ModuleV2} {cert : OptCert}
    (hRel : ValidOptRel orig opt cert)
    {tFi tBi : Nat} {tCert : OptFuncCert}
    (htc : cert.funcs[tFi]? = some tCert)
    (htDead : tCert.blocks[tBi]? = some .dead) :
    ∀ (fuel fi biO biP : Nat) (origF : FunctionV2) (fcert : OptFuncCert)
      (origB : BlockV2) (vals : List UInt64) (mem : List UInt8) (envO : List UInt64) (h1 h2 : List Nat),
      orig.functions[fi]? = some origF →
      cert.funcs[fi]? = some fcert →
      fcert.blocks[biO]? = some (.live biP h1 h2) →
      origF.blocks[biO]? = some origB →
      bindParams origF.valueTypes.length origF.valueTypes origB.params vals = .ok envO →
      evalV2CoreVisits orig tFi tBi fuel mem (.block fi biO envO) = false := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      intro fi biO biP origF fcert origB vals mem envO h1 h2 hof hcf hLive hob hBO
      have hfiLt : fi < orig.functions.length := lt_of_getElem?_some hof
      have hfiLt2 : fi < opt.functions.length := by have := hRel.funcsLen; omega
      have hopf : opt.functions[fi]? = some opt.functions[fi] := List.getElem?_eq_getElem hfiLt2
      have hNotHere : (fi == tFi && biO == tBi) = false := by
        by_cases hfeq : fi = tFi
        · by_cases hbeq : biO = tBi
          · subst hfeq hbeq
            rw [htc] at hcf; cases hcf
            rw [htDead] at hLive; cases hLive
          · simp [hbeq]
        · simp [hfeq]
      rcases hRel.funcRel fi origF opt.functions[fi] fcert hof hopf hcf with ⟨_, _, _, _, _, _, hRuleAll⟩
      have hRule := hRuleAll biO (.live biP h1 h2) hLive
      simp only [validateOptBlockRule, hob] at hRule
      unfold validateOptLiveBlock at hRule
      cases hopb : opt.functions[fi].blocks[biP]? with
      | none => simp only [hopb] at hRule; cases hRule
      | some optB =>
          simp only [hopb] at hRule
          split at hRule
          · cases hRule
          · rename_i hPTNotF
            have hPT : paramTypesMatch origF origB.params opt.functions[fi] optB.params = true := by
              cases hm : paramTypesMatch origF origB.params opt.functions[fi] optB.params <;> simp [hm] at hPTNotF ⊢
            cases hs1 : symExecBlock orig origF origB [] with
            | none => simp only [hs1] at hRule; cases hRule
            | some r1 =>
                rcases r1 with ⟨nodes1, origEff, origTerm⟩
                simp only [hs1] at hRule
                cases hrm : remapOrigTerm orig origF fcert nodes1 origTerm h1 h2 with
                | none => simp only [hrm] at hRule; cases hRule
                | some r2 =>
                    rcases r2 with ⟨nodes2, mappedOrigTerm⟩
                    simp only [hrm] at hRule
                    cases hs2 : symExecBlock opt opt.functions[fi] optB nodes2 with
                    | none => simp only [hs2] at hRule; cases hRule
                    | some r3 =>
                        rcases r3 with ⟨nodes3, optEff, optTerm⟩
                        simp only [hs2] at hRule
                        simp only [Bool.and_eq_true, beq_iff_eq] at hRule
                        rcases hRule with ⟨hEffEq, hTermEq⟩
                        subst hEffEq hTermEq
                        have hFuncOrig : validateFunctionV2 orig origF = true := by
                          have hvo := hRel.valOrig; unfold validateModuleV2 at hvo
                          simp only [Bool.and_eq_true, List.all_eq_true] at hvo
                          exact hvo.2 origF (List.mem_of_getElem? hof)
                        have hFuncOpt : validateFunctionV2 opt opt.functions[fi] = true := by
                          have hvopt := hRel.valOpt; unfold validateModuleV2 at hvopt
                          simp only [Bool.and_eq_true, List.all_eq_true] at hvopt
                          exact hvopt.2 _ (List.mem_of_getElem? hopf)
                        rcases validateFunctionV2_blocks hFuncOrig biO origB hob with ⟨dgO, _, hDgOLen, hValBO⟩
                        rcases validateFunctionV2_blocks hFuncOpt biP optB hopb with ⟨dgP, _, hDgPLen, hValBP⟩
                        let effTys := origEff.map (symEffectResultTy orig)
                        have hEffTysOrig : ∀ (k : Nat) (e : SymEffect), origEff[k]? = some e → effTys[k]? = some (symEffectResultTy orig e) := by
                          intro k e hk; simp [effTys, hk]
                        have hEffTysOpt : ∀ (k : Nat) (e : SymEffect), origEff[k]? = some e → effTys[k]? = some (symEffectResultTy opt e) := by
                          intro k e hk
                          have h1' := hEffTysOrig k e hk
                          suffices symEffectResultTy orig e = symEffectResultTy opt e by rw [← this]; exact h1'
                          cases e with
                          | load _ _ _ _ | store _ _ _ => rfl
                          | call callee _ =>
                              simp only [symEffectResultTy]
                              by_cases hc : callee < orig.functions.length
                              · have hc2 : callee < opt.functions.length := by have := hRel.funcsLen; omega
                                have hc3 : callee < cert.funcs.length := by have := hRel.certLen; omega
                                have hcf1 : orig.functions[callee]? = some orig.functions[callee] := List.getElem?_eq_getElem hc
                                have hcf2 : opt.functions[callee]? = some opt.functions[callee] := List.getElem?_eq_getElem hc2
                                have hcf3 : cert.funcs[callee]? = some cert.funcs[callee] := List.getElem?_eq_getElem hc3
                                rw [hcf1, hcf2]
                                rcases hRel.funcRel callee _ _ _ hcf1 hcf2 hcf3 with ⟨_, hrt, _, _, _, _, _⟩
                                simp [hrt]
                              · have hc2 : ¬ callee < opt.functions.length := by have := hRel.funcsLen; omega
                                rw [List.getElem?_eq_none (Nat.le_of_not_lt hc), List.getElem?_eq_none (Nat.le_of_not_lt hc2)]
                        have hWF0 : ArenaWF [] := fun _ _ h => by cases h
                        have hTyped0 : ArenaTyped (blockParamTys origF origB.params) effTys [] :=
                          ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
                        rcases symExecBlock_wf_ext hWF0 hTyped0 hEffTysOrig hDgOLen hValBO hs1 with
                          ⟨_, hWF1, hTyped1, hCTWF1⟩
                        rcases remapOrigTerm_wf_ext hRel.valOrig hof hWF1 hTyped1 hCTWF1 hrm with
                          ⟨hExt12, hWF2, hTyped2⟩
                        have hPTysEq := blockParamTys_eq_of_paramTypesMatch origF opt.functions[fi] origB.params optB.params hPT
                        have hTyped2Opt : ArenaTyped (blockParamTys opt.functions[fi] optB.params) effTys nodes2 := by
                          rw [← hPTysEq]; exact hTyped2
                        rcases symExecBlock_wf_ext hWF2 hTyped2Opt hEffTysOpt hDgPLen hValBP hs2 with
                          ⟨hExt23, hWF3, _, _⟩
                        have hOrigEv := evalBlock_eq_runSymBlock (fun _ => 1) tFi tBi hRel.valOrig hof hob hWF0 hTyped0 hEffTysOrig
                          hs1 (ArenaExt.trans hExt12 hExt23) hWF3 hBO (fuel := fuel) (mem := mem)
                        have hPTys0 : ∀ (k p : Nat), origB.params[k]? = some p → ∃ ty, origF.valueTypes[p]? = some ty := by
                          unfold validateSingleBlockV2 at hValBO; dsimp only at hValBO
                          cases hvp : validateBlockParams origF.valueTypes.length origB.params dgO (List.replicate origF.valueTypes.length false) with
                          | none => simp only [hvp] at hValBO; cases hValBO
                          | some p1 =>
                              rcases p1 with ⟨dg1, db1⟩
                              have hGo : ∀ ps dg db dg' db', dg.length = origF.valueTypes.length →
                                  validateBlockParams origF.valueTypes.length ps dg db = some (dg', db') →
                                  ∀ (k p : Nat), ps[k]? = some p → ∃ ty, origF.valueTypes[p]? = some ty := by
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
                                                  have hqLt : q < origF.valueTypes.length := by rw [← hdl]; exact lt_of_getElem?_some hgq
                                                  exact ⟨origF.valueTypes[q], by simp [hqLt]⟩
                                              | succ k' => exact ihq _ _ _ _ (by simp [hdl]) hv k' p hk
                              exact hGo origB.params dgO _ dg1 db1 hDgOLen hvp
                        have hPM : ∀ (i : Nat) (ty : IntTy) (v : UInt64),
                            (blockParamTys origF origB.params)[i]? = some ty →
                            (maskParamList origF origB.params vals)[i]? = some v → maskVal ty v = v :=
                          fun i ty v hpt hv => maskParamList_masked origF origB.params vals i ty v hPTys0 hpt hv
                        rw [hOrigEv.2.2, hNotHere, Bool.false_or]
                        exact runSymBlockVisits_dead_false hRel htc htDead hof hopf hcf
                          hWF1 hTyped1 hCTWF1 hrm hExt12 hExt23 hWF3 hPM origEff fuel mem []
                          (fun _ _ _ _ h => by cases h) (by simpa using hEffTysOrig) (fun f' hlt => ih f' hlt)

/-- **Gate 1 Dead-Block Unreachability Theorem (`validateIrOpt_dead_unreachable`)**:
    Any block marked `.dead` in a validated `OptCert` is provably unreachable on every
    execution starting from any function entry of `orig`, for all arguments, memories, and fuels. -/
theorem validateIrOpt_dead_unreachable (orig opt : ModuleV2) (cert : OptCert)
    (hVal : validateIrOpt orig opt cert = true)
    {targetFi targetBi : Nat} {tCert : OptFuncCert}
    (htc : cert.funcs[targetFi]? = some tCert)
    (htDead : tCert.blocks[targetBi]? = some .dead)
    (entryFi : Nat) (args : List UInt64) (initMem : List UInt8) (fuel : Nat) :
    evalFuncV2Visits orig entryFi args initMem fuel targetFi targetBi = false := by
  have hRel := validOptRel_of_validateIrOpt hVal
  unfold evalFuncV2Visits
  cases fuel with
  | zero => rfl
  | succ fuel' =>
      dsimp only
      cases hof : orig.functions[entryFi]? with
      | none => rfl
      | some origF =>
          dsimp only
          cases hob0 : origF.blocks[0]? with
          | none => rfl
          | some origB0 =>
              dsimp only
              cases hbo : bindParams origF.valueTypes.length origF.valueTypes origB0.params args with
              | error _ => rfl
              | ok envO =>
                  dsimp only
                  have hfiLt : entryFi < orig.functions.length := lt_of_getElem?_some hof
                  have hfiLt2 : entryFi < opt.functions.length := by have := hRel.funcsLen; omega
                  have hfiLt3 : entryFi < cert.funcs.length := by have := hRel.certLen; omega
                  have hopf : opt.functions[entryFi]? = some opt.functions[entryFi] := List.getElem?_eq_getElem hfiLt2
                  have hcf : cert.funcs[entryFi]? = some cert.funcs[entryFi] := List.getElem?_eq_getElem hfiLt3
                  rcases hRel.funcRel entryFi origF opt.functions[entryFi] cert.funcs[entryFi] hof hopf hcf with
                    ⟨_, _, _, _, _, ⟨eh1, eh2, hEntry⟩, _⟩
                  exact evalBlock_visits_dead_false hRel htc htDead fuel' entryFi 0 0 origF cert.funcs[entryFi]
                    origB0 args initMem envO eh1 eh2 hof hcf hEntry hob0 hbo

/-- Replace block `(fi, bi)`'s terminator with `newTerm` (used to state exact semantic equivalence
    for constant-folded and same-target-folded branches). -/
def replaceBlockTerm (m : ModuleV2) (fi bi : Nat) (newTerm : TermV2) : ModuleV2 :=
  match m.functions[fi]? with
  | none => m
  | some f =>
      match f.blocks[bi]? with
      | none => m
      | some b =>
          let b' : BlockV2 := { b with term := newTerm }
          let f' : FunctionV2 := { f with blocks := f.blocks.set bi b' }
          { m with functions := m.functions.set fi f' }

private theorem replaceBlockTerm_validateModuleV2 {m : ModuleV2} {fi bi : Nat}
    {f : FunctionV2} {b : BlockV2} {cond tt et : Nat} {ta ea : List Nat} {newTerm : TermV2}
    (hVal : validateModuleV2 m = true)
    (hf : m.functions[fi]? = some f)
    (hb : f.blocks[bi]? = some b)
    (hTerm : b.term = .brIf cond tt ta et ea)
    (hNew : newTerm = .jump tt ta ∨ newTerm = .jump et ea) :
    validateModuleV2 (replaceBlockTerm m fi bi newTerm) = true := by
  have hfiLt : fi < m.functions.length := lt_of_getElem?_some hf
  have hbiLt : bi < f.blocks.length := lt_of_getElem?_some hb
  have hDef : replaceBlockTerm m fi bi newTerm =
      { m with functions := m.functions.set fi { f with blocks := f.blocks.set bi { b with term := newTerm } } } := by
    simp [replaceBlockTerm, hf, hb]
  let m' := replaceBlockTerm m fi bi newTerm
  let f' : FunctionV2 := { f with blocks := f.blocks.set bi { b with term := newTerm } }
  have hFGet : ∀ k, m'.functions[k]? = if k = fi then some f' else m.functions[k]? := by
    intro k; simp only [m', hDef]
    by_cases hkeq : k = fi
    · subst hkeq; simp [List.getElem?_set_self hfiLt, f']
    · simp [List.getElem?_set_ne (Ne.symm hkeq), hkeq]
  have hBGet : ∀ k, f'.blocks[k]? = if k = bi then some { b with term := newTerm } else f.blocks[k]? := by
    intro k; simp only [f']
    by_cases hkeq : k = bi
    · subst hkeq; simp [List.getElem?_set_self hbiLt]
    · simp [List.getElem?_set_ne (Ne.symm hkeq), hkeq]
  have hMS : m'.memSize = m.memSize := by simp [m', hDef]
  have hCheckEdgeF' : ∀ db tgt args, checkEdgeArgs f' db tgt args = checkEdgeArgs f db tgt args := by
    intro db tgt args; unfold checkEdgeArgs
    rw [hBGet tgt]
    by_cases hteq : tgt = bi
    · subst hteq; simp [hb, f']
    · simp [hteq, f']
  have hCheckCall : ∀ fn db callee args dst, checkCallArgs m' fn db callee args dst = checkCallArgs m fn db callee args dst := by
    intro fn db callee args dst; unfold checkCallArgs
    rw [hFGet callee]
    by_cases hceq : callee = fi
    · subst hceq; simp only [↓reduceIte, hf]
      cases hdt : fn.valueTypes[dst]? with
      | none => rfl
      | some dt =>
          simp only [hBGet 0]
          by_cases h0 : 0 = bi
          · subst h0; simp [hb, f']
          · simp [h0, f']
    · simp [hceq]
  have hValInstrs : ∀ fn ins dg db, validateBlockInstrs m' fn ins dg db = validateBlockInstrs m fn ins dg db := by
    intro fn ins
    induction ins with
    | nil => intros; rfl
    | cons i rest ih =>
        intro dg db
        simp only [validateBlockInstrs, hMS]
        split
        · rfl
        · cases i with
          | const _ _ _ | copy _ _ | binary _ _ _ _ _ | cast _ _ _ _ _ | load _ _ _ _ _ | store _ _ _ =>
              simp only [ih]
          | call dst callee args =>
              simp only [hCheckCall, ih]
  have hValSingleOther : ∀ fn blk dg,
      validateSingleBlockV2 m' fn blk dg = validateSingleBlockV2 m fn blk dg := by
    intro fn blk dg
    unfold validateSingleBlockV2
    have hFlagsEq : m'.featureFlags = m.featureFlags := by
      have hval : m' = replaceBlockTerm m fi bi newTerm := rfl
      rw [hval, hDef]
    simp only [hValInstrs, hFlagsEq]
  have hValSingleF' : ∀ blk dg,
      validateSingleBlockV2 m' f' blk dg = validateSingleBlockV2 m f blk dg := by
    intro blk dg
    unfold validateSingleBlockV2
    have hVTeq : f'.valueTypes = f.valueTypes := rfl
    have hRTeq : f'.retTy = f.retTy := rfl
    have hInstrsF' : ∀ ins dg0 db0, validateBlockInstrs m' f' ins dg0 db0 = validateBlockInstrs m f ins dg0 db0 := by
      intro ins; induction ins with
      | nil => intros; rfl
      | cons i rest ih =>
          intro dg0 db0
          simp only [validateBlockInstrs, hVTeq, hMS]
          split
          · rfl
          · cases i with
            | const _ _ _ | copy _ _ | binary _ _ _ _ _ | cast _ _ _ _ _ | load _ _ _ _ _ | store _ _ _ =>
                simp only [ih]
            | call dst callee args =>
                have hc' : checkCallArgs m' f' db0 callee args dst = checkCallArgs m f db0 callee args dst := by
                  rw [hCheckCall]; rfl
                simp only [ih]; rw [hc']
    dsimp only
    simp only [hVTeq, hInstrsF']
    cases validateBlockParams f.valueTypes.length blk.params dg (List.replicate f.valueTypes.length false) with
    | none => rfl
    | some p1 =>
        dsimp only
        cases validateBlockInstrs m f blk.instrs p1.1 p1.2 with
        | none => rfl
        | some p2 =>
            dsimp only
            cases blk.term with
            | jump t a => simp [hCheckEdgeF']
            | brIf c t ta' e ea' => simp [hCheckEdgeF']
            | ret v => simp [hRTeq]
            | trap =>
                have hFlagsEq : m'.featureFlags = m.featureFlags := by
                  have hval : m' = replaceBlockTerm m fi bi newTerm := rfl
                  rw [hval, hDef]
                simp [hFlagsEq]
  have hValSingleBi : ∀ dg dg',
      validateSingleBlockV2 m f b dg = some dg' →
      validateSingleBlockV2 m' f' { b with term := newTerm } dg = some dg' := by
    intro dg dg' hsb
    rw [hValSingleF']
    unfold validateSingleBlockV2 at hsb ⊢
    dsimp only at hsb ⊢
    cases hvp : validateBlockParams f.valueTypes.length b.params dg (List.replicate f.valueTypes.length false) with
    | none => rw [hvp] at hsb; cases hsb
    | some p1 =>
        rw [hvp] at hsb; dsimp only at hsb ⊢
        cases hvi : validateBlockInstrs m f b.instrs p1.1 p1.2 with
        | none => rw [hvi] at hsb; cases hsb
        | some p2 =>
            rw [hvi] at hsb; dsimp only at hsb ⊢
            rw [hTerm] at hsb; dsimp only at hsb
            split at hsb
            · rename_i hct
              simp only [Bool.and_eq_true] at hct
              rcases hct with ⟨⟨_, hT⟩, hE⟩
              rcases hNew with rfl | rfl
              · simp [hT, hsb]
              · simp [hE, hsb]
            · cases hsb
  have hValFuncGo : ∀ (k : Nat) (bs1 bs2 : List BlockV2) (dg : List Bool),
      bs1.length = bs2.length →
      (∀ i b1 b2, bs1[i]? = some b1 → bs2[i]? = some b2 →
        (b2 = b1 ∨ (i + k = bi ∧ b1 = b ∧ b2 = { b with term := newTerm }))) →
      validateFunctionV2.go m f bs1 dg = true →
      validateFunctionV2.go m' f' bs2 dg = true := by
    intro k bs1
    induction bs1 generalizing k with
    | nil =>
        intro bs2 dg hlen _ _
        cases bs2 with
        | nil => rfl
        | cons _ _ => simp at hlen
    | cons x1 xs1 ih =>
        intro bs2 dg hlen hall hgo
        cases bs2 with
        | nil => simp at hlen
        | cons x2 xs2 =>
            simp only [validateFunctionV2.go] at hgo ⊢
            cases hs1 : validateSingleBlockV2 m f x1 dg with
            | none => rw [hs1] at hgo; cases hgo
            | some dg1 =>
                rw [hs1] at hgo
                have hs2 : validateSingleBlockV2 m' f' x2 dg = some dg1 := by
                  rcases hall 0 x1 x2 rfl rfl with rfl | ⟨_, rfl, rfl⟩
                  · rw [hValSingleF']; exact hs1
                  · exact hValSingleBi dg dg1 hs1
                rw [hs2]
                exact ih (k + 1) xs2 dg1 (by simp at hlen; exact hlen)
                  (fun i b1 b2 h1 h2 => by
                    rcases hall (i + 1) b1 b2 h1 h2 with hEq | ⟨hIdx, hB1, hB2⟩
                    · exact Or.inl hEq
                    · exact Or.inr ⟨by omega, hB1, hB2⟩)
                  hgo
  have hValFuncOther : ∀ fn, validateFunctionV2 m fn = true → validateFunctionV2 m' fn = true := by
    intro fn hfn
    unfold validateFunctionV2 at hfn ⊢
    split at hfn
    · cases hfn
    · rename_i hne
      simp only [hne]
      cases hb0 : fn.blocks[0]? with
      | none => rw [hb0] at hfn; cases hfn
      | some b0 =>
          rw [hb0] at hfn; dsimp only at hfn ⊢
          split at hfn
          · cases hfn
          · rename_i hpc
            simp only [hpc]
            have hGo : ∀ bs dg, validateFunctionV2.go m fn bs dg = true → validateFunctionV2.go m' fn bs dg = true := by
              intro bs; induction bs with
              | nil => intros; rfl
              | cons x xs ih =>
                  intro dg hg
                  simp only [validateFunctionV2.go, hValSingleOther] at hg ⊢
                  cases hs : validateSingleBlockV2 m fn x dg with
                  | none => rw [hs] at hg; cases hg
                  | some dg1 => rw [hs] at hg; exact ih dg1 hg
            exact hGo fn.blocks _ hfn
  have hValFuncF' : validateFunctionV2 m f = true → validateFunctionV2 m' f' = true := by
    intro hfn
    unfold validateFunctionV2 at hfn ⊢
    have hEmp : f'.blocks.isEmpty = f.blocks.isEmpty := by
      simp only [f']
      cases hbl : f.blocks with
      | nil => simp
      | cons _ _ => simp
    rw [hEmp]
    split at hfn
    · cases hfn
    · rename_i hne
      split
      · rename_i hpos; exact absurd hpos hne
      · cases hb0 : f.blocks[0]? with
        | none => rw [hb0] at hfn; cases hfn
        | some b0 =>
            rw [hb0] at hfn
            have hB0P : ∃ b0', f'.blocks[0]? = some b0' ∧ b0'.params = b0.params := by
              rw [hBGet 0]
              by_cases h0 : 0 = bi
              · subst h0; rw [hb] at hb0; cases hb0; exact ⟨{ b with term := newTerm }, rfl, rfl⟩
              · simp [h0, hb0]
            rcases hB0P with ⟨b0', hb0', hP0Eq⟩
            rw [hb0']; dsimp only at hfn ⊢
            have hPCEq : f'.paramCount = f.paramCount := rfl
            have hVTEq : f'.valueTypes = f.valueTypes := rfl
            rw [hP0Eq, hPCEq]
            split at hfn
            · cases hfn
            · rename_i hpc
              simp only [hpc]
              refine hValFuncGo 0 f.blocks f'.blocks _ (by simp [f']) ?_ hfn
              intro i b1 b2 h1 h2
              rw [hBGet i] at h2
              by_cases hieq : i = bi
              · subst hieq; simp only [↓reduceIte, Option.some.injEq] at h2
                rw [hb] at h1; cases h1
                exact Or.inr ⟨by omega, rfl, h2.symm⟩
              · simp only [hieq, ↓reduceIte] at h2
                rw [h1] at h2; cases h2; exact Or.inl rfl
  unfold validateModuleV2 at hVal ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hVal ⊢
  rcases hVal with ⟨⟨⟨hVer, hFlags⟩, hEnt⟩, hAllF⟩
  have hMEnt : decide (m'.entryFunc < m'.functions.length) = true := by simp [m', hDef]; exact decide_eq_true_eq.mp hEnt
  refine ⟨⟨⟨by simpa [m', hDef] using hVer, by simpa [m', hDef] using hFlags⟩, hMEnt⟩, ?_⟩
  intro fn hmem
  rcases List.getElem_of_mem hmem with ⟨k, hk, rfl⟩
  have hgk : m'.functions[k]? = some m'.functions[k] := List.getElem?_eq_getElem hk
  rw [hFGet k] at hgk
  by_cases hkeq : k = fi
  · subst hkeq; simp only [↓reduceIte, Option.some.injEq] at hgk; rw [← hgk]
    exact hValFuncF' (hAllF f (List.mem_of_getElem? hf))
  · simp only [hkeq, ↓reduceIte] at hgk
    exact hValFuncOther _ (hAllF _ (List.mem_of_getElem? hgk))

private theorem replaceBlockTerm_equiv_of_symExec {orig : ModuleV2} {fi bi : Nat}
    {f : FunctionV2} {b : BlockV2} {cond tt et : Nat} {ta ea : List Nat}
    {newTerm : TermV2} {nodes1 : List SymNode} {effs : List SymEffect} {canonTerm : CanonTerm}
    (hVal : validateModuleV2 orig = true)
    (hf : orig.functions[fi]? = some f)
    (hb : f.blocks[bi]? = some b)
    (hTerm : b.term = .brIf cond tt ta et ea)
    (hNew : newTerm = .jump tt ta ∨ newTerm = .jump et ea)
    (hSym1 : symExecBlock orig f b [] = some (nodes1, effs, canonTerm))
    (hSym2 : symExecBlock orig f { b with term := newTerm } [] = some (nodes1, effs, canonTerm)) :
    ∀ fIdx args initMem fuel,
      evalModuleV2 (replaceBlockTerm orig fi bi newTerm) fIdx args initMem fuel =
      evalModuleV2 orig fIdx args initMem fuel := by
  let m' := replaceBlockTerm orig fi bi newTerm
  have hVal' : validateModuleV2 m' = true :=
    replaceBlockTerm_validateModuleV2 hVal hf hb hTerm hNew
  have hfiLt : fi < orig.functions.length := lt_of_getElem?_some hf
  have hbiLt : bi < f.blocks.length := lt_of_getElem?_some hb
  have hDef : m' = { orig with functions := orig.functions.set fi { f with blocks := f.blocks.set bi { b with term := newTerm } } } := by
    simp [m', replaceBlockTerm, hf, hb]
  let f' : FunctionV2 := { f with blocks := f.blocks.set bi { b with term := newTerm } }
  have hFGet : ∀ k, m'.functions[k]? = if k = fi then some f' else orig.functions[k]? := by
    intro k; simp only [hDef]
    by_cases hkeq : k = fi
    · subst hkeq; simp [List.getElem?_set_self hfiLt, f']
    · simp [List.getElem?_set_ne (Ne.symm hkeq), hkeq]
  have hBGet : ∀ k, f'.blocks[k]? = if k = bi then some { b with term := newTerm } else f.blocks[k]? := by
    intro k; simp only [f']
    by_cases hkeq : k = bi
    · subst hkeq; simp [List.getElem?_set_self hbiLt]
    · simp [List.getElem?_set_ne (Ne.symm hkeq), hkeq]
  have hSymInstrsEq : ∀ ins nds vm vd ef, symExecInstrs m' nds ins vm vd ef = symExecInstrs orig nds ins vm vd ef := by
    intro ins; induction ins with
    | nil => intros; rfl
    | cons i rest ih =>
        intro nds vm vd ef
        have hOne : symExecOneInstr m' nds i vm vd ef = symExecOneInstr orig nds i vm vd ef := by
          cases i with
          | const _ _ _ | copy _ _ | binary _ _ _ _ _ | cast _ _ _ _ _ | load _ _ _ _ _ | store _ _ _ => rfl
          | call dst callee args =>
              simp only [symExecOneInstr, hFGet callee]
              by_cases hceq : callee = fi
              · subst hceq; simp only [↓reduceIte, hf, f']
                cases mapSymIds vm vd args <;> simp
              · simp [hceq]
        simp only [symExecInstrs, hOne]
        cases symExecOneInstr orig nds i vm vd ef with
        | none => rfl
        | some st => exact ih st.1 st.2.1 st.2.2.1 st.2.2.2
  have hSym2' : symExecBlock m' f' { b with term := newTerm } [] = some (nodes1, effs, canonTerm) := by
    have hVTeq : f'.valueTypes = f.valueTypes := rfl
    unfold symExecBlock symExecBlockBody at hSym2 ⊢
    have hBindEq : bindBlockSymParams f' [] b.params 0 (List.replicate f'.valueTypes.length 0) (List.replicate f'.valueTypes.length false) =
        bindBlockSymParams f [] b.params 0 (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length false) := by
      have hGo : ∀ ps nds idx vm vd, bindBlockSymParams f' nds ps idx vm vd = bindBlockSymParams f nds ps idx vm vd := by
        intro ps; induction ps with
        | nil => intros; rfl
        | cons p ps' ih =>
            intro nds idx vm vd
            simp only [bindBlockSymParams, hVTeq]
            split
            · cases f.valueTypes[p]? with
              | none => rfl
              | some ty => exact ih _ _ _ _
            · rfl
      rw [hVTeq]; exact hGo _ _ _ _ _
    dsimp only at hSym2 ⊢
    rw [hBindEq]
    cases hbp : bindBlockSymParams f [] b.params 0 (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length false) with
    | none => rw [hbp] at hSym2; cases hSym2
    | some s1 =>
        rw [hbp] at hSym2; dsimp only at hSym2 ⊢
        rw [hSymInstrsEq]; exact hSym2
  have hCore : ∀ (fuel : Nat) (k bk : Nat) (fn fn' : FunctionV2) (blk blk' : BlockV2)
      (vals : List UInt64) (mem : List UInt8),
      orig.functions[k]? = some fn →
      m'.functions[k]? = some fn' →
      fn.blocks[bk]? = some blk →
      fn'.blocks[bk]? = some blk' →
      (match bindParams fn'.valueTypes.length fn'.valueTypes blk'.params vals with
       | .error e => Except.error e
       | .ok env => evalV2Core m' fuel mem (.block k bk env)) =
      (match bindParams fn.valueTypes.length fn.valueTypes blk.params vals with
       | .error e => Except.error e
       | .ok env => evalV2Core orig fuel mem (.block k bk env)) := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
        intro k bk fn fn' blk blk' vals mem hfk hfk' hbk hbk'
        have hSameSig : fn'.valueTypes = fn.valueTypes ∧ fn'.retTy = fn.retTy ∧ blk'.params = blk.params ∧
            blk'.instrs = blk.instrs ∧ fn'.blocks.length = fn.blocks.length := by
          rw [hFGet k] at hfk'
          by_cases hkeq : k = fi
          · subst hkeq; simp only [↓reduceIte, Option.some.injEq] at hfk'; subst hfk'
            rw [hf] at hfk; cases hfk
            rw [hBGet bk] at hbk'
            by_cases hbeq : bk = bi
            · subst hbeq; simp only [↓reduceIte, Option.some.injEq] at hbk'; subst hbk'
              rw [hb] at hbk; cases hbk; exact ⟨rfl, rfl, rfl, rfl, by simp [f']⟩
            · simp only [hbeq, ↓reduceIte] at hbk'; rw [hbk] at hbk'; cases hbk'
              exact ⟨rfl, rfl, rfl, rfl, by simp [f']⟩
          · simp only [hkeq, ↓reduceIte] at hfk'; rw [hfk] at hfk'; cases hfk'
            rw [hbk] at hbk'; cases hbk'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        rcases hSameSig with ⟨hVT, hRT, hBP, hBI, hBLen⟩
        rw [hVT, hBP]
        cases hbind : bindParams fn.valueTypes.length fn.valueTypes blk.params vals with
        | error _ => rfl
        | ok env0 =>
            by_cases hSameTarget : k = fi ∧ bk = bi
            · rcases hSameTarget with ⟨hkEq, hbkEq⟩
              subst hkEq hbkEq
              rw [hf] at hfk; cases hfk
              rw [hb] at hbk; cases hbk
              rw [hFGet k] at hfk'; simp only [↓reduceIte, Option.some.injEq] at hfk'; subst hfk'
              rw [hBGet bk] at hbk'; simp only [↓reduceIte, Option.some.injEq] at hbk'; subst hbk'
              have hFuncO : validateFunctionV2 orig f = true := by
                have hv := hVal; unfold validateModuleV2 at hv
                simp only [Bool.and_eq_true, List.all_eq_true] at hv
                exact hv.2 f (List.mem_of_getElem? hf)
              rcases validateFunctionV2_blocks hFuncO bk b hb with ⟨dgO, _, hDgOLen, hValBO⟩
              let effTys := effs.map (symEffectResultTy orig)
              have hEffTysO : ∀ (j : Nat) (e : SymEffect), effs[j]? = some e → effTys[j]? = some (symEffectResultTy orig e) := by
                intro j e hj; simp [effTys, hj]
              have hEffTysM' : ∀ (j : Nat) (e : SymEffect), effs[j]? = some e → effTys[j]? = some (symEffectResultTy m' e) := by
                intro j e hj
                have h1 := hEffTysO j e hj
                suffices symEffectResultTy orig e = symEffectResultTy m' e by rw [← this]; exact h1
                cases e with
                | load _ _ _ _ | store _ _ _ => rfl
                | call callee _ =>
                    simp only [symEffectResultTy, hFGet callee]
                    by_cases hceq : callee = k
                    · subst hceq; simp [hf, f']
                    · simp [hceq]
              have hWF0 : ArenaWF [] := fun _ _ h => by cases h
              have hTyped0 : ArenaTyped (blockParamTys f b.params) effTys [] :=
                ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
              rcases symExecBlock_wf_ext hWF0 hTyped0 hEffTysO hDgOLen hValBO hSym1 with ⟨_, hWF1, _, _⟩
              have hEvO := evalBlock_eq_runSymBlock (fun _ => 1) 0 0 hVal hf hb hWF0 hTyped0 hEffTysO hSym1
                (ArenaExt.refl nodes1) hWF1 hbind (fuel := fuel) (mem := mem)
              have hPTysF' : blockParamTys f' b.params = blockParamTys f b.params := rfl
              have hMaskF' : maskParamList f' b.params vals = maskParamList f b.params vals := by
                have hGo : ∀ ps vs, maskParamList f' ps vs = maskParamList f ps vs := by
                  intro ps; induction ps with
                  | nil => intros; rfl
                  | cons p ps' ih =>
                      intro vs; cases vs with
                      | nil => rfl
                      | cons v vs' => simp only [maskParamList, ih]; rfl
                exact hGo b.params vals
              let b' : BlockV2 := { b with term := newTerm }
              have hf' : m'.functions[k]? = some f' := by rw [hFGet k]; simp
              have hb' : f'.blocks[bk]? = some b' := by rw [hBGet bk]; simp [b']
              have hTyped0' : ArenaTyped (blockParamTys f' b'.params) effTys [] := by rw [hPTysF']; exact hTyped0
              have hEvM' := evalBlock_eq_runSymBlock (fun _ => 1) 0 0 hVal' hf' hb'
                hWF0 hTyped0' hEffTysM' hSym2' (ArenaExt.refl nodes1) hWF1 hbind (fuel := fuel) (mem := mem)
              dsimp only
              rw [hEvM'.1, hEvO.1, hMaskF']
              have hRunCongr : ∀ remEffs fl mm evs,
                  (∀ fl' < fl, ∀ k' bk' fn1 fn2 blk1 blk2 vs' mm',
                    orig.functions[k']? = some fn1 → m'.functions[k']? = some fn2 →
                    fn1.blocks[bk']? = some blk1 → fn2.blocks[bk']? = some blk2 →
                    (match bindParams fn2.valueTypes.length fn2.valueTypes blk2.params vs' with
                     | .error e => Except.error e | .ok env => evalV2Core m' fl' mm' (.block k' bk' env)) =
                    (match bindParams fn1.valueTypes.length fn1.valueTypes blk1.params vs' with
                     | .error e => Except.error e | .ok env => evalV2Core orig fl' mm' (.block k' bk' env))) →
                  runSymBlock m' f' k nodes1 (maskParamList f b.params vals) canonTerm fl mm evs remEffs =
                  runSymBlock orig f k nodes1 (maskParamList f b.params vals) canonTerm fl mm evs remEffs := by
                intro remEffs; induction remEffs with
                | nil =>
                    intro fl mm evs hih
                    cases canonTerm with
                    | ret _ | trap => rfl
                    | jump tgt sargs =>
                        simp only [runSymBlock]
                        cases fl with
                        | zero => rfl
                        | succ fl' =>
                            by_cases ht : tgt < f.blocks.length
                            · have ht' : tgt < f'.blocks.length := by simp [f']; omega
                              have hb1 : f.blocks[tgt]? = some f.blocks[tgt] := List.getElem?_eq_getElem ht
                              have hb2 : f'.blocks[tgt]? = some f'.blocks[tgt] := List.getElem?_eq_getElem ht'
                              rw [hb1, hb2]
                              cases evalSymList nodes1 (maskParamList f b.params vals) evs sargs with
                              | none => rfl
                              | some na =>
                                  exact hih fl' (Nat.lt_succ_self _) k tgt f f' _ _ na mm hf (by rw [hFGet k]; simp) hb1 hb2
                            · have ht' : ¬ tgt < f'.blocks.length := by simp [f']; omega
                              rw [List.getElem?_eq_none (Nat.le_of_not_lt ht), List.getElem?_eq_none (Nat.le_of_not_lt ht')]
                    | brIf sc tt' sta et' ea' =>
                        simp only [runSymBlock]
                        cases fl with
                        | zero => rfl
                        | succ fl' =>
                            cases evalSym nodes1 (maskParamList f b.params vals) evs sc with
                            | none => rfl
                            | some cv =>
                                by_cases hnz : (cv != 0) = true
                                · simp only [hnz, ↓reduceIte]
                                  by_cases ht : tt' < f.blocks.length
                                  · have ht' : tt' < f'.blocks.length := by simp [f']; omega
                                    have hb1 : f.blocks[tt']? = some f.blocks[tt'] := List.getElem?_eq_getElem ht
                                    have hb2 : f'.blocks[tt']? = some f'.blocks[tt'] := List.getElem?_eq_getElem ht'
                                    rw [hb1, hb2]
                                    cases evalSymList nodes1 (maskParamList f b.params vals) evs sta with
                                    | none => rfl
                                    | some na =>
                                        exact hih fl' (Nat.lt_succ_self _) k tt' f f' _ _ na mm hf (by rw [hFGet k]; simp) hb1 hb2
                                  · have ht' : ¬ tt' < f'.blocks.length := by simp [f']; omega
                                    rw [List.getElem?_eq_none (Nat.le_of_not_lt ht), List.getElem?_eq_none (Nat.le_of_not_lt ht')]
                                · have hnzF : (cv != 0) = false := Bool.eq_false_iff.mpr hnz
                                  simp only [hnzF, Bool.false_eq_true, ↓reduceIte]
                                  by_cases ht : et' < f.blocks.length
                                  · have ht' : et' < f'.blocks.length := by simp [f']; omega
                                    have hb1 : f.blocks[et']? = some f.blocks[et'] := List.getElem?_eq_getElem ht
                                    have hb2 : f'.blocks[et']? = some f'.blocks[et'] := List.getElem?_eq_getElem ht'
                                    rw [hb1, hb2]
                                    cases evalSymList nodes1 (maskParamList f b.params vals) evs ea' with
                                    | none => rfl
                                    | some na =>
                                        exact hih fl' (Nat.lt_succ_self _) k et' f f' _ _ na mm hf (by rw [hFGet k]; simp) hb1 hb2
                                  · have ht' : ¬ et' < f'.blocks.length := by simp [f']; omega
                                    rw [List.getElem?_eq_none (Nat.le_of_not_lt ht), List.getElem?_eq_none (Nat.le_of_not_lt ht')]
                | cons ef rst ihR =>
                    intro fl mm evs hih
                    cases ef with
                    | load w s dt asid =>
                        simp only [runSymBlock]
                        cases evalSym nodes1 (maskParamList f b.params vals) evs asid with
                        | none => rfl
                        | some av =>
                            dsimp only
                            cases memLoadLE mm av.toUInt32 w with
                            | error _ => rfl
                            | ok _ => exact ihR fl mm _ hih
                    | store w asid vsid =>
                        simp only [runSymBlock]
                        cases evalSym nodes1 (maskParamList f b.params vals) evs asid with
                        | none => rfl
                        | some av =>
                            cases evalSym nodes1 (maskParamList f b.params vals) evs vsid with
                            | none => rfl
                            | some vv =>
                                dsimp only
                                cases memStoreLE mm av.toUInt32 w vv with
                                | error _ => rfl
                                | ok mm' => exact ihR fl mm' _ hih
                    | call callee sargs =>
                        simp only [runSymBlock]
                        cases evalSymList nodes1 (maskParamList f b.params vals) evs sargs with
                        | none => rfl
                        | some cargs =>
                            dsimp only
                            cases fl with
                            | zero => rfl
                            | succ fl' =>
                                dsimp only
                                by_cases hc : callee < orig.functions.length
                                · have hc' : callee < m'.functions.length := by simp [hDef]; omega
                                  have hf1 : orig.functions[callee]? = some orig.functions[callee] := List.getElem?_eq_getElem hc
                                  have hf2 : m'.functions[callee]? = some m'.functions[callee] := List.getElem?_eq_getElem hc'
                                  rw [hf1, hf2]; dsimp only
                                  have hBL : m'.functions[callee].blocks.length = orig.functions[callee].blocks.length := by
                                    have hg := hFGet callee; rw [hf2] at hg
                                    by_cases hceq : callee = k
                                    · subst hceq; simp only [↓reduceIte, Option.some.injEq] at hg; rw [hf] at hf1; cases hf1
                                      rw [hg]; simp [f']
                                    · simp only [hceq, ↓reduceIte] at hg; rw [hf1] at hg
                                      have hFEq := Option.some.inj hg; rw [hFEq]
                                  by_cases hb0 : 0 < orig.functions[callee].blocks.length
                                  · have hb0' : 0 < m'.functions[callee].blocks.length := by omega
                                    have hcb1 : orig.functions[callee].blocks[0]? = some orig.functions[callee].blocks[0] := List.getElem?_eq_getElem hb0
                                    have hcb2 : m'.functions[callee].blocks[0]? = some m'.functions[callee].blocks[0] := List.getElem?_eq_getElem hb0'
                                    rw [hcb1, hcb2]; dsimp only
                                    have hCEq := hih fl' (Nat.lt_succ_self _) callee 0 _ _ _ _ cargs mm hf1 hf2 hcb1 hcb2
                                    cases hbp2 : bindParams m'.functions[callee].valueTypes.length m'.functions[callee].valueTypes m'.functions[callee].blocks[0].params cargs with
                                    | error e =>
                                        rw [hbp2] at hCEq; dsimp only at hCEq ⊢
                                        cases hbp1 : bindParams orig.functions[callee].valueTypes.length orig.functions[callee].valueTypes orig.functions[callee].blocks[0].params cargs with
                                        | error _ => rw [hbp1] at hCEq; exact hCEq
                                        | ok ce1 =>
                                            rw [hbp1] at hCEq; dsimp only at hCEq ⊢
                                            cases hcal1 : evalV2Core orig fl' mm (.block callee 0 ce1) with
                                            | error _ => rw [hcal1] at hCEq; exact hCEq
                                            | ok _ => rw [hcal1] at hCEq; cases hCEq
                                    | ok ce2 =>
                                        rw [hbp2] at hCEq; dsimp only at hCEq ⊢
                                        cases hcal2 : evalV2Core m' fl' mm (.block callee 0 ce2) with
                                        | error e =>
                                            rw [hcal2] at hCEq; dsimp only at hCEq ⊢
                                            cases hbp1 : bindParams orig.functions[callee].valueTypes.length orig.functions[callee].valueTypes orig.functions[callee].blocks[0].params cargs with
                                            | error _ => rw [hbp1] at hCEq; dsimp only at hCEq ⊢; exact hCEq
                                            | ok ce1 =>
                                                rw [hbp1] at hCEq; dsimp only at hCEq ⊢
                                                cases hcal1 : evalV2Core orig fl' mm (.block callee 0 ce1) with
                                                | error _ => rw [hcal1] at hCEq; exact hCEq
                                                | ok _ => rw [hcal1] at hCEq; cases hCEq
                                        | ok r2 =>
                                            rcases r2 with ⟨rv, mm2, rm⟩
                                            rw [hcal2] at hCEq; dsimp only at hCEq ⊢
                                            cases hbp1 : bindParams orig.functions[callee].valueTypes.length orig.functions[callee].valueTypes orig.functions[callee].blocks[0].params cargs with
                                            | error _ => rw [hbp1] at hCEq; cases hCEq
                                            | ok ce1 =>
                                                rw [hbp1] at hCEq; dsimp only at hCEq ⊢
                                                cases hcal1 : evalV2Core orig fl' mm (.block callee 0 ce1) with
                                                | error _ => rw [hcal1] at hCEq; cases hCEq
                                                | ok r1 =>
                                                    rw [hcal1] at hCEq; cases hCEq; dsimp only
                                                    exact ihR (min rm fl') mm2 (evs ++ [rv]) (fun fl'' hlt => hih fl'' (by omega))
                                  · have hb0' : ¬ 0 < m'.functions[callee].blocks.length := by omega
                                    rw [List.getElem?_eq_none (Nat.le_of_not_lt hb0), List.getElem?_eq_none (Nat.le_of_not_lt hb0')]
                                · have hc' : ¬ callee < m'.functions.length := by simp [hDef]; omega
                                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hc), List.getElem?_eq_none (Nat.le_of_not_lt hc')]
              exact hRunCongr effs fuel mem [] (fun fl' hlt => ih fl' hlt)
            · have hBlkEq : blk' = blk := by
                rw [hFGet k] at hfk'
                by_cases hkeq : k = fi
                · subst hkeq; simp only [↓reduceIte, Option.some.injEq] at hfk'; subst hfk'
                  rw [hf] at hfk; cases hfk
                  have hbeq : bk ≠ bi := fun h => hSameTarget ⟨rfl, h⟩
                  rw [hBGet bk] at hbk'; simp only [hbeq, ↓reduceIte] at hbk'
                  rw [hbk] at hbk'; cases hbk'; rfl
                · simp only [hkeq, ↓reduceIte] at hfk'; rw [hfk] at hfk'; cases hfk'
                  rw [hbk] at hbk'; cases hbk'; rfl
              subst hBlkEq
              have hStep : ∀ remIns env' fl mm,
                  (∀ fl' < fl, ∀ k' bk' fn1 fn2 blk1 blk2 vs' mm',
                    orig.functions[k']? = some fn1 → m'.functions[k']? = some fn2 →
                    fn1.blocks[bk']? = some blk1 → fn2.blocks[bk']? = some blk2 →
                    (match bindParams fn2.valueTypes.length fn2.valueTypes blk2.params vs' with
                     | .error e => Except.error e | .ok env => evalV2Core m' fl' mm' (.block k' bk' env)) =
                    (match bindParams fn1.valueTypes.length fn1.valueTypes blk1.params vs' with
                     | .error e => Except.error e | .ok env => evalV2Core orig fl' mm' (.block k' bk' env))) →
                  evalV2Core m' fl mm (.instrs k bk remIns env') =
                  evalV2Core orig fl mm (.instrs k bk remIns env') := by
                intro remIns; induction remIns with
                | nil =>
                    intro env' fl mm hih
                    unfold evalV2Core
                    simp only [hfk, hfk', hbk, hbk', hRT]
                    cases blk'.term with
                    | ret _ => rfl
                    | trap => rfl
                    | jump tgt args =>
                        dsimp only
                        cases fl with
                        | zero => rfl
                        | succ fl' =>
                            dsimp only
                            by_cases ht : tgt < fn.blocks.length
                            · have ht' : tgt < fn'.blocks.length := by omega
                              have hb1 : fn.blocks[tgt]? = some fn.blocks[tgt] := List.getElem?_eq_getElem ht
                              have hb2 : fn'.blocks[tgt]? = some fn'.blocks[tgt] := List.getElem?_eq_getElem ht'
                              rw [hb1, hb2]; dsimp only
                              cases gatherArgs env' args with
                              | error _ => rfl
                              | ok na => exact hih fl' (Nat.lt_succ_self _) k tgt fn fn' _ _ na mm hfk hfk' hb1 hb2
                            · have ht' : ¬ tgt < fn'.blocks.length := by omega
                              rw [List.getElem?_eq_none (Nat.le_of_not_lt ht), List.getElem?_eq_none (Nat.le_of_not_lt ht')]
                    | brIf c tt' ta' et' ea' =>
                        dsimp only
                        cases fl with
                        | zero => rfl
                        | succ fl' =>
                            dsimp only
                            cases env'[c]? with
                            | none => rfl
                            | some cv =>
                                dsimp only
                                by_cases hnz : (cv != 0) = true
                                · simp only [hnz, ↓reduceIte]
                                  by_cases ht : tt' < fn.blocks.length
                                  · have ht' : tt' < fn'.blocks.length := by omega
                                    have hb1 : fn.blocks[tt']? = some fn.blocks[tt'] := List.getElem?_eq_getElem ht
                                    have hb2 : fn'.blocks[tt']? = some fn'.blocks[tt'] := List.getElem?_eq_getElem ht'
                                    rw [hb1, hb2]; dsimp only
                                    cases gatherArgs env' ta' with
                                    | error _ => rfl
                                    | ok na => exact hih fl' (Nat.lt_succ_self _) k tt' fn fn' _ _ na mm hfk hfk' hb1 hb2
                                  · have ht' : ¬ tt' < fn'.blocks.length := by omega
                                    rw [List.getElem?_eq_none (Nat.le_of_not_lt ht), List.getElem?_eq_none (Nat.le_of_not_lt ht')]
                                · have hnzF : (cv != 0) = false := Bool.eq_false_iff.mpr hnz
                                  simp only [hnzF, Bool.false_eq_true, ↓reduceIte]
                                  by_cases ht : et' < fn.blocks.length
                                  · have ht' : et' < fn'.blocks.length := by omega
                                    have hb1 : fn.blocks[et']? = some fn.blocks[et'] := List.getElem?_eq_getElem ht
                                    have hb2 : fn'.blocks[et']? = some fn'.blocks[et'] := List.getElem?_eq_getElem ht'
                                    rw [hb1, hb2]; dsimp only
                                    cases gatherArgs env' ea' with
                                    | error _ => rfl
                                    | ok na => exact hih fl' (Nat.lt_succ_self _) k et' fn fn' _ _ na mm hfk hfk' hb1 hb2
                                  · have ht' : ¬ et' < fn'.blocks.length := by omega
                                    rw [List.getElem?_eq_none (Nat.le_of_not_lt ht), List.getElem?_eq_none (Nat.le_of_not_lt ht')]
                | cons ins rst ihR =>
                    intro env' fl mm hih
                    unfold evalV2Core
                    cases ins with
                    | const dst ty val =>
                        dsimp only
                        split
                        · exact ihR _ fl mm hih
                        · rfl
                    | copy dst src =>
                        dsimp only
                        cases env'[src]? with
                        | none => rfl
                        | some _ => dsimp only; split; exact ihR _ fl mm hih; rfl
                    | binary dst op opTy l r =>
                        dsimp only
                        cases env'[l]? with
                        | none => rfl
                        | some _ =>
                            cases env'[r]? with
                            | none => rfl
                            | some _ => dsimp only; split; exact ihR _ fl mm hih; rfl
                    | cast dst op st dt src =>
                        dsimp only
                        cases env'[src]? with
                        | none => rfl
                        | some _ => dsimp only; split; exact ihR _ fl mm hih; rfl
                    | load dst w s dt addr =>
                        dsimp only
                        cases env'[addr]? with
                        | none => rfl
                        | some av =>
                            dsimp only
                            split
                            · cases memLoadLE mm av.toUInt32 w with
                              | error _ => rfl
                              | ok _ => exact ihR _ fl mm hih
                            · rfl
                    | store w addr val =>
                        dsimp only
                        cases env'[addr]? with
                        | none => rfl
                        | some av =>
                            cases env'[val]? with
                            | none => rfl
                            | some vv =>
                                dsimp only
                                cases memStoreLE mm av.toUInt32 w vv with
                                | error _ => rfl
                                | ok mm' => exact ihR env' fl mm' hih
                    | call dst callee args =>
                        dsimp only
                        split
                        · cases gatherArgs env' args with
                          | error _ => rfl
                          | ok cargs =>
                              dsimp only
                              cases fl with
                              | zero => rfl
                              | succ fl' =>
                                  dsimp only
                                  by_cases hc : callee < orig.functions.length
                                  · have hc' : callee < m'.functions.length := by simp [hDef]; omega
                                    have hf1 : orig.functions[callee]? = some orig.functions[callee] := List.getElem?_eq_getElem hc
                                    have hf2 : m'.functions[callee]? = some m'.functions[callee] := List.getElem?_eq_getElem hc'
                                    rw [hf1, hf2]; dsimp only
                                    have hBL : m'.functions[callee].blocks.length = orig.functions[callee].blocks.length := by
                                      have hg := hFGet callee; rw [hf2] at hg
                                      by_cases hceq : callee = fi
                                      · subst hceq; simp only [↓reduceIte, Option.some.injEq] at hg; rw [hf] at hf1; cases hf1
                                        rw [hg]; simp [f']
                                      · simp only [hceq, ↓reduceIte] at hg; rw [hf1] at hg
                                        have hFEq := Option.some.inj hg; rw [hFEq]
                                    by_cases hb0 : 0 < orig.functions[callee].blocks.length
                                    · have hb0' : 0 < m'.functions[callee].blocks.length := by omega
                                      have hcb1 : orig.functions[callee].blocks[0]? = some orig.functions[callee].blocks[0] := List.getElem?_eq_getElem hb0
                                      have hcb2 : m'.functions[callee].blocks[0]? = some m'.functions[callee].blocks[0] := List.getElem?_eq_getElem hb0'
                                      rw [hcb1, hcb2]; dsimp only
                                      have hCEq := hih fl' (Nat.lt_succ_self _) callee 0 _ _ _ _ cargs mm hf1 hf2 hcb1 hcb2
                                      cases hbp2 : bindParams m'.functions[callee].valueTypes.length m'.functions[callee].valueTypes m'.functions[callee].blocks[0].params cargs with
                                      | error e =>
                                          rw [hbp2] at hCEq; dsimp only at hCEq ⊢
                                          cases hbp1 : bindParams orig.functions[callee].valueTypes.length orig.functions[callee].valueTypes orig.functions[callee].blocks[0].params cargs with
                                          | error _ => rw [hbp1] at hCEq; exact hCEq
                                          | ok ce1 =>
                                              rw [hbp1] at hCEq; dsimp only at hCEq ⊢
                                              cases hcal1 : evalV2Core orig fl' mm (.block callee 0 ce1) with
                                              | error _ => rw [hcal1] at hCEq; exact hCEq
                                              | ok _ => rw [hcal1] at hCEq; cases hCEq
                                      | ok ce2 =>
                                          rw [hbp2] at hCEq; dsimp only at hCEq ⊢
                                          cases hcal2 : evalV2Core m' fl' mm (.block callee 0 ce2) with
                                          | error e =>
                                              rw [hcal2] at hCEq; dsimp only at hCEq ⊢
                                              cases hbp1 : bindParams orig.functions[callee].valueTypes.length orig.functions[callee].valueTypes orig.functions[callee].blocks[0].params cargs with
                                              | error _ => rw [hbp1] at hCEq; dsimp only at hCEq ⊢; exact hCEq
                                              | ok ce1 =>
                                                  rw [hbp1] at hCEq; dsimp only at hCEq ⊢
                                                  cases hcal1 : evalV2Core orig fl' mm (.block callee 0 ce1) with
                                                  | error _ => rw [hcal1] at hCEq; exact hCEq
                                                  | ok _ => rw [hcal1] at hCEq; cases hCEq
                                          | ok r2 =>
                                              rcases r2 with ⟨rv, mm2, rm⟩
                                              rw [hcal2] at hCEq; dsimp only at hCEq ⊢
                                              cases hbp1 : bindParams orig.functions[callee].valueTypes.length orig.functions[callee].valueTypes orig.functions[callee].blocks[0].params cargs with
                                              | error _ => rw [hbp1] at hCEq; cases hCEq
                                              | ok ce1 =>
                                                  rw [hbp1] at hCEq; dsimp only at hCEq ⊢
                                                  cases hcal1 : evalV2Core orig fl' mm (.block callee 0 ce1) with
                                                  | error _ => rw [hcal1] at hCEq; cases hCEq
                                                  | ok r1 =>
                                                      rw [hcal1] at hCEq; cases hCEq; dsimp only
                                                      exact ihR (env'.set dst rv) (min rm fl') mm2 (fun fl'' hlt => hih fl'' (by omega))
                                    · have hb0' : ¬ 0 < m'.functions[callee].blocks.length := by omega
                                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hb0), List.getElem?_eq_none (Nat.le_of_not_lt hb0')]
                                  · have hc' : ¬ callee < m'.functions.length := by simp [hDef]; omega
                                    rw [List.getElem?_eq_none (Nat.le_of_not_lt hc), List.getElem?_eq_none (Nat.le_of_not_lt hc')]
                        · rfl
              unfold evalV2Core
              simp only [hfk, hfk', hbk, hbk']
              exact hStep blk'.instrs env0 fuel mem (fun fl' hlt => ih fl' hlt)
  intro fIdx args initMem fuel
  change evalModuleV2 m' fIdx args initMem fuel = evalModuleV2 orig fIdx args initMem fuel
  unfold evalModuleV2
  simp only [hVal, hVal', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hMS : m'.memSize = orig.memSize := by simp [hDef]
  by_cases hfi2 : fIdx < orig.functions.length
  · have hfi2' : fIdx < m'.functions.length := by simp [hDef]; omega
    have hf1 : orig.functions[fIdx]? = some orig.functions[fIdx] := List.getElem?_eq_getElem hfi2
    have hf2 : m'.functions[fIdx]? = some m'.functions[fIdx] := List.getElem?_eq_getElem hfi2'
    rw [hf1, hf2]; dsimp only
    have hSig : m'.functions[fIdx].paramCount = orig.functions[fIdx].paramCount ∧
        m'.functions[fIdx].blocks.length = orig.functions[fIdx].blocks.length := by
      have hg := hFGet fIdx; rw [hf2] at hg
      by_cases hceq : fIdx = fi
      · subst hceq; simp only [↓reduceIte, Option.some.injEq] at hg; rw [hf] at hf1; cases hf1
        rw [hg]; simp [f']
      · simp only [hceq, ↓reduceIte] at hg; rw [hf1] at hg
        have hFEq := Option.some.inj hg; rw [hFEq]; exact ⟨rfl, rfl⟩
    simp only [hSig.1, hMS]
    split
    · rfl
    · split
      · rfl
      · unfold evalFuncV2
        cases fuel with
        | zero => rfl
        | succ fuel' =>
            simp only [hf1, hf2]
            by_cases hb0 : 0 < orig.functions[fIdx].blocks.length
            · have hb0' : 0 < m'.functions[fIdx].blocks.length := by omega
              have hcb1 : orig.functions[fIdx].blocks[0]? = some orig.functions[fIdx].blocks[0] := List.getElem?_eq_getElem hb0
              have hcb2 : m'.functions[fIdx].blocks[0]? = some m'.functions[fIdx].blocks[0] := List.getElem?_eq_getElem hb0'
              rw [hcb1, hcb2]; dsimp only
              exact congrArg (fun r => match r with | .error e => Except.error e | .ok (v, fm, _) => Except.ok (v, fm))
                (hCore fuel' fIdx 0 _ _ _ _ args initMem hf1 hf2 hcb1 hcb2)
            · have hb0' : ¬ 0 < m'.functions[fIdx].blocks.length := by omega
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hb0), List.getElem?_eq_none (Nat.le_of_not_lt hb0')]
  · have hfi2' : ¬ fIdx < m'.functions.length := by simp [hDef]; omega
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hfi2), List.getElem?_eq_none (Nat.le_of_not_lt hfi2')]

/-- Semantic soundness predicate for every entry in the target-independent Gate 1 branch
    provenance table `extractIrBranchProvenance orig opt cert`. -/
def IrBranchOutcomeSound (orig opt : ModuleV2) (cert : OptCert) (fi bi : Nat)
    (outcome : IrBranchOutcome) : Prop :=
  ∃ (origF optF : FunctionV2) (fcert : OptFuncCert) (origB : BlockV2)
    (cond tt et : Nat) (ta ea : List Nat),
    orig.functions[fi]? = some origF ∧
    opt.functions[fi]? = some optF ∧
    cert.funcs[fi]? = some fcert ∧
    origF.blocks[bi]? = some origB ∧
    origB.term = .brIf cond tt ta et ea ∧
    match outcome with
    | .surviving optBlock =>
        ∃ h1 h2 optB,
          fcert.blocks[bi]? = some (.live optBlock h1 h2) ∧
          optF.blocks[optBlock]? = some optB ∧
          isBrIfTerm optB.term = true ∧
          validateOptLiveBlock orig origF origB opt optF fcert optBlock h1 h2 = true
    | .constantFolded taken =>
        (∃ nodes1 effs sargs,
          symExecBlock orig origF origB [] =
            some (nodes1, effs, .jump (if taken then tt else et) sargs) ∧
          (∀ fIdx args initMem fuel,
            evalModuleV2 (replaceBlockTerm orig fi bi (if taken then .jump tt ta else .jump et ea))
              fIdx args initMem fuel =
            evalModuleV2 orig fIdx args initMem fuel)) ∧
        (fcert.blocks[bi]? = some .foldedTrampoline ∨
          ∃ ob h1 h2 optB,
            fcert.blocks[bi]? = some (.live ob h1 h2) ∧
            optF.blocks[ob]? = some optB ∧
            isBrIfTerm optB.term = false)
    | .sameTargetFolded =>
        (∃ ob h1 h2 optB nodes1 vm1 vd1 nodes2 vm2 vd2 origEff sc sta sea
            nodes1a ttOrig ttArgs nodes2a destOpt optNodes,
          fcert.blocks[bi]? = some (.live ob h1 h2) ∧
          optF.blocks[ob]? = some optB ∧
          isBrIfTerm optB.term = false ∧
          bindBlockSymParams origF [] origB.params 0
            (List.replicate origF.valueTypes.length 0)
            (List.replicate origF.valueTypes.length false) = some (nodes1, vm1, vd1) ∧
          symExecInstrs orig nodes1 origB.instrs vm1 vd1 [] = some (nodes2, vm2, vd2, origEff) ∧
          vm2[cond]? = some sc ∧
          vd2[cond]? = some true ∧
          mapSymIds vm2 vd2 ta = some sta ∧
          mapSymIds vm2 vd2 ea = some sea ∧
          resolveEdgeHops orig origF fcert nodes2 tt sta h1 = some (nodes1a, ttOrig, ttArgs) ∧
          lookupLiveOptBlock fcert ttOrig = some destOpt ∧
          ((tt = et ∧ sta = sea ∧ nodes2a = nodes1a) ∨
            (∃ etOrig etArgs,
              resolveEdgeHops orig origF fcert nodes1a et sea h2 = some (nodes2a, etOrig, etArgs) ∧
              lookupLiveOptBlock fcert etOrig = some destOpt ∧
              etArgs = ttArgs)) ∧
          symExecBlock opt optF optB nodes2a = some (optNodes, origEff, .jump destOpt ttArgs)) ∨
        (fcert.blocks[bi]? = some .foldedTrampoline ∧ bi > 0 ∧ tt = et ∧
          ∀ fIdx args initMem fuel,
            evalModuleV2 (replaceBlockTerm orig fi bi (.jump tt ta)) fIdx args initMem fuel =
            evalModuleV2 orig fIdx args initMem fuel)
    | .jumpThreaded =>
        fcert.blocks[bi]? = some .foldedTrampoline ∧ bi > 0 ∧
        (∃ (srcBi srcOb : Nat) (h1 h2 : List Nat) (srcB : BlockV2)
            (nodesIn : List SymNode) (sargsIn : List Nat) (nodesOut : List SymNode)
            (nextT : Nat) (nextArgs : List Nat),
          fcert.blocks[srcBi]? = some (OptBlockRule.live srcOb h1 h2) ∧
          origF.blocks[srcBi]? = some srcB ∧
          (bi ∈ h1 ∨ bi ∈ h2) ∧
          validateOptLiveBlock orig origF srcB opt optF fcert srcOb h1 h2 = true ∧
          symExecBlockWithArgs orig origF origB nodesIn sargsIn =
            some (nodesOut, [], .jump nextT nextArgs)) ∧
        (∀ (predBi predOb : Nat) (ph1 ph2 : List Nat) (predB : BlockV2)
            (nodes1 : List SymNode) (predEff : List SymEffect) (predTerm : CanonTerm),
          fcert.blocks[predBi]? = some (OptBlockRule.live predOb ph1 ph2) →
          origF.blocks[predBi]? = some predB →
          symExecBlock orig origF predB [] = some (nodes1, predEff, predTerm) →
          (∀ sargs, predTerm = .jump bi sargs →
            ∃ rest nodes' nextT nextArgs nodesEnd destOrig destArgs destOpt,
              ph1 = bi :: rest ∧
              symExecBlockWithArgs orig origF origB nodes1 sargs =
                some (nodes', [], .jump nextT nextArgs) ∧
              resolveEdgeHops orig origF fcert nodes' nextT nextArgs rest =
                some (nodesEnd, destOrig, destArgs) ∧
              lookupLiveOptBlock fcert destOrig = some destOpt) ∧
          (∀ c ta' et' ea', predTerm = .brIf c bi ta' et' ea' →
            ∃ rest nodes' nextT nextArgs nodesEnd destOrig destArgs destOpt,
              ph1 = bi :: rest ∧
              symExecBlockWithArgs orig origF origB nodes1 ta' =
                some (nodes', [], .jump nextT nextArgs) ∧
              resolveEdgeHops orig origF fcert nodes' nextT nextArgs rest =
                some (nodesEnd, destOrig, destArgs) ∧
              lookupLiveOptBlock fcert destOrig = some destOpt) ∧
          (∀ c tt' ta' ea', predTerm = .brIf c tt' ta' bi ea' →
            ∃ nodes1' ttOrig ttArgs rest nodes' nextT nextArgs nodesEnd destOrig destArgs destOpt,
              resolveEdgeHops orig origF fcert nodes1 tt' ta' ph1 =
                some (nodes1', ttOrig, ttArgs) ∧
              ph2 = bi :: rest ∧
              symExecBlockWithArgs orig origF origB nodes1' ea' =
                some (nodes', [], .jump nextT nextArgs) ∧
              resolveEdgeHops orig origF fcert nodes' nextT nextArgs rest =
                some (nodesEnd, destOrig, destArgs) ∧
              lookupLiveOptBlock fcert destOrig = some destOpt))
    | .deadBlock =>
        fcert.blocks[bi]? = some .dead ∧ bi > 0 ∧
        ∀ entryFi args initMem fuel,
          evalFuncV2Visits orig entryFi args initMem fuel fi bi = false

private theorem resolveEdgeHops_mem_effectFree_jump {origM : ModuleV2} {origF : FunctionV2}
    {fcert : OptFuncCert} :
    ∀ (hops : List Nat) (nodes : List SymNode) (target : Nat) (sargs : List Nat)
      (nodesEnd : List SymNode) (destOrig : Nat) (destArgs : List Nat),
      resolveEdgeHops origM origF fcert nodes target sargs hops = some (nodesEnd, destOrig, destArgs) →
      ∀ bi ∈ hops,
        ∃ hopB nodesIn sargsIn nodesOut nextT nextArgs,
          origF.blocks[bi]? = some hopB ∧
          symExecBlockWithArgs origM origF hopB nodesIn sargsIn =
            some (nodesOut, [], .jump nextT nextArgs)
  | [], _, _, _, _, _, _, _, _, hmem => by cases hmem
  | hop :: rest, nodes, target, sargs, nodesEnd, destOrig, destArgs, hRes, bi, hmem => by
      simp only [resolveEdgeHops] at hRes
      split at hRes
      · cases hRes
      · cases hb : origF.blocks[hop]? with
        | none => simp only [hb] at hRes; cases hRes
        | some hopB =>
            cases hr : fcert.blocks[hop]? with
            | none => simp only [hb, hr] at hRes; cases hRes
            | some rule =>
                simp only [hb, hr] at hRes
                split at hRes
                · cases hRes
                · cases hs : symExecBlockWithArgs origM origF hopB nodes sargs with
                  | none => simp only [hs] at hRes; cases hRes
                  | some p =>
                      rcases p with ⟨nodes', effs, term⟩
                      cases effs with
                      | cons _ _ => simp only [hs] at hRes; cases hRes
                      | nil =>
                          cases term with
                          | brIf _ _ _ _ _ => simp only [hs] at hRes; cases hRes
                          | ret _ | trap => simp only [hs] at hRes; cases hRes
                          | jump nextT nextArgs =>
                              simp only [hs] at hRes
                              rcases List.mem_cons.mp hmem with rfl | hrest
                              · exact ⟨hopB, nodes, sargs, nodes', nextT, nextArgs, hb, hs⟩
                              · exact resolveEdgeHops_mem_effectFree_jump rest nodes' nextT nextArgs
                                  nodesEnd destOrig destArgs hRes bi hrest

private theorem resolveEdgeHops_enter_nonLive {origM : ModuleV2} {origF : FunctionV2}
    {fcert : OptFuncCert} {bi : Nat} {origB : BlockV2}
    {nodes : List SymNode} {sargs : List Nat} {hops : List Nat}
    {nodesEnd : List SymNode} {destOrig : Nat} {destArgs : List Nat} {destOpt : Nat}
    (hb : origF.blocks[bi]? = some origB)
    (hNonLive : lookupLiveOptBlock fcert bi = none)
    (hRes : resolveEdgeHops origM origF fcert nodes bi sargs hops = some (nodesEnd, destOrig, destArgs))
    (hDest : lookupLiveOptBlock fcert destOrig = some destOpt) :
    ∃ rest nodes' nextT nextArgs,
      hops = bi :: rest ∧
      symExecBlockWithArgs origM origF origB nodes sargs =
        some (nodes', [], .jump nextT nextArgs) ∧
      resolveEdgeHops origM origF fcert nodes' nextT nextArgs rest =
        some (nodesEnd, destOrig, destArgs) := by
  cases hops with
  | nil =>
      simp only [resolveEdgeHops, Option.some.injEq, Prod.mk.injEq] at hRes
      rcases hRes with ⟨_, rfl, _⟩
      rw [hNonLive] at hDest; cases hDest
  | cons hop rest =>
      simp only [resolveEdgeHops] at hRes
      by_cases hne : (bi != hop) = true
      · simp only [hne, ↓reduceIte] at hRes; cases hRes
      · have heq : hop = bi := (beq_iff_eq.mp (by simpa [bne] using hne)).symm
        rw [heq] at hRes ⊢
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hb] at hRes
        cases hr : fcert.blocks[bi]? with
        | none => simp only [hr] at hRes; cases hRes
        | some rule =>
            simp only [hr] at hRes
            split at hRes
            · cases hRes
            · cases hs : symExecBlockWithArgs origM origF origB nodes sargs with
              | none => simp only [hs] at hRes; cases hRes
              | some p =>
                  rcases p with ⟨nodes', effs, term⟩
                  cases effs with
                  | cons _ _ => simp only [hs] at hRes; cases hRes
                  | nil =>
                      cases term with
                      | brIf _ _ _ _ _ => simp only [hs] at hRes; cases hRes
                      | ret _ | trap => simp only [hs] at hRes; cases hRes
                      | jump nextT nextArgs =>
                          simp only [hs] at hRes
                          exact ⟨rest, nodes', nextT, nextArgs, rfl, rfl, hRes⟩

private theorem symExecBlock_nonBrIf_ne_brIf {m : ModuleV2} {f : FunctionV2} {b : BlockV2}
    {nodes nodes' : List SymNode} {effs : List SymEffect} {c tt et : Nat} {ta ea : List Nat}
    (hNotBr : isBrIfTerm b.term = false)
    (hSym : symExecBlock m f b nodes = some (nodes', effs, .brIf c tt ta et ea)) : False := by
  unfold symExecBlock at hSym
  cases hbp : bindBlockSymParams f nodes b.params 0
      (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length false) with
  | none => simp only [hbp] at hSym; cases hSym
  | some s1 =>
      rcases s1 with ⟨n1, vm1, vd1⟩
      simp only [hbp, symExecBlockBody] at hSym
      cases hsi : symExecInstrs m n1 b.instrs vm1 vd1 [] with
      | none => simp only [hsi] at hSym; cases hSym
      | some s2 =>
          rcases s2 with ⟨n2, vm2, vd2, ef⟩
          simp only [hsi] at hSym
          cases ht : b.term with
          | brIf _ _ _ _ _ => simp [ht, isBrIfTerm] at hNotBr
          | jump t a =>
              simp only [ht] at hSym
              cases hm : mapSymIds vm2 vd2 a <;> simp only [hm] at hSym <;> cases hSym
          | ret v =>
              simp only [ht] at hSym
              cases hvm : vm2[v]? <;> cases hvd : vd2[v]? <;> simp only [hvm, hvd] at hSym <;>
                try cases hSym
              rename_i bv; cases bv <;> cases hSym
          | trap =>
              simp only [ht] at hSym
              cases hSym

private theorem validateOptLiveBlock_unpack {origM optM : ModuleV2} {origF optF : FunctionV2}
    {origB optB : BlockV2} {fcert : OptFuncCert} {ob : Nat} {h1 h2 : List Nat}
    (hopb : optF.blocks[ob]? = some optB)
    (hLive : validateOptLiveBlock origM origF origB optM optF fcert ob h1 h2 = true) :
    ∃ nodes1 origEff origTerm nodes2 mappedTerm optNodes optEff optTerm,
      symExecBlock origM origF origB [] = some (nodes1, origEff, origTerm) ∧
      remapOrigTerm origM origF fcert nodes1 origTerm h1 h2 = some (nodes2, mappedTerm) ∧
      symExecBlock optM optF optB nodes2 = some (optNodes, optEff, optTerm) ∧
      origEff = optEff ∧ mappedTerm = optTerm := by
  unfold validateOptLiveBlock at hLive
  rw [hopb] at hLive; dsimp only at hLive
  split at hLive
  · cases hLive
  · cases hs1 : symExecBlock origM origF origB [] with
    | none => rw [hs1] at hLive; cases hLive
    | some p1 =>
        rcases p1 with ⟨nodes1, origEff, origTerm⟩
        rw [hs1] at hLive; dsimp only at hLive
        cases hrm : remapOrigTerm origM origF fcert nodes1 origTerm h1 h2 with
        | none => rw [hrm] at hLive; cases hLive
        | some p2 =>
            rcases p2 with ⟨nodes2, mappedTerm⟩
            rw [hrm] at hLive; dsimp only at hLive
            cases hs2 : symExecBlock optM optF optB nodes2 with
            | none => rw [hs2] at hLive; cases hLive
            | some p3 =>
                rcases p3 with ⟨optNodes, optEff, optTerm⟩
                rw [hs2] at hLive; dsimp only at hLive
                simp only [Bool.and_eq_true, beq_iff_eq] at hLive
                exact ⟨nodes1, origEff, origTerm, nodes2, mappedTerm, optNodes, optEff, optTerm,
                  rfl, hrm, hs2, hLive.1, hLive.2⟩

private theorem classifyOrigBrIfCond_sound {orig : ModuleV2} {origF : FunctionV2} {origB : BlockV2}
    {fi bi : Nat} {cond tt et : Nat} {ta ea : List Nat} {out : IrBranchOutcome}
    (hVal : validateModuleV2 orig = true)
    (hf : orig.functions[fi]? = some origF)
    (hb : origF.blocks[bi]? = some origB)
    (hTerm : origB.term = .brIf cond tt ta et ea)
    (hCls : classifyOrigBrIfCond orig origF origB = some out) :
    match out with
    | .constantFolded taken =>
        ∃ nodes1 effs sargs,
          symExecBlock orig origF origB [] =
            some (nodes1, effs, .jump (if taken then tt else et) sargs) ∧
          (∀ fIdx args initMem fuel,
            evalModuleV2 (replaceBlockTerm orig fi bi (if taken then .jump tt ta else .jump et ea))
              fIdx args initMem fuel =
            evalModuleV2 orig fIdx args initMem fuel)
    | .sameTargetFolded =>
        tt = et ∧
        (∀ fIdx args initMem fuel,
          evalModuleV2 (replaceBlockTerm orig fi bi (.jump tt ta)) fIdx args initMem fuel =
          evalModuleV2 orig fIdx args initMem fuel)
    | .jumpThreaded => True
    | _ => False := by
  unfold classifyOrigBrIfCond at hCls
  rw [hTerm] at hCls; dsimp only at hCls
  cases hbp : bindBlockSymParams origF [] origB.params 0
      (List.replicate origF.valueTypes.length 0) (List.replicate origF.valueTypes.length false) with
  | none => rw [hbp] at hCls; cases hCls
  | some s1 =>
      rcases s1 with ⟨nodes1, vm1, vd1⟩; rw [hbp] at hCls; dsimp only at hCls
      cases hsi : symExecInstrs orig nodes1 origB.instrs vm1 vd1 [] with
      | none => rw [hsi] at hCls; cases hCls
      | some s2 =>
          rcases s2 with ⟨nodes2, vm2, vd2, effs⟩; rw [hsi] at hCls; dsimp only at hCls
          cases hvm : vm2[cond]? with
          | none => simp only [hvm] at hCls; cases hCls
          | some sc =>
              cases hvd : vd2[cond]? with
              | none => simp only [hvm, hvd] at hCls; cases hCls
              | some bc =>
                  cases bc with
                  | false => simp only [hvm, hvd] at hCls; cases hCls
                  | true =>
                      cases hmta : mapSymIds vm2 vd2 ta with
                      | none => simp only [hvm, hvd, hmta] at hCls; cases hCls
                      | some sta =>
                          cases hmea : mapSymIds vm2 vd2 ea with
                          | none => simp only [hvm, hvd, hmta, hmea] at hCls; cases hCls
                          | some sea =>
                              simp only [hvm, hvd, hmta, hmea] at hCls
                              cases hgc : arenaGetConst nodes2 sc with
                              | some p =>
                                  rcases p with ⟨_, cv⟩
                                  simp only [hgc] at hCls; cases hCls
                                  by_cases hnz : (cv != 0) = true
                                  · simp only [hnz, ↓reduceIte]
                                    have hSym1 : symExecBlock orig origF origB [] = some (nodes2, effs, .jump tt sta) := by
                                      simp [symExecBlock, symExecBlockBody, hbp, hsi, hTerm, hvm, hvd, hmta, hmea, hgc, hnz]
                                    have hSym2 : symExecBlock orig origF { origB with term := .jump tt ta } [] = some (nodes2, effs, .jump tt sta) := by
                                      simp [symExecBlock, symExecBlockBody, hbp, hsi, hmta]
                                    exact ⟨nodes2, effs, sta, hSym1,
                                      replaceBlockTerm_equiv_of_symExec hVal hf hb hTerm (Or.inl rfl) hSym1 hSym2⟩
                                  · have hnzF : (cv != 0) = false := Bool.eq_false_iff.mpr hnz
                                    simp only [hnzF, Bool.false_eq_true, ↓reduceIte]
                                    have hSym1 : symExecBlock orig origF origB [] = some (nodes2, effs, .jump et sea) := by
                                      simp [symExecBlock, symExecBlockBody, hbp, hsi, hTerm, hvm, hvd, hmta, hmea, hgc, hnzF]
                                    have hSym2 : symExecBlock orig origF { origB with term := .jump et ea } [] = some (nodes2, effs, .jump et sea) := by
                                      simp [symExecBlock, symExecBlockBody, hbp, hsi, hmea]
                                    exact ⟨nodes2, effs, sea, hSym1,
                                      replaceBlockTerm_equiv_of_symExec hVal hf hb hTerm (Or.inr rfl) hSym1 hSym2⟩
                              | none =>
                                  simp only [hgc] at hCls
                                  split at hCls
                                  · rename_i hSame
                                    cases hCls
                                    simp only [Bool.and_eq_true, beq_iff_eq] at hSame
                                    rcases hSame with ⟨rfl, rfl⟩
                                    have hSym1 : symExecBlock orig origF origB [] = some (nodes2, effs, .jump tt sta) := by
                                      simp [symExecBlock, symExecBlockBody, hbp, hsi, hTerm, hvm, hvd, hmta, hmea, hgc]
                                    have hSym2 : symExecBlock orig origF { origB with term := .jump tt ta } [] = some (nodes2, effs, .jump tt sta) := by
                                      simp [symExecBlock, symExecBlockBody, hbp, hsi, hmta]
                                    exact ⟨rfl, replaceBlockTerm_equiv_of_symExec hVal hf hb hTerm (Or.inl rfl) hSym1 hSym2⟩
                                  · cases hCls; trivial

private theorem extractIrBranchesBlocksAux_spec {orig opt : ModuleV2} {cert : OptCert}
    (hVal : validateIrOpt orig opt cert = true)
    (hRel : ValidOptRel orig opt cert)
    {fi : Nat} {origF optF : FunctionV2} {fcert : OptFuncCert}
    (hof : orig.functions[fi]? = some origF)
    (hopf : opt.functions[fi]? = some optF)
    (hcf : cert.funcs[fi]? = some fcert) :
    ∀ (base : Nat) (bs : List BlockV2) (out : List IrBranchProvenance),
      (∀ (k : Nat) (b : BlockV2), bs[k]? = some b → origF.blocks[base + k]? = some b) →
      extractIrBranchesBlocksAux orig origF optF fcert fi base bs = some out →
      (∀ p ∈ out, p.funcIdx = fi ∧ base ≤ p.origBlock ∧ IrBranchOutcomeSound orig opt cert fi p.origBlock p.outcome) ∧
      (∀ (i j : Nat) (p1 p2 : IrBranchProvenance), i < j → out[i]? = some p1 → out[j]? = some p2 → p1.origBlock < p2.origBlock) ∧
      (∀ (k : Nat) (b : BlockV2), bs[k]? = some b → isBrIfTerm b.term = true →
        ∃ outcome, { funcIdx := fi, origBlock := base + k, outcome } ∈ out) := by
  intro base bs
  induction bs generalizing base with
  | nil =>
      intro out _ h
      simp [extractIrBranchesBlocksAux] at h; subst h
      exact ⟨fun _ hp => (by cases hp), fun _ _ _ _ _ hi => (by cases hi), fun _ _ hk => (by cases hk)⟩
  | cons origB rest ih =>
      intro out hGet h
      simp only [extractIrBranchesBlocksAux] at h
      have hGetRest : ∀ k b, rest[k]? = some b → origF.blocks[(base + 1) + k]? = some b := by
        intro k b hk; simpa [Nat.add_assoc, Nat.add_comm 1 k] using hGet (k + 1) b hk
      by_cases hbr : isBrIfTerm origB.term = true
      · simp only [hbr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hrl : fcert.blocks[base]? with
        | none => simp only [hrl] at h; cases h
        | some rule =>
            simp only [hrl] at h
            cases hcl : classifyBlockBrIfRule orig origF origB optF rule with
            | none => simp only [hcl] at h; cases h
            | some outcome =>
                simp only [hcl] at h
                cases htl : extractIrBranchesBlocksAux orig origF optF fcert fi (base + 1) rest with
                | none => simp only [htl] at h; cases h
                | some tail =>
                    simp only [htl] at h; cases h
                    rcases ih (base + 1) tail hGetRest htl with ⟨hTSound, hTOrd, hTComp⟩
                    have hOrigB : origF.blocks[base]? = some origB := by simpa using hGet 0 origB rfl
                    have hTermEx : ∃ cond tt ta et ea, origB.term = .brIf cond tt ta et ea := by
                      cases ht : origB.term with
                      | brIf c t ta e ea => exact ⟨c, t, ta, e, ea, rfl⟩
                      | jump _ _ | ret _ | trap => simp [ht, isBrIfTerm] at hbr
                    rcases hTermEx with ⟨cond, tt, ta, et, ea, hTerm⟩
                    rcases hRel.funcRel fi origF optF fcert hof hopf hcf with ⟨_, _, _, _, _, _, hRuleAll⟩
                    have hRuleOk := hRuleAll base rule hrl
                    have hHeadSound : IrBranchOutcomeSound orig opt cert fi base outcome := by
                      refine ⟨origF, optF, fcert, origB, cond, tt, et, ta, ea, hof, hopf, hcf, hOrigB, hTerm, ?_⟩
                      cases rule with
                      | dead =>
                          simp only [classifyBlockBrIfRule] at hcl; cases hcl
                          simp only [validateOptBlockRule, decide_eq_true_eq] at hRuleOk
                          exact ⟨hrl, hRuleOk, fun entryFi args initMem fuel =>
                            validateIrOpt_dead_unreachable orig opt cert hVal hcf hrl entryFi args initMem fuel⟩
                      | foldedTrampoline =>
                          simp only [classifyBlockBrIfRule] at hcl
                          simp only [validateOptBlockRule, Bool.and_eq_true, decide_eq_true_eq] at hRuleOk
                          rcases hRuleOk with ⟨hBiGt, hRef⟩
                          have hCS := classifyOrigBrIfCond_sound hRel.valOrig hof hOrigB hTerm hcl
                          cases outcome with
                          | constantFolded taken => exact ⟨hCS, Or.inl hrl⟩
                          | sameTargetFolded => exact Or.inr ⟨hrl, hBiGt, hCS.1, hCS.2⟩
                          | jumpThreaded =>
                              have hNonLive : lookupLiveOptBlock fcert base = none := by
                                simp [lookupLiveOptBlock, hrl]
                              refine ⟨hrl, hBiGt, ?_, ?_⟩
                              · unfold isHopReferencedInLiveRules at hRef
                                rcases List.any_eq_true.mp hRef with ⟨srcRule, hSrcMem, hSrcHit⟩
                                rcases List.getElem_of_mem hSrcMem with ⟨srcBi, hSrcLt, rfl⟩
                                have hSrcAt : fcert.blocks[srcBi]? = some fcert.blocks[srcBi] :=
                                  List.getElem?_eq_getElem hSrcLt
                                cases hSR : fcert.blocks[srcBi] with
                                | dead => rw [hSR] at hSrcHit; cases hSrcHit
                                | foldedTrampoline => rw [hSR] at hSrcHit; cases hSrcHit
                                | live srcOb sh1 sh2 =>
                                    rw [hSR] at hSrcHit hSrcAt
                                    simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hSrcHit
                                    have hSrcOk := hRuleAll srcBi (.live srcOb sh1 sh2) hSrcAt
                                    simp only [validateOptBlockRule] at hSrcOk
                                    cases hSrcB : origF.blocks[srcBi]? with
                                    | none => rw [hSrcB] at hSrcOk; cases hSrcOk
                                    | some srcB =>
                                        rw [hSrcB] at hSrcOk
                                        have hSrcOptB : ∃ sb, optF.blocks[srcOb]? = some sb := by
                                          unfold validateOptLiveBlock at hSrcOk
                                          cases ho2 : optF.blocks[srcOb]? with
                                          | none => rw [ho2] at hSrcOk; cases hSrcOk
                                          | some sb => exact ⟨sb, rfl⟩
                                        rcases hSrcOptB with ⟨sb, hsb⟩
                                        rcases validateOptLiveBlock_unpack hsb hSrcOk with
                                          ⟨n1, _, srcTerm, n2, mappedT, _, _, _, _, hrm, _, _, _⟩
                                        have hHopStep : ∃ nodesIn sargsIn nodesOut nextT nextArgs,
                                            symExecBlockWithArgs orig origF origB nodesIn sargsIn =
                                              some (nodesOut, [], .jump nextT nextArgs) := by
                                          cases srcTerm with
                                          | ret _ | trap =>
                                              simp only [remapOrigTerm] at hrm
                                              split at hrm
                                              · rename_i hEmp
                                                simp only [Bool.and_eq_true, List.isEmpty_iff] at hEmp
                                                rcases hSrcHit with hm1 | hm2
                                                · rw [hEmp.1] at hm1; cases hm1
                                                · rw [hEmp.2] at hm2; cases hm2
                                              · cases hrm
                                          | jump t a =>
                                              simp only [remapOrigTerm] at hrm
                                              split at hrm
                                              · cases hrm
                                              · rename_i hEmp2
                                                have hsh2Empty : sh2 = [] := by
                                                  cases sh2 with
                                                  | nil => rfl
                                                  | cons _ _ => simp at hEmp2
                                                cases hr1 : resolveEdgeHops orig origF fcert n1 t a sh1 with
                                                | none => rw [hr1] at hrm; cases hrm
                                                | some p1 =>
                                                    rcases p1 with ⟨n1', d1, a1⟩
                                                    have hIn1 : base ∈ sh1 := by
                                                      rcases hSrcHit with hm1 | hm2
                                                      · exact hm1
                                                      · rw [hsh2Empty] at hm2; cases hm2
                                                    rcases resolveEdgeHops_mem_effectFree_jump sh1 n1 t a n1' d1 a1 hr1 base hIn1 with
                                                      ⟨hopB, ni, si, no, nt, na, hhb, hsym⟩
                                                    rw [hOrigB] at hhb; cases hhb
                                                    exact ⟨ni, si, no, nt, na, hsym⟩
                                          | brIf c t1 a1 t2 a2 =>
                                              simp only [remapOrigTerm] at hrm
                                              cases hr1 : resolveEdgeHops orig origF fcert n1 t1 a1 sh1 with
                                              | none => rw [hr1] at hrm; cases hrm
                                              | some p1 =>
                                                  rcases p1 with ⟨n1', d1, da1⟩
                                                  rw [hr1] at hrm; dsimp only at hrm
                                                  cases hl1 : lookupLiveOptBlock fcert d1 with
                                                  | none => rw [hl1] at hrm; cases hrm
                                                  | some o1 =>
                                                      rw [hl1] at hrm; dsimp only at hrm
                                                      cases hr2 : resolveEdgeHops orig origF fcert n1' t2 a2 sh2 with
                                                      | none => rw [hr2] at hrm; cases hrm
                                                      | some p2 =>
                                                          rcases p2 with ⟨n2', d2, da2⟩
                                                          rcases hSrcHit with hm1 | hm2
                                                          · rcases resolveEdgeHops_mem_effectFree_jump sh1 n1 t1 a1 n1' d1 da1 hr1 base hm1 with
                                                              ⟨hopB, ni, si, no, nt, na, hhb, hsym⟩
                                                            rw [hOrigB] at hhb; cases hhb
                                                            exact ⟨ni, si, no, nt, na, hsym⟩
                                                          · rcases resolveEdgeHops_mem_effectFree_jump sh2 n1' t2 a2 n2' d2 da2 hr2 base hm2 with
                                                              ⟨hopB, ni, si, no, nt, na, hhb, hsym⟩
                                                            rw [hOrigB] at hhb; cases hhb
                                                            exact ⟨ni, si, no, nt, na, hsym⟩
                                        rcases hHopStep with ⟨ni, si, no, nt, na, hsym⟩
                                        exact ⟨srcBi, srcOb, sh1, sh2, srcB, ni, si, no, nt, na,
                                          hSrcAt, hSrcB, hSrcHit, hSrcOk, hsym⟩
                              · intro predBi predOb ph1 ph2 predB nodes1 predEff predTerm hPredRule hPredB hPredSym
                                have hPredOk := hRuleAll predBi (.live predOb ph1 ph2) hPredRule
                                simp only [validateOptBlockRule, hPredB] at hPredOk
                                have hPredOptB : ∃ pb, optF.blocks[predOb]? = some pb := by
                                  unfold validateOptLiveBlock at hPredOk
                                  cases ho2 : optF.blocks[predOb]? with
                                  | none => rw [ho2] at hPredOk; cases hPredOk
                                  | some pb => exact ⟨pb, rfl⟩
                                rcases hPredOptB with ⟨pb, hpb⟩
                                rcases validateOptLiveBlock_unpack hpb hPredOk with
                                  ⟨n1, pEff, pTerm, n2, mTerm, _, _, _, hs1, hrm, _, _, _⟩
                                rw [hPredSym] at hs1; cases hs1
                                refine ⟨?_, ?_, ?_⟩
                                · intro sargs hEq; subst hEq
                                  simp only [remapOrigTerm] at hrm
                                  split at hrm
                                  · cases hrm
                                  · cases hr1 : resolveEdgeHops orig origF fcert nodes1 base sargs ph1 with
                                    | none => rw [hr1] at hrm; cases hrm
                                    | some p1 =>
                                        rcases p1 with ⟨nEnd, dOrig, dArgs⟩
                                        rw [hr1] at hrm; dsimp only at hrm
                                        cases hl1 : lookupLiveOptBlock fcert dOrig with
                                        | none => rw [hl1] at hrm; cases hrm
                                        | some dOpt =>
                                            rcases resolveEdgeHops_enter_nonLive hOrigB hNonLive hr1 hl1 with
                                              ⟨rest, nodes', nextT, nextArgs, hph, hsym, hrest⟩
                                            exact ⟨rest, nodes', nextT, nextArgs, nEnd, dOrig, dArgs, dOpt,
                                              hph, hsym, hrest, hl1⟩
                                · intro c ta' et' ea' hEq; subst hEq
                                  simp only [remapOrigTerm] at hrm
                                  cases hr1 : resolveEdgeHops orig origF fcert nodes1 base ta' ph1 with
                                  | none => rw [hr1] at hrm; cases hrm
                                  | some p1 =>
                                      rcases p1 with ⟨nEnd, dOrig, dArgs⟩
                                      rw [hr1] at hrm; dsimp only at hrm
                                      cases hl1 : lookupLiveOptBlock fcert dOrig with
                                      | none => rw [hl1] at hrm; cases hrm
                                      | some dOpt =>
                                          rcases resolveEdgeHops_enter_nonLive hOrigB hNonLive hr1 hl1 with
                                            ⟨rest, nodes', nextT, nextArgs, hph, hsym, hrest⟩
                                          exact ⟨rest, nodes', nextT, nextArgs, nEnd, dOrig, dArgs, dOpt,
                                            hph, hsym, hrest, hl1⟩
                                · intro c tt' ta' ea' hEq; subst hEq
                                  simp only [remapOrigTerm] at hrm
                                  cases hr1 : resolveEdgeHops orig origF fcert nodes1 tt' ta' ph1 with
                                  | none => rw [hr1] at hrm; cases hrm
                                  | some p1 =>
                                      rcases p1 with ⟨nodes1', ttOrig, ttArgs⟩
                                      rw [hr1] at hrm; dsimp only at hrm
                                      cases hl1 : lookupLiveOptBlock fcert ttOrig with
                                      | none => rw [hl1] at hrm; cases hrm
                                      | some _ =>
                                          rw [hl1] at hrm; dsimp only at hrm
                                          cases hr2 : resolveEdgeHops orig origF fcert nodes1' base ea' ph2 with
                                          | none => rw [hr2] at hrm; cases hrm
                                          | some p2 =>
                                              rcases p2 with ⟨nEnd, dOrig, dArgs⟩
                                              rw [hr2] at hrm; dsimp only at hrm
                                              cases hl2 : lookupLiveOptBlock fcert dOrig with
                                              | none => rw [hl2] at hrm; cases hrm
                                              | some dOpt =>
                                                  rcases resolveEdgeHops_enter_nonLive hOrigB hNonLive hr2 hl2 with
                                                    ⟨rest, nodes', nextT, nextArgs, hph, hsym, hrest⟩
                                                  exact ⟨nodes1', ttOrig, ttArgs, rest, nodes', nextT, nextArgs,
                                                    nEnd, dOrig, dArgs, dOpt, rfl, hph, hsym, hrest, hl2⟩
                          | surviving _ | deadBlock => cases hCS
                      | live ob h1 h2 =>
                          simp only [validateOptBlockRule, hOrigB] at hRuleOk
                          simp only [classifyBlockBrIfRule] at hcl
                          cases hopb : optF.blocks[ob]? with
                          | none => rw [hopb] at hcl; cases hcl
                          | some optB =>
                              rw [hopb] at hcl
                              by_cases hOptBr : isBrIfTerm optB.term = true
                              · simp only [hOptBr, ↓reduceIte] at hcl; cases hcl
                                exact ⟨h1, h2, optB, hrl, hopb, hOptBr, hRuleOk⟩
                              · have hOptBrF : isBrIfTerm optB.term = false := Bool.eq_false_iff.mpr hOptBr
                                simp only [hOptBrF, Bool.false_eq_true, ↓reduceIte] at hcl
                                cases hcc : classifyOrigBrIfCond orig origF origB with
                                | none => rw [hcc] at hcl; cases hcl
                                | some co =>
                                    rw [hcc] at hcl
                                    cases co with
                                    | constantFolded taken =>
                                        cases hcl
                                        have hCS := classifyOrigBrIfCond_sound hRel.valOrig hof hOrigB hTerm hcc
                                        exact ⟨hCS, Or.inr ⟨ob, h1, h2, optB, hrl, hopb, hOptBrF⟩⟩
                                    | surviving _ | sameTargetFolded | jumpThreaded | deadBlock =>
                                        cases hcl
                                        apply Or.inl
                                        rcases validateOptLiveBlock_unpack hopb hRuleOk with
                                          ⟨n2, origEff, origTerm, n2a, mappedT, optNodes, optEff, optTerm,
                                            hOrigSym, hrm, hOptSym, hEffEq, hTermEq⟩
                                        subst hEffEq; subst hTermEq
                                        unfold classifyOrigBrIfCond at hcc
                                        rw [hTerm] at hcc; dsimp only at hcc
                                        cases hbp : bindBlockSymParams origF [] origB.params 0
                                            (List.replicate origF.valueTypes.length 0)
                                            (List.replicate origF.valueTypes.length false) with
                                        | none => rw [hbp] at hcc; cases hcc
                                        | some s1 =>
                                            rcases s1 with ⟨nodes1, vm1, vd1⟩
                                            rw [hbp] at hcc; dsimp only at hcc
                                            cases hsi : symExecInstrs orig nodes1 origB.instrs vm1 vd1 [] with
                                            | none => rw [hsi] at hcc; cases hcc
                                            | some s2 =>
                                                rcases s2 with ⟨nodes2, vm2, vd2, effs⟩
                                                rw [hsi] at hcc; dsimp only at hcc
                                                cases hvm : vm2[cond]? with
                                                | none => simp only [hvm] at hcc; cases hcc
                                                | some sc =>
                                                    cases hvd : vd2[cond]? with
                                                    | none => simp only [hvm, hvd] at hcc; cases hcc
                                                    | some bc =>
                                                        cases bc with
                                                        | false => simp only [hvm, hvd] at hcc; cases hcc
                                                        | true =>
                                                            cases hmta : mapSymIds vm2 vd2 ta with
                                                            | none => simp only [hvm, hvd, hmta] at hcc; cases hcc
                                                            | some sta =>
                                                                cases hmea : mapSymIds vm2 vd2 ea with
                                                                | none => simp only [hvm, hvd, hmta, hmea] at hcc; cases hcc
                                                                | some sea =>
                                                                    simp only [hvm, hvd, hmta, hmea] at hcc
                                                                    cases hgc : arenaGetConst nodes2 sc with
                                                                    | some p =>
                                                                        rcases p with ⟨_, cv⟩
                                                                        simp only [hgc] at hcc; cases hcc
                                                                    | none =>
                                                                        simp only [symExecBlock, hbp, symExecBlockBody, hsi, hTerm, hvm, hvd, hmta, hmea, hgc] at hOrigSym
                                                                        by_cases hSame : (tt == et && sta == sea) = true
                                                                        · simp only [hSame, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOrigSym
                                                                          rcases hOrigSym with ⟨rfl, rfl, rfl⟩
                                                                          simp only [Bool.and_eq_true, beq_iff_eq] at hSame
                                                                          rcases hSame with ⟨hTtEq, hStaEq⟩
                                                                          simp only [remapOrigTerm] at hrm
                                                                          split at hrm
                                                                          · cases hrm
                                                                          · cases hr1 : resolveEdgeHops orig origF fcert nodes2 tt sta h1 with
                                                                            | none => rw [hr1] at hrm; cases hrm
                                                                            | some p1 =>
                                                                                rcases p1 with ⟨nodes1a, ttOrig, ttArgs⟩
                                                                                rw [hr1] at hrm; dsimp only at hrm
                                                                                cases hl1 : lookupLiveOptBlock fcert ttOrig with
                                                                                | none => rw [hl1] at hrm; cases hrm
                                                                                | some destOpt =>
                                                                                    rw [hl1] at hrm
                                                                                    simp only [Option.some.injEq, Prod.mk.injEq] at hrm
                                                                                    rcases hrm with ⟨rfl, rfl⟩
                                                                                    exact ⟨ob, h1, h2, optB, nodes1, vm1, vd1, nodes2, vm2, vd2,
                                                                                      effs, sc, sta, sea, nodes1a, ttOrig, ttArgs, nodes1a, destOpt, optNodes,
                                                                                      hrl, hopb, hOptBrF, rfl, hsi, hvm, hvd, hmta, hmea,
                                                                                      hr1, hl1, Or.inl ⟨hTtEq, hStaEq, rfl⟩, hOptSym⟩
                                                                        · have hSameF : (tt == et && sta == sea) = false := Bool.eq_false_iff.mpr hSame
                                                                          simp only [hSameF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOrigSym
                                                                          rcases hOrigSym with ⟨rfl, rfl, rfl⟩
                                                                          simp only [remapOrigTerm] at hrm
                                                                          cases hr1 : resolveEdgeHops orig origF fcert nodes2 tt sta h1 with
                                                                          | none => rw [hr1] at hrm; cases hrm
                                                                          | some p1 =>
                                                                              rcases p1 with ⟨nodes1a, ttOrig, ttArgs⟩
                                                                              rw [hr1] at hrm; dsimp only at hrm
                                                                              cases hl1 : lookupLiveOptBlock fcert ttOrig with
                                                                              | none => rw [hl1] at hrm; cases hrm
                                                                              | some ttOpt =>
                                                                                  rw [hl1] at hrm; dsimp only at hrm
                                                                                  cases hr2 : resolveEdgeHops orig origF fcert nodes1a et sea h2 with
                                                                                  | none => rw [hr2] at hrm; cases hrm
                                                                                  | some p2 =>
                                                                                      rcases p2 with ⟨nodes2a, etOrig, etArgs⟩
                                                                                      rw [hr2] at hrm; dsimp only at hrm
                                                                                      cases hl2 : lookupLiveOptBlock fcert etOrig with
                                                                                      | none => rw [hl2] at hrm; cases hrm
                                                                                      | some etOpt =>
                                                                                          rw [hl2] at hrm; dsimp only at hrm
                                                                                          by_cases hEqEdge : (ttOpt == etOpt && ttArgs == etArgs) = true
                                                                                          · simp only [hEqEdge, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrm
                                                                                            rcases hrm with ⟨rfl, rfl⟩
                                                                                            simp only [Bool.and_eq_true, beq_iff_eq] at hEqEdge
                                                                                            rcases hEqEdge with ⟨hOptEq, hArgsEq⟩
                                                                                            subst hOptEq
                                                                                            exact ⟨ob, h1, h2, optB, nodes1, vm1, vd1, nodes2, vm2, vd2,
                                                                                              effs, sc, sta, sea, nodes1a, ttOrig, ttArgs, nodes2a, ttOpt, optNodes,
                                                                                              hrl, hopb, hOptBrF, rfl, hsi, hvm, hvd, hmta, hmea,
                                                                                              hr1, hl1, Or.inr ⟨etOrig, etArgs, hr2, hl2, hArgsEq.symm⟩, hOptSym⟩
                                                                                          · have hEqEdgeF : (ttOpt == etOpt && ttArgs == etArgs) = false :=
                                                                                              Bool.eq_false_iff.mpr hEqEdge
                                                                                            simp only [hEqEdgeF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrm
                                                                                            rcases hrm with ⟨rfl, rfl⟩
                                                                                            exact absurd hOptSym (fun hS => symExecBlock_nonBrIf_ne_brIf hOptBrF hS)
                    refine ⟨?_, ?_, ?_⟩
                    · intro p hp
                      simp at hp
                      rcases hp with rfl | hpt
                      · exact ⟨rfl, Nat.le_refl _, hHeadSound⟩
                      · rcases hTSound p hpt with ⟨hfi, hge, hsnd⟩
                        exact ⟨hfi, by omega, hsnd⟩
                    · intro i j p1 p2 hij hi hj
                      cases i with
                      | zero =>
                          cases j with
                          | zero => omega
                          | succ j' =>
                              simp at hi; subst hi
                              have hjMem : p2 ∈ tail := List.mem_of_getElem? hj
                              rcases hTSound p2 hjMem with ⟨_, hge, _⟩
                              dsimp only; omega
                      | succ i' =>
                          cases j with
                          | zero => omega
                          | succ j' => exact hTOrd i' j' p1 p2 (by omega) hi hj
                    · intro k b hk hbrb
                      cases k with
                      | zero =>
                          simp at hk; subst hk
                          exact ⟨outcome, by simp⟩
                      | succ k' =>
                          rcases hTComp k' b hk hbrb with ⟨out', hmem'⟩
                          exact ⟨out', by simp only [List.mem_cons]; exact Or.inr (by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hmem')⟩
      · have hbrF : isBrIfTerm origB.term = false := Bool.eq_false_iff.mpr hbr
        simp only [hbrF, Bool.not_false, ↓reduceIte] at h
        rcases ih (base + 1) out hGetRest h with ⟨hTSound, hTOrd, hTComp⟩
        refine ⟨fun p hp => by rcases hTSound p hp with ⟨hfi, hge, hsnd⟩; exact ⟨hfi, by omega, hsnd⟩,
          hTOrd, ?_⟩
        intro k b hk hbrb
        cases k with
        | zero => simp at hk; subst hk; rw [hbrF] at hbrb; cases hbrb
        | succ k' =>
            rcases hTComp k' b hk hbrb with ⟨out', hmem'⟩
            exact ⟨out', by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hmem'⟩

private theorem extractIrBranchesFuncsAux_spec {orig opt : ModuleV2} {cert : OptCert}
    (hVal : validateIrOpt orig opt cert = true)
    (hRel : ValidOptRel orig opt cert) :
    ∀ (base : Nat) (fs : List FunctionV2) (out : List IrBranchProvenance),
      (∀ (k : Nat) (f : FunctionV2), fs[k]? = some f → orig.functions[base + k]? = some f) →
      extractIrBranchesFuncsAux orig opt cert base fs = some out →
      (∀ p ∈ out, base ≤ p.funcIdx ∧ IrBranchOutcomeSound orig opt cert p.funcIdx p.origBlock p.outcome) ∧
      (∀ (i j : Nat) (p1 p2 : IrBranchProvenance), i < j → out[i]? = some p1 → out[j]? = some p2 →
        p1.funcIdx < p2.funcIdx ∨ (p1.funcIdx = p2.funcIdx ∧ p1.origBlock < p2.origBlock)) ∧
      (∀ (k : Nat) (f : FunctionV2) (bi : Nat) (b : BlockV2), fs[k]? = some f → f.blocks[bi]? = some b → isBrIfTerm b.term = true →
        ∃ outcome, { funcIdx := base + k, origBlock := bi, outcome } ∈ out) := by
  intro base fs
  induction fs generalizing base with
  | nil =>
      intro out _ h
      simp [extractIrBranchesFuncsAux] at h; subst h
      exact ⟨fun _ hp => (by cases hp), fun _ _ _ _ _ hi => (by cases hi), fun _ _ _ _ hk => (by cases hk)⟩
  | cons origF rest ih =>
      intro out hGet h
      simp only [extractIrBranchesFuncsAux] at h
      cases hopf : opt.functions[base]? with
      | none => simp only [hopf] at h; cases h
      | some optF =>
          cases hcf : cert.funcs[base]? with
          | none => simp only [hopf, hcf] at h; cases h
          | some fcert =>
              simp only [hopf, hcf] at h
              cases hhd : extractIrBranchesBlocksAux orig origF optF fcert base 0 origF.blocks with
              | none => rw [hhd] at h; cases h
              | some head =>
                  rw [hhd] at h
                  cases htl : extractIrBranchesFuncsAux orig opt cert (base + 1) rest with
                  | none => rw [htl] at h; cases h
                  | some tail =>
                      rw [htl] at h; cases h
                      have hOrigF : orig.functions[base]? = some origF := by simpa using hGet 0 origF rfl
                      have hGetRest : ∀ k f, rest[k]? = some f → orig.functions[(base + 1) + k]? = some f := by
                        intro k f hk; simpa [Nat.add_assoc, Nat.add_comm 1 k] using hGet (k + 1) f hk
                      rcases extractIrBranchesBlocksAux_spec hVal hRel hOrigF hopf hcf 0 origF.blocks head
                        (fun k b hk => by simpa using hk) hhd with ⟨hHSound, hHOrd, hHComp⟩
                      rcases ih (base + 1) tail hGetRest htl with ⟨hTSound, hTOrd, hTComp⟩
                      refine ⟨?_, ?_, ?_⟩
                      · intro p hp
                        simp only [List.mem_append] at hp
                        rcases hp with hph | hpt
                        · rcases hHSound p hph with ⟨hfi, _, hsnd⟩
                          exact ⟨by omega, by rw [hfi]; exact hsnd⟩
                        · rcases hTSound p hpt with ⟨hge, hsnd⟩
                          exact ⟨by omega, hsnd⟩
                      · intro i j p1 p2 hij hi hj
                        by_cases hiH : i < head.length
                        · rw [List.getElem?_append_left hiH] at hi
                          by_cases hjH : j < head.length
                          · rw [List.getElem?_append_left hjH] at hj
                            have hp1 := hHSound p1 (List.mem_of_getElem? hi)
                            have hp2 := hHSound p2 (List.mem_of_getElem? hj)
                            exact Or.inr ⟨by rw [hp1.1, hp2.1], hHOrd i j p1 p2 hij hi hj⟩
                          · rw [List.getElem?_append_right (Nat.le_of_not_lt hjH)] at hj
                            have hp1 := hHSound p1 (List.mem_of_getElem? hi)
                            have hp2 := hTSound p2 (List.mem_of_getElem? hj)
                            exact Or.inl (by omega)
                        · rw [List.getElem?_append_right (Nat.le_of_not_lt hiH)] at hi
                          rw [List.getElem?_append_right (by omega)] at hj
                          exact hTOrd (i - head.length) (j - head.length) p1 p2 (by omega) hi hj
                      · intro k f bi b hk hb hbr
                        cases k with
                        | zero =>
                            simp at hk; subst hk
                            rcases hHComp bi b hb hbr with ⟨out', hmem'⟩
                            exact ⟨out', List.mem_append_left tail (by simpa using hmem')⟩
                        | succ k' =>
                            rcases hTComp k' f bi b hk hb hbr with ⟨out', hmem'⟩
                            exact ⟨out', List.mem_append_right head (by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hmem')⟩

/-- **Target-Independent Gate 1 Branch Provenance Theorem
    (`extractIrBranchProvenance_sound_and_complete`)**:
    Whenever `extractIrBranchProvenance orig opt cert = some prov`:
    1. `validateIrOpt orig opt cert = true`;
    2. **Soundness:** every entry `p ∈ prov` refers to a genuine `TermV2.brIf` in `orig` and
       satisfies `IrBranchOutcomeSound` (live surviving branch in `opt`, proved constant-folded
       outcome, proved same-target fold, jump-threaded trampoline, or proved unreachable dead block);
    3. **Completeness:** every `TermV2.brIf` in every function and block of `orig` appears in `prov`;
    4. **Strict ordering & uniqueness:** entries are strictly ordered by `(funcIdx, origBlock)`. -/
theorem extractIrBranchProvenance_sound_and_complete (orig opt : ModuleV2) (cert : OptCert)
    {prov : List IrBranchProvenance}
    (hProv : extractIrBranchProvenance orig opt cert = some prov) :
    validateIrOpt orig opt cert = true ∧
    (∀ p ∈ prov, IrBranchOutcomeSound orig opt cert p.funcIdx p.origBlock p.outcome) ∧
    (∀ (fi : Nat) (f : FunctionV2) (bi : Nat) (b : BlockV2), orig.functions[fi]? = some f → f.blocks[bi]? = some b → isBrIfTerm b.term = true →
      ∃ outcome, { funcIdx := fi, origBlock := bi, outcome } ∈ prov) ∧
    (∀ (i j : Nat) (p1 p2 : IrBranchProvenance), i < j → prov[i]? = some p1 → prov[j]? = some p2 →
      p1.funcIdx < p2.funcIdx ∨ (p1.funcIdx = p2.funcIdx ∧ p1.origBlock < p2.origBlock)) := by
  unfold extractIrBranchProvenance at hProv
  cases hv : validateIrOpt orig opt cert with
  | false => simp [hv] at hProv
  | true =>
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hProv
      have hRel := validOptRel_of_validateIrOpt hv
      rcases extractIrBranchesFuncsAux_spec hv hRel 0 orig.functions prov
        (fun k f hk => by simpa using hk) hProv with ⟨hSound, hOrd, hComp⟩
      exact ⟨rfl, fun p hp => (hSound p hp).2, fun fi f bi b hf hb hbr => by
        rcases hComp fi f bi b hf hb hbr with ⟨out', hm⟩
        exact ⟨out', by simpa using hm⟩, hOrd⟩

end Magnetite.Proofs.V2OptValidator
