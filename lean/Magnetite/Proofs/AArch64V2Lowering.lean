import Magnetite.MiniIRv2.Spec
import Magnetite.AArch64.Syntax
import Magnetite.AArch64.Semantics
import Magnetite.AArch64.V2ValidatorSpec

/-!
# Gate 2 Lowering & IR-Block Simulation Soundness (`AArch64V2Lowering`)

Proves:
1. Pure `UInt64` / `UInt32` / `Nat.testBit` identities, `maskVal`, `sextToU64`, `evalBinOpV2`,
   `evalCastV2`, and `memLoadLE`/`memStoreLE` invariants;
2. Symbolic 64-bit arena well-formedness, monotonicity, `ArenaExtends`, and `mkOp64_spec`;
3. Exact lowering soundness (`lowerBinOpSymA64_spec`, `lowerCastSymA64_spec`, `irLowerLoadA64_spec`)
   across all 18 `BinOpV2`, 4 `CastOp`, 4 `MemWidth`, and 8 `IntTy` types;
4. `ExecA64MachEffects` / `ExecA64MachEffectsTrap` connecting `MiniIR v2` block evaluation
   (`evalV2Core`) directly to `lowerIrBlockSymA64`'s `A64MachEffect` sequence, return value,
   jump/branch edge args, branch condition, and `TermV2.trap` (`lowerIrBlockSymA64_sim_ok`,
   `lowerIrBlockSymA64_sim_trapped`).

Zero `sorry`, zero `bv_decide`, zero `native_decide`, standard Lean axioms only.
-/

namespace Magnetite.Proofs.AArch64V2Lowering

open Magnetite.MiniIRv2
open Magnetite.AArch64
open Magnetite.AArch64.Semantics
open Magnetite.AArch64.V2ValidatorSpec

/-! ## 1. Pure `UInt64` / `UInt32` / `Nat.testBit` Helpers -/

theorem u64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u64_toNat_lt (a : UInt64) : a.toNat < 2 ^ 64 := a.toBitVec.isLt
theorem u32_toNat_lt (a : UInt32) : a.toNat < 2 ^ 32 := a.toBitVec.isLt

theorem u64_eq_of_testBit {a b : UInt64}
    (h : ∀ i, i < 64 → a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  apply u64_eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · exact h i hi
  · have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u64_toNat_lt a) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u64_toNat_lt b) hpow)]

theorem u32_eq_of_testBit {a b : UInt32}
    (h : ∀ i, i < 32 → a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  apply u32_eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · exact h i hi
  · have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u32_toNat_lt a) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u32_toNat_lt b) hpow)]

theorem u64_tb_and (a b : UInt64) (i : Nat) :
    (a &&& b).toNat.testBit i = (a.toNat.testBit i && b.toNat.testBit i) := by
  change (a.toNat &&& b.toNat).testBit i = _; exact Nat.testBit_and a.toNat b.toNat i

theorem u64_tb_or (a b : UInt64) (i : Nat) :
    (a ||| b).toNat.testBit i = (a.toNat.testBit i || b.toNat.testBit i) := by
  change (a.toNat ||| b.toNat).testBit i = _; exact Nat.testBit_or a.toNat b.toNat i

theorem u64_tb_xor (a b : UInt64) (i : Nat) :
    (a ^^^ b).toNat.testBit i = xor (a.toNat.testBit i) (b.toNat.testBit i) := by
  change (a.toNat ^^^ b.toNat).testBit i = _; exact Nat.testBit_xor a.toNat b.toNat i

theorem u64_tb_shl (a s : UInt64) (hs : s.toNat < 64) {i : Nat} (hi : i < 64) :
    (a <<< s).toNat.testBit i = (decide (s.toNat ≤ i) && a.toNat.testBit (i - s.toNat)) := by
  have hmod : s.toBitVec.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hs
  have heq : (a <<< s).toNat = (a.toNat <<< s.toNat) % 2 ^ 64 := by
    change (a.toBitVec <<< (s.toBitVec.toNat % 64)).toNat = _
    rw [hmod]; simp [BitVec.toNat_shiftLeft]
  rw [heq, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft]

theorem u64_tb_shr (a s : UInt64) (hs : s.toNat < 64) (i : Nat) :
    (a >>> s).toNat.testBit i = a.toNat.testBit (i + s.toNat) := by
  have hmod : s.toBitVec.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hs
  have heq : (a >>> s).toNat = a.toNat >>> s.toNat := by
    change (a.toBitVec >>> (s.toBitVec.toNat % 64)).toNat = a.toNat >>> s.toNat
    rw [hmod]; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [heq, Nat.testBit_shiftRight, Nat.add_comm]

theorem u32_tb_and (a b : UInt32) (i : Nat) :
    (a &&& b).toNat.testBit i = (a.toNat.testBit i && b.toNat.testBit i) := by
  change (a.toNat &&& b.toNat).testBit i = _; exact Nat.testBit_and a.toNat b.toNat i

theorem u32_tb_or (a b : UInt32) (i : Nat) :
    (a ||| b).toNat.testBit i = (a.toNat.testBit i || b.toNat.testBit i) := by
  change (a.toNat ||| b.toNat).testBit i = _; exact Nat.testBit_or a.toNat b.toNat i

theorem u32_tb_xor (a b : UInt32) (i : Nat) :
    (a ^^^ b).toNat.testBit i = xor (a.toNat.testBit i) (b.toNat.testBit i) := by
  change (a.toNat ^^^ b.toNat).testBit i = _; exact Nat.testBit_xor a.toNat b.toNat i

theorem u32_tb_shl (a s : UInt32) (hs : s.toNat < 32) {i : Nat} (hi : i < 32) :
    (a <<< s).toNat.testBit i = (decide (s.toNat ≤ i) && a.toNat.testBit (i - s.toNat)) := by
  have hmod : s.toBitVec.toNat % 32 = s.toNat := Nat.mod_eq_of_lt hs
  have heq : (a <<< s).toNat = (a.toNat <<< s.toNat) % 2 ^ 32 := by
    change (a.toBitVec <<< (s.toBitVec.toNat % 32)).toNat = _
    rw [hmod]; simp [BitVec.toNat_shiftLeft]
  rw [heq, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft]

theorem u32_tb_shr (a s : UInt32) (hs : s.toNat < 32) (i : Nat) :
    (a >>> s).toNat.testBit i = a.toNat.testBit (i + s.toNat) := by
  have hmod : s.toBitVec.toNat % 32 = s.toNat := Nat.mod_eq_of_lt hs
  have heq : (a >>> s).toNat = a.toNat >>> s.toNat := by
    change (a.toBitVec >>> (s.toBitVec.toNat % 32)).toNat = a.toNat >>> s.toNat
    rw [hmod]; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [heq, Nat.testBit_shiftRight, Nat.add_comm]

theorem u64_toUInt32_toNat (x : UInt64) : x.toUInt32.toNat = x.toNat % 2 ^ 32 := by
  change (x.toBitVec.setWidth 32).toNat = x.toBitVec.toNat % 2 ^ 32
  simp [BitVec.toNat_setWidth]

theorem u64_toUInt32_tb (x : UInt64) (i : Nat) :
    x.toUInt32.toNat.testBit i = (decide (i < 32) && x.toNat.testBit i) := by
  rw [u64_toUInt32_toNat, Nat.testBit_mod_two_pow]

theorem u32_toUInt64_toNat (x : UInt32) : x.toUInt64.toNat = x.toNat := by
  have hx := u32_toNat_lt x
  change (x.toBitVec.setWidth 64).toNat = x.toBitVec.toNat
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]

theorem u64_toUInt32_toUInt64 (x : UInt64) : x.toUInt32.toUInt64 = x &&& 0xFFFFFFFF := by
  apply u64_eq_of_toNat_eq
  rw [u32_toUInt64_toNat, u64_toUInt32_toNat]
  change x.toNat % 2 ^ 32 = x.toNat &&& (2 ^ 32 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem u64_toUInt32_of_lt (x : UInt64) (hx : x.toNat < 2 ^ 32) : x.toUInt32.toNat = x.toNat := by
  rw [u64_toUInt32_toNat, Nat.mod_eq_of_lt hx]

theorem u64_toUInt32_toUInt64_of_lt (x : UInt64) (hx : x.toNat < 2 ^ 32) :
    x.toUInt32.toUInt64 = x := by
  apply u64_eq_of_toNat_eq; rw [u32_toUInt64_toNat, u64_toUInt32_of_lt x hx]

theorem tb_IntTy_mask (ty : IntTy) (i : Nat) :
    ty.mask.toNat.testBit i = decide (i < ty.bitWidth) := by
  cases ty
  · change Nat.testBit (2 ^ 8 - 1) i = decide (i < 8); exact Nat.testBit_two_pow_sub_one 8 i
  · change Nat.testBit (2 ^ 8 - 1) i = decide (i < 8); exact Nat.testBit_two_pow_sub_one 8 i
  · change Nat.testBit (2 ^ 16 - 1) i = decide (i < 16); exact Nat.testBit_two_pow_sub_one 16 i
  · change Nat.testBit (2 ^ 16 - 1) i = decide (i < 16); exact Nat.testBit_two_pow_sub_one 16 i
  · change Nat.testBit (2 ^ 32 - 1) i = decide (i < 32); exact Nat.testBit_two_pow_sub_one 32 i
  · change Nat.testBit (2 ^ 32 - 1) i = decide (i < 32); exact Nat.testBit_two_pow_sub_one 32 i
  · change Nat.testBit (2 ^ 64 - 1) i = decide (i < 64); exact Nat.testBit_two_pow_sub_one 64 i
  · change Nat.testBit (2 ^ 64 - 1) i = decide (i < 64); exact Nat.testBit_two_pow_sub_one 64 i

theorem tb_IntTy_signBit (ty : IntTy) (i : Nat) :
    ty.signBit.toNat.testBit i = decide (i = ty.bitWidth - 1) := by
  cases ty
  · change Nat.testBit (2 ^ 7) i = decide (i = 7); rw [Nat.testBit_two_pow]; simp [eq_comm]
  · change Nat.testBit (2 ^ 7) i = decide (i = 7); rw [Nat.testBit_two_pow]; simp [eq_comm]
  · change Nat.testBit (2 ^ 15) i = decide (i = 15); rw [Nat.testBit_two_pow]; simp [eq_comm]
  · change Nat.testBit (2 ^ 15) i = decide (i = 15); rw [Nat.testBit_two_pow]; simp [eq_comm]
  · change Nat.testBit (2 ^ 31) i = decide (i = 31); rw [Nat.testBit_two_pow]; simp [eq_comm]
  · change Nat.testBit (2 ^ 31) i = decide (i = 31); rw [Nat.testBit_two_pow]; simp [eq_comm]
  · change Nat.testBit (2 ^ 63) i = decide (i = 63); rw [Nat.testBit_two_pow]; simp [eq_comm]
  · change Nat.testBit (2 ^ 63) i = decide (i = 63); rw [Nat.testBit_two_pow]; simp [eq_comm]

theorem maskVal_tb (ty : IntTy) (v : UInt64) (i : Nat) :
    (maskVal ty v).toNat.testBit i = (v.toNat.testBit i && decide (i < ty.bitWidth)) := by
  simp only [maskVal, u64_tb_and, tb_IntTy_mask]

theorem maskVal_lt (ty : IntTy) (v : UInt64) : (maskVal ty v).toNat < 2 ^ ty.bitWidth := by
  have hmod : (maskVal ty v).toNat = v.toNat % 2 ^ ty.bitWidth := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [maskVal_tb, Nat.testBit_mod_two_pow, Bool.and_comm]
  rw [hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem maskVal_idemp (ty : IntTy) (v : UInt64) : maskVal ty (maskVal ty v) = maskVal ty v := by
  apply u64_eq_of_testBit; intro i _
  simp only [maskVal_tb, Bool.and_assoc, Bool.and_self]

theorem maskVal_u64_id (ty : IntTy) (h64 : ty.is64 = true) (v : UInt64) : maskVal ty v = v := by
  apply u64_eq_of_testBit; intro i hi
  have hbw : ty.bitWidth = 64 := by cases ty <;> simp [IntTy.is64] at h64 <;> rfl
  simp [maskVal_tb, hbw, hi]

theorem maskVal_of_is64_false_lt (ty : IntTy) (v : UInt64) (h : ty.is64 = false) :
    (maskVal ty v).toNat < 2 ^ 32 := by
  have hlt := maskVal_lt ty v
  cases ty <;> simp [IntTy.is64] at h <;> simp [IntTy.bitWidth] at hlt <;> omega

theorem maskVal_maskVal_le (ty1 ty2 : IntTy) (v : UInt64) (h : ty1.bitWidth ≤ ty2.bitWidth) :
    maskVal ty2 (maskVal ty1 v) = maskVal ty1 v := by
  apply u64_eq_of_testBit; intro i _
  simp only [maskVal_tb, Bool.and_assoc]
  by_cases h1 : i < ty1.bitWidth
  · rw [decide_eq_true h1, decide_eq_true (Nat.lt_of_lt_of_le h1 h), Bool.and_true]
  · rw [decide_eq_false h1, Bool.false_and]

theorem maskVal_maskVal_ge (ty1 ty2 : IntTy) (v : UInt64) (h : ty2.bitWidth ≤ ty1.bitWidth) :
    maskVal ty2 (maskVal ty1 v) = maskVal ty2 v := by
  apply u64_eq_of_testBit; intro i _
  simp only [maskVal_tb, Bool.and_assoc]
  by_cases h2 : i < ty2.bitWidth
  · rw [decide_eq_true h2, decide_eq_true (Nat.lt_of_lt_of_le h2 h), Bool.true_and]
  · rw [decide_eq_false h2, Bool.and_false]

theorem maskVal_eq_of_width_eq {ty1 ty2 : IntTy} (h : ty1.bitWidth = ty2.bitWidth) (v : UInt64) :
    maskVal ty1 v = maskVal ty2 v := by
  apply u64_eq_of_testBit; intro i _; simp only [maskVal_tb, h]

theorem maskVal_eq_self_of_u32 (ty : IntTy) (v : UInt64) (h : ty = .u32 ∨ ty = .i32) :
    maskVal ty v = v &&& 0xFFFFFFFF := by
  rcases h with rfl | rfl <;> rfl

theorem u64_and_mask_tb_not (ty : IntTy) {i : Nat} (hi : i < 64) :
    (~~~ty.mask).toNat.testBit i = decide (ty.bitWidth ≤ i) := by
  have h1 : (~~~ty.mask).toNat.testBit i = !ty.mask.toNat.testBit i := by
    change (BitVec.not ty.mask.toBitVec).getLsbD i = !ty.mask.toBitVec.getLsbD i
    simp [hi]
  rw [h1, tb_IntTy_mask]
  by_cases h : i < ty.bitWidth
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

theorem u64_and_signBit_bne_zero (ty : IntTy) (v : UInt64) :
    ((maskVal ty v &&& ty.signBit) != 0) = v.toNat.testBit (ty.bitWidth - 1) := by
  have hbw : ty.bitWidth - 1 < ty.bitWidth := by cases ty <;> decide
  have hbw64 : ty.bitWidth - 1 < 64 := by cases ty <;> decide
  cases hb : v.toNat.testBit (ty.bitWidth - 1)
  · have hz : maskVal ty v &&& ty.signBit = 0 := by
      apply u64_eq_of_testBit; intro i _
      rw [u64_tb_and, maskVal_tb, tb_IntTy_signBit]
      by_cases he : i = ty.bitWidth - 1
      · subst he; simp [hb]
      · simp [he]
    rw [hz]; rfl
  · have hne : maskVal ty v &&& ty.signBit ≠ 0 := fun hz => by
      have h1 := congrArg (fun x => x.toNat.testBit (ty.bitWidth - 1)) hz
      rw [u64_tb_and, maskVal_tb, tb_IntTy_signBit, hb, decide_eq_true hbw] at h1
      simp at h1
    exact bne_iff_ne.mpr hne

theorem sextToU64_tb (ty : IntTy) (v : UInt64) {i : Nat} (hi : i < 64) :
    (sextToU64 ty v).toNat.testBit i =
      if i < ty.bitWidth then v.toNat.testBit i else v.toNat.testBit (ty.bitWidth - 1) := by
  unfold sextToU64
  dsimp only
  have hsig : ((v &&& ty.mask) &&& ty.signBit != 0) = v.toNat.testBit (ty.bitWidth - 1) :=
    u64_and_signBit_bne_zero ty v
  rw [hsig]
  cases hb : v.toNat.testBit (ty.bitWidth - 1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change (maskVal ty v).toNat.testBit i = _
    rw [maskVal_tb]
    by_cases h : i < ty.bitWidth <;> simp [h]
  · simp only [↓reduceIte, u64_tb_or, u64_tb_and, tb_IntTy_mask, u64_and_mask_tb_not ty hi]
    by_cases h : i < ty.bitWidth
    · simp [h, show ¬(ty.bitWidth ≤ i) by omega]
    · simp [h, show ty.bitWidth ≤ i by omega]

theorem sextToU64_maskVal (ty : IntTy) (v : UInt64) :
    sextToU64 ty (maskVal ty v) = sextToU64 ty v := by
  apply u64_eq_of_testBit; intro i hi
  rw [sextToU64_tb ty _ hi, sextToU64_tb ty _ hi]
  by_cases h : i < ty.bitWidth
  · simp [h, maskVal_tb]
  · have hlt : ty.bitWidth - 1 < ty.bitWidth := by cases ty <;> decide
    simp [h, maskVal_tb, hlt]

theorem sextToU64_eq_of_width_eq {ty1 ty2 : IntTy} (h : ty1.bitWidth = ty2.bitWidth) (v : UInt64) :
    sextToU64 ty1 v = sextToU64 ty2 v := by
  apply u64_eq_of_testBit; intro i hi
  rw [sextToU64_tb ty1 v hi, sextToU64_tb ty2 v hi, h]

theorem maskVal_sextToU64 (ty : IntTy) (v : UInt64) :
    maskVal ty (sextToU64 ty v) = maskVal ty v := by
  apply u64_eq_of_testBit; intro i hi
  rw [maskVal_tb, sextToU64_tb ty v hi, maskVal_tb]
  by_cases h : i < ty.bitWidth <;> simp [h]

theorem evalBinOpV2_canonical (op : BinOpV2) (opTy : IntTy) (a b : UInt64) :
    maskVal (op.resultTy opTy) (evalBinOpV2 op opTy a b) = evalBinOpV2 op opTy a b := by
  have hcb : ∀ p : Bool, maskVal .u32 (if p then 1 else 0) = (if p then 1 else 0) := by
    intro p; cases p <;> decide
  cases op with
  | add | sub | shl | shrU =>
      exact maskVal_idemp opTy _
  | and =>
      change maskVal opTy (maskVal opTy a &&& maskVal opTy b) = maskVal opTy a &&& maskVal opTy b
      apply u64_eq_of_testBit; intro i _; rw [maskVal_tb]
      by_cases hb : i < opTy.bitWidth
      · rw [decide_eq_true hb, Bool.and_true]
      · rw [decide_eq_false hb, Bool.and_false, u64_tb_and, maskVal_tb, decide_eq_false hb, Bool.and_false, Bool.false_and]
  | or =>
      change maskVal opTy (maskVal opTy a ||| maskVal opTy b) = maskVal opTy a ||| maskVal opTy b
      apply u64_eq_of_testBit; intro i _; rw [maskVal_tb]
      by_cases hb : i < opTy.bitWidth
      · rw [decide_eq_true hb, Bool.and_true]
      · rw [decide_eq_false hb, Bool.and_false, u64_tb_or, maskVal_tb, maskVal_tb, decide_eq_false hb, Bool.and_false, Bool.and_false, Bool.false_or]
  | xor =>
      change maskVal opTy (maskVal opTy a ^^^ maskVal opTy b) = maskVal opTy a ^^^ maskVal opTy b
      apply u64_eq_of_testBit; intro i _; rw [maskVal_tb]
      by_cases hb : i < opTy.bitWidth
      · rw [decide_eq_true hb, Bool.and_true]
      · rw [decide_eq_false hb, Bool.and_false, u64_tb_xor, maskVal_tb, maskVal_tb, decide_eq_false hb, Bool.and_false, Bool.and_false, Bool.xor_self]
  | shrS =>
      change maskVal opTy (shrSVal opTy (maskVal opTy a) (maskVal opTy b)) = shrSVal opTy (maskVal opTy a) (maskVal opTy b)
      unfold shrSVal; dsimp only
      split
      · exact maskVal_idemp opTy _
      · split <;> exact maskVal_idemp opTy _
  | eq | ne | ltS | leS | gtS | geS =>
      simp only [BinOpV2.resultTy, BinOpV2.isComparison, evalBinOpV2]
      exact hcb _
  | ltU | leU | gtU | geU =>
      have h1 : ∀ t : IntTy, maskVal t 1 = 1 := by intro t; cases t <;> decide
      have h0 : ∀ t : IntTy, maskVal t 0 = 0 := by intro t; cases t <;> decide
      have hite : ∀ (t : IntTy) (p : Prop) [Decidable p], maskVal t (if p then 1 else 0) = if p then 1 else 0 :=
        fun t p _ => by by_cases hp : p <;> simp only [hp, ↓reduceIte, h1, h0]
      simp only [BinOpV2.resultTy, BinOpV2.isComparison, evalBinOpV2]
      exact hite _ _

theorem evalCastV2_canonical (op : CastOp) (srcTy dstTy : IntTy) (v : UInt64) :
    maskVal dstTy (evalCastV2 op srcTy dstTy v) = evalCastV2 op srcTy dstTy v := by
  cases op <;> simp [evalCastV2, maskVal_idemp]

theorem u64_add_maskVal (ty : IntTy) (a b : UInt64) :
    maskVal ty (maskVal ty a + maskVal ty b) = maskVal ty (a + b) := by
  have hmod : ∀ x : UInt64, (maskVal ty x).toNat = x.toNat % 2 ^ ty.bitWidth := fun x => by
    apply Nat.eq_of_testBit_eq; intro i; rw [maskVal_tb, Nat.testBit_mod_two_pow, Bool.and_comm]
  have hdvd : 2 ^ ty.bitWidth ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by cases ty <;> decide)
  apply u64_eq_of_toNat_eq
  rw [hmod, hmod]
  change ((maskVal ty a).toNat + (maskVal ty b).toNat) % 2 ^ 64 % 2 ^ ty.bitWidth =
         (a.toNat + b.toNat) % 2 ^ 64 % 2 ^ ty.bitWidth
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, hmod a, hmod b, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

theorem u64_sub_maskVal (ty : IntTy) (a b : UInt64) :
    maskVal ty (maskVal ty a - maskVal ty b) = maskVal ty (a - b) := by
  have hmod : ∀ x : UInt64, (maskVal ty x).toNat = x.toNat % 2 ^ ty.bitWidth := fun x => by
    apply Nat.eq_of_testBit_eq; intro i; rw [maskVal_tb, Nat.testBit_mod_two_pow, Bool.and_comm]
  have hdvd : 2 ^ ty.bitWidth ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by cases ty <;> decide)
  have hsub : ∀ x y : UInt64, (x - y).toNat = (x.toNat + (2 ^ 64 - y.toNat)) % 2 ^ 64 := fun x y => by
    change (x.toBitVec - y.toBitVec).toNat = _
    rw [BitVec.toNat_sub]
    have hy : y.toNat < 2 ^ 64 := u64_toNat_lt y
    have hx : x.toNat < 2 ^ 64 := u64_toNat_lt x
    change (2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 = (x.toNat + (2 ^ 64 - y.toNat)) % 2 ^ 64
    rw [Nat.add_comm]
  apply u64_eq_of_toNat_eq
  rw [hmod, hmod, hsub, hsub, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd]
  have hpos : 0 < 2 ^ ty.bitWidth := Nat.two_pow_pos _
  have hy1 : (maskVal ty b).toNat < 2 ^ 64 := u64_toNat_lt _
  have hy2 : b.toNat < 2 ^ 64 := u64_toNat_lt _
  have hcongr : (maskVal ty b).toNat % 2 ^ ty.bitWidth = b.toNat % 2 ^ ty.bitWidth := by
    rw [hmod b, Nat.mod_mod]
  obtain ⟨k, hk⟩ := hdvd
  have hneg : (2 ^ 64 - (maskVal ty b).toNat) % 2 ^ ty.bitWidth = (2 ^ 64 - b.toNat) % 2 ^ ty.bitWidth := by
    have hm1 := Nat.mod_lt (2 ^ 64 - (maskVal ty b).toNat) hpos
    have hm2 := Nat.mod_lt (2 ^ 64 - b.toNat) hpos
    have hm3 := Nat.mod_lt b.toNat hpos
    have hq1 : (2 ^ 64 - (maskVal ty b).toNat) + (maskVal ty b).toNat = 2 ^ 64 := Nat.sub_add_cancel (Nat.le_of_lt hy1)
    have hq2 : (2 ^ 64 - b.toNat) + b.toNat = 2 ^ 64 := Nat.sub_add_cancel (Nat.le_of_lt hy2)
    have hsum1 : ((2 ^ 64 - (maskVal ty b).toNat) % 2 ^ ty.bitWidth + b.toNat % 2 ^ ty.bitWidth) % 2 ^ ty.bitWidth = 0 := by
      rw [← hcongr, ← Nat.add_mod, hq1, hk, Nat.mul_mod_right]
    have hsum2 : ((2 ^ 64 - b.toNat) % 2 ^ ty.bitWidth + b.toNat % 2 ^ ty.bitWidth) % 2 ^ ty.bitWidth = 0 := by
      rw [← Nat.add_mod, hq2, hk, Nat.mul_mod_right]
    have hzero : ∀ (x y : Nat), x < 2 ^ ty.bitWidth → y < 2 ^ ty.bitWidth →
        (x + y) % 2 ^ ty.bitWidth = 0 → x = if y = 0 then 0 else 2 ^ ty.bitWidth - y := by
      intro x y hx hy hs
      by_cases hz : y = 0
      · subst hz; rw [ite_eq_left rfl]; rwa [Nat.add_zero, Nat.mod_eq_of_lt hx] at hs
      · rw [ite_eq_right hz]
        by_cases hlt : x + y < 2 ^ ty.bitWidth
        · rw [Nat.mod_eq_of_lt hlt] at hs; omega
        · have : (x + y) % 2 ^ ty.bitWidth = x + y - 2 ^ ty.bitWidth := by
            have hlt' : x + y - 2 ^ ty.bitWidth < 2 ^ ty.bitWidth := by omega
            calc (x + y) % 2 ^ ty.bitWidth
                = ((x + y - 2 ^ ty.bitWidth) + 2 ^ ty.bitWidth) % 2 ^ ty.bitWidth := by congr 1; omega
              _ = (x + y - 2 ^ ty.bitWidth) % 2 ^ ty.bitWidth := Nat.add_mod_right _ _
              _ = x + y - 2 ^ ty.bitWidth := Nat.mod_eq_of_lt hlt'
          rw [this] at hs; omega
    rw [hzero _ _ hm1 hm3 hsum1, hzero _ _ hm2 hm3 hsum2]
  rw [Nat.add_mod, hmod a, Nat.mod_mod, hneg, ← Nat.add_mod]

theorem memStoreLE_length {mem mem' : List UInt8} {addr : UInt32} {w : MemWidth} {val : UInt64}
    (h : memStoreLE mem addr w val = .ok mem') : mem'.length = mem.length := by
  unfold memStoreLE at h; dsimp only at h
  split at h; · cases h
  split at h; · cases h
  have hmem := (Except.ok.inj h).symm
  have hgo_len : ∀ (n i : Nat) (m : List UInt8), w.bytes - i ≤ n →
      (memStoreLE.go val w.bytes addr.toNat i m).length = m.length := by
    intro n
    induction n with
    | zero =>
        intro i m hle
        unfold memStoreLE.go; rw [ite_eq_right (by omega)]
    | succ k ih =>
        intro i m hle
        unfold memStoreLE.go
        by_cases hi : i < w.bytes
        · rw [ite_eq_left hi, ih (i + 1) _ (by omega), List.length_set]
        · rw [ite_eq_right hi]
  rw [hmem]; exact hgo_len w.bytes 0 mem (by omega)

theorem memLoadLE_raw_masked {mem : List UInt8} {addr : UInt32} {w : MemWidth} {raw : UInt64}
    (h : memLoadLE mem addr w = .ok raw) : maskVal w.asIntTy raw = raw := by
  unfold memLoadLE at h; dsimp only at h
  split at h; · cases h
  split at h; · cases h
  have hraw := (Except.ok.inj h).symm
  have hbyte : ∀ (i : Nat), i < 8 → ∀ j, 8 ≤ j →
      ((mem.getD (addr.toNat + i) 0).toUInt64).toNat.testBit j = false := fun i _ j hj => by
    have hlt8 : (mem.getD (addr.toNat + i) 0).toUInt64.toNat < 2 ^ 8 := by
      change (mem.getD (addr.toNat + i) 0).toNat < 256
      exact (mem.getD (addr.toNat + i) 0).toBitVec.isLt
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt8 (Nat.pow_le_pow_right (by decide : 0 < 2) hj))
  cases w with
  | dword => exact maskVal_u64_id .u64 rfl raw
  | byte =>
      apply u64_eq_of_testBit; intro j hj
      rw [maskVal_tb, hraw]; simp only [MemWidth.bytes, MemWidth.asIntTy, IntTy.bitWidth]
      by_cases h8 : j < 8
      · simp [h8]
      · simp [h8]
        unfold memLoadLE.go; rw [ite_eq_left (by decide : 0 < 1)]
        unfold memLoadLE.go; rw [ite_eq_right (by decide : ¬(1 < 1))]
        rw [u64_tb_or, show (0 : UInt64).toNat.testBit j = false from Nat.zero_testBit j,
            Bool.false_or, u64_tb_shl _ _ (by decide : (UInt64.ofNat (0 * 8)).toNat < 64) hj,
            show (UInt64.ofNat (0 * 8)).toNat = 0 from rfl, Nat.sub_zero, hbyte 0 (by decide) j (by omega)]
        simp
  | half =>
      apply u64_eq_of_testBit; intro j hj
      rw [maskVal_tb, hraw]; simp only [MemWidth.bytes, MemWidth.asIntTy, IntTy.bitWidth]
      by_cases h16 : j < 16
      · simp [h16]
      · simp [h16]
        unfold memLoadLE.go; rw [ite_eq_left (by decide : 0 < 2)]
        unfold memLoadLE.go; rw [ite_eq_left (by decide : 1 < 2)]
        unfold memLoadLE.go; rw [ite_eq_right (by decide : ¬(2 < 2))]
        rw [u64_tb_or, u64_tb_or, show (0 : UInt64).toNat.testBit j = false from Nat.zero_testBit j,
            Bool.false_or,
            u64_tb_shl _ _ (by decide : (UInt64.ofNat (0 * 8)).toNat < 64) hj,
            u64_tb_shl _ _ (by decide : (UInt64.ofNat (1 * 8)).toNat < 64) hj]
        rw [show (UInt64.ofNat (0 * 8)).toNat = 0 from rfl, show (UInt64.ofNat (1 * 8)).toNat = 8 from rfl]
        rw [decide_eq_true (by omega : 0 ≤ j), decide_eq_true (by omega : 8 ≤ j),
            Bool.true_and, Bool.true_and, Nat.sub_zero,
            hbyte 0 (by decide) j (by omega), hbyte 1 (by decide) (j - 8) (by omega), Bool.false_or]
  | word =>
      apply u64_eq_of_testBit; intro j hj
      rw [maskVal_tb, hraw]; simp only [MemWidth.bytes, MemWidth.asIntTy, IntTy.bitWidth]
      by_cases h32 : j < 32
      · simp [h32]
      · simp [h32]
        unfold memLoadLE.go; rw [ite_eq_left (by decide : 0 < 4)]
        unfold memLoadLE.go; rw [ite_eq_left (by decide : 1 < 4)]
        unfold memLoadLE.go; rw [ite_eq_left (by decide : 2 < 4)]
        unfold memLoadLE.go; rw [ite_eq_left (by decide : 3 < 4)]
        unfold memLoadLE.go; rw [ite_eq_right (by decide : ¬(4 < 4))]
        rw [u64_tb_or, u64_tb_or, u64_tb_or, u64_tb_or,
            show (0 : UInt64).toNat.testBit j = false from Nat.zero_testBit j, Bool.false_or,
            u64_tb_shl _ _ (by decide : (UInt64.ofNat (0 * 8)).toNat < 64) hj,
            u64_tb_shl _ _ (by decide : (UInt64.ofNat (1 * 8)).toNat < 64) hj,
            u64_tb_shl _ _ (by decide : (UInt64.ofNat (2 * 8)).toNat < 64) hj,
            u64_tb_shl _ _ (by decide : (UInt64.ofNat (3 * 8)).toNat < 64) hj]
        rw [show (UInt64.ofNat (0 * 8)).toNat = 0 from rfl, show (UInt64.ofNat (1 * 8)).toNat = 8 from rfl,
            show (UInt64.ofNat (2 * 8)).toNat = 16 from rfl, show (UInt64.ofNat (3 * 8)).toNat = 24 from rfl]
        rw [decide_eq_true (by omega : 0 ≤ j), decide_eq_true (by omega : 8 ≤ j),
            decide_eq_true (by omega : 16 ≤ j), decide_eq_true (by omega : 24 ≤ j),
            Bool.true_and, Bool.true_and, Bool.true_and, Bool.true_and, Nat.sub_zero,
            hbyte 0 (by decide) j (by omega), hbyte 1 (by decide) (j - 8) (by omega),
            hbyte 2 (by decide) (j - 16) (by omega), hbyte 3 (by decide) (j - 24) (by omega),
            Bool.false_or, Bool.false_or, Bool.false_or]

/-! ## 2. Symbolic 64-bit Arena Well-Formedness & Evaluation -/

structure Sym64Env where
  params  : List UInt64
  effs    : List UInt64
  memBase : UInt64

def evalSym64Fuel (env : Sym64Env) (nodes : List Sym64) : Nat → Nat → Option UInt64
  | 0, _ => none
  | fuel + 1, id =>
      match nodes[id]? with
      | none => none
      | some (.const v) => some v
      | some (.param i) => env.params[i]?
      | some (.eff i) => env.effs[i]?
      | some .memBase => some env.memBase
      | some (.op op l r) =>
          match evalSym64Fuel env nodes fuel l, evalSym64Fuel env nodes fuel r with
          | some a, some b => some (evalA64Alu op a b)
          | _, _ => none

def Sym64Wf (nodes : List Sym64) : Prop :=
  ∀ i (hi : i < nodes.length),
    match nodes[i] with
    | .op _ l r => l < i ∧ r < i
    | _ => True

def evalSym64 (env : Sym64Env) (nodes : List Sym64) (id : Nat) : Option UInt64 :=
  evalSym64Fuel env nodes (id + 1) id

def ArenaExtends (n1 n2 : List Sym64) : Prop :=
  n1.length ≤ n2.length ∧ ∀ i, i < n1.length → n2[i]? = n1[i]?

theorem ArenaExtends.refl (n : List Sym64) : ArenaExtends n n :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem ArenaExtends.trans {n1 n2 n3 : List Sym64}
    (h12 : ArenaExtends n1 n2) (h23 : ArenaExtends n2 n3) : ArenaExtends n1 n3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun i hi => by
    rw [h23.2 i (Nat.lt_of_lt_of_le hi h12.1), h12.2 i hi]⟩

theorem lt_length_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length :=
  Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at h; cases h

theorem evalSym64Fuel_mono (env : Sym64Env) (nodes : List Sym64) (hwf : Sym64Wf nodes) :
    ∀ f1 f2 id v, f1 ≤ f2 → evalSym64Fuel env nodes f1 id = some v →
      evalSym64Fuel env nodes f2 id = some v
  | 0, _, _, _, _, h => by simp [evalSym64Fuel] at h
  | f1 + 1, f2, id, v, hle, h => by
      cases f2 with
      | zero => omega
      | succ f2' =>
          simp only [evalSym64Fuel] at h ⊢
          cases hn : nodes[id]? with
          | none => simp [hn] at h
          | some node =>
              simp only [hn] at h ⊢
              cases node with
              | const _ | param _ | eff _ | memBase => exact h
              | op op l r =>
                  cases hl : evalSym64Fuel env nodes f1 l with
                  | none => simp [hl] at h
                  | some lv =>
                      cases hr : evalSym64Fuel env nodes f1 r with
                      | none => simp [hl, hr] at h
                      | some rv =>
                          simp [hl, hr] at h
                          have h1 := evalSym64Fuel_mono env nodes hwf f1 f2' l lv (by omega) hl
                          have h2 := evalSym64Fuel_mono env nodes hwf f1 f2' r rv (by omega) hr
                          simp only [h1, h2]
                          exact congrArg some h

theorem evalSym64Fuel_ext (env : Sym64Env) {n1 n2 : List Sym64} (hext : ArenaExtends n1 n2) :
    ∀ fuel id v, evalSym64Fuel env n1 fuel id = some v → evalSym64Fuel env n2 fuel id = some v
  | 0, _, _, h => by simp [evalSym64Fuel] at h
  | fuel + 1, id, v, h => by
      simp only [evalSym64Fuel] at h ⊢
      cases hn : n1[id]? with
      | none => simp [hn] at h
      | some node =>
          have hlt := lt_length_of_getElem?_some hn
          rw [hext.2 id hlt, hn]
          simp only [hn] at h
          cases node with
          | const _ | param _ | eff _ | memBase => exact h
          | op op l r =>
              cases hl : evalSym64Fuel env n1 fuel l with
              | none => simp [hl] at h
              | some lv =>
                  cases hr : evalSym64Fuel env n1 fuel r with
                  | none => simp [hl, hr] at h
                  | some rv =>
                      simp [hl, hr] at h
                      have h1 := evalSym64Fuel_ext env hext fuel l lv hl
                      have h2 := evalSym64Fuel_ext env hext fuel r rv hr
                      simp only [h1, h2]
                      exact congrArg some h

theorem evalSym64_ext (env : Sym64Env) {n1 n2 : List Sym64} (hext : ArenaExtends n1 n2)
    {id : Nat} {v : UInt64} (h : evalSym64 env n1 id = some v) :
    evalSym64 env n2 id = some v :=
  evalSym64Fuel_ext env hext (id + 1) id v h

theorem evalSym64_lt (env : Sym64Env) {nodes : List Sym64} {id : Nat} {v : UInt64}
    (h : evalSym64 env nodes id = some v) : id < nodes.length := by
  simp only [evalSym64, evalSym64Fuel] at h
  cases hn : nodes[id]? with
  | none => simp [hn] at h
  | some _ => exact lt_length_of_getElem?_some hn

theorem evalSym64_const_eq (env : Sym64Env) {nodes : List Sym64} {id : Nat} {c : UInt64}
    (h : nodes[id]? = some (.const c)) : evalSym64 env nodes id = some c := by
  simp [evalSym64, evalSym64Fuel, h]

theorem evalSym64_param_eq (env : Sym64Env) {nodes : List Sym64} {id i : Nat}
    (h : nodes[id]? = some (.param i)) : evalSym64 env nodes id = env.params[i]? := by
  simp [evalSym64, evalSym64Fuel, h]

theorem evalSym64_eff_eq (env : Sym64Env) {nodes : List Sym64} {id i : Nat}
    (h : nodes[id]? = some (.eff i)) : evalSym64 env nodes id = env.effs[i]? := by
  simp [evalSym64, evalSym64Fuel, h]

theorem evalSym64_memBase_eq (env : Sym64Env) {nodes : List Sym64} {id : Nat}
    (h : nodes[id]? = some .memBase) : evalSym64 env nodes id = some env.memBase := by
  simp [evalSym64, evalSym64Fuel, h]

theorem evalSym64_eff_append (env : Sym64Env) (nodes : List Sym64) (extra : List UInt64)
    {id : Nat} {v : UInt64} (h : evalSym64 env nodes id = some v) :
    evalSym64 { env with effs := env.effs ++ extra } nodes id = some v := by
  have go : ∀ fuel id v, evalSym64Fuel env nodes fuel id = some v →
      evalSym64Fuel { env with effs := env.effs ++ extra } nodes fuel id = some v := by
    intro fuel
    induction fuel with
    | zero => intro _ _ h; simp [evalSym64Fuel] at h
    | succ f ih =>
        intro id v h
        simp only [evalSym64Fuel] at h ⊢
        cases hn : nodes[id]? with
        | none => simp [hn] at h
        | some node =>
            simp only [hn] at h ⊢
            cases node with
            | const _ | param _ | memBase => exact h
            | eff i =>
                have hlt := lt_length_of_getElem?_some h
                simp only [List.getElem?_append_left hlt]
                exact h
            | op op l r =>
                cases hl : evalSym64Fuel env nodes f l with
                | none => simp [hl] at h
                | some lv =>
                    cases hr : evalSym64Fuel env nodes f r with
                    | none => simp [hl, hr] at h
                    | some rv =>
                        simp [hl, hr] at h
                        have h1 := ih l lv hl
                        have h2 := ih r rv hr
                        simp only [h1, h2]; exact congrArg some h
  exact go (id + 1) id v h

theorem evalSym64_op_eq (env : Sym64Env) {nodes : List Sym64} (hwf : Sym64Wf nodes)
    {id l r : Nat} {op : A64AluOp} {lv rv : UInt64}
    (h : nodes[id]? = some (.op op l r))
    (hl : evalSym64 env nodes l = some lv) (hr : evalSym64 env nodes r = some rv) :
    evalSym64 env nodes id = some (evalA64Alu op lv rv) := by
  have hlt := lt_length_of_getElem?_some h
  have hw := hwf id hlt
  have hne : nodes[id] = .op op l r := by
    rw [List.getElem?_eq_getElem hlt] at h; exact Option.some.inj h
  rw [hne] at hw
  simp only [evalSym64, evalSym64Fuel, h]
  rw [evalSym64Fuel_mono env nodes hwf (l + 1) id l lv (by omega) hl,
      evalSym64Fuel_mono env nodes hwf (r + 1) id r rv (by omega) hr]

theorem evalSym64_op_inv (env : Sym64Env) {nodes : List Sym64} (hwf : Sym64Wf nodes)
    {id l r : Nat} {op : A64AluOp} {v : UInt64}
    (hnode : nodes[id]? = some (.op op l r))
    (heval : evalSym64 env nodes id = some v) :
    ∃ lv rv, evalSym64 env nodes l = some lv ∧ evalSym64 env nodes r = some rv ∧
      v = evalA64Alu op lv rv := by
  have hlt := lt_length_of_getElem?_some hnode
  have hw := hwf id hlt
  have hne : nodes[id] = .op op l r := by
    rw [List.getElem?_eq_getElem hlt] at hnode; exact Option.some.inj hnode
  rw [hne] at hw
  simp only [evalSym64, evalSym64Fuel, hnode] at heval
  cases hl : evalSym64Fuel env nodes id l with
  | none => simp [hl] at heval
  | some lv =>
      cases hr : evalSym64Fuel env nodes id r with
      | none => simp [hl, hr] at heval
      | some rv =>
          simp [hl, hr] at heval
          exact ⟨lv, rv,
            evalSym64Fuel_fuel_eq env nodes hwf l id lv (by omega) hl,
            evalSym64Fuel_fuel_eq env nodes hwf r id rv (by omega) hr,
            heval.symm⟩
where
  evalSym64Fuel_fuel_eq (env : Sym64Env) (nodes : List Sym64) (hwf : Sym64Wf nodes) :
      ∀ id fuel v, id + 1 ≤ fuel → evalSym64Fuel env nodes fuel id = some v →
        evalSym64Fuel env nodes (id + 1) id = some v
    | _, 0, _, hle, _ => by omega
    | id, fuel + 1, v, _, h => by
        simp only [evalSym64Fuel] at h ⊢
        cases hn : nodes[id]? with
        | none => simp [hn] at h
        | some node =>
            simp only [hn] at h ⊢
            cases node with
            | const _ | param _ | eff _ | memBase => exact h
            | op op l r =>
                have hlt := lt_length_of_getElem?_some hn
                have hw := hwf id hlt
                have hne : nodes[id] = .op op l r := by
                  rw [List.getElem?_eq_getElem hlt] at hn; exact Option.some.inj hn
                rw [hne] at hw
                cases hl : evalSym64Fuel env nodes fuel l with
                | none => simp [hl] at h
                | some lv =>
                    cases hr : evalSym64Fuel env nodes fuel r with
                    | none => simp [hl, hr] at h
                    | some rv =>
                        simp [hl, hr] at h
                        have h1 := evalSym64Fuel_mono env nodes hwf (l + 1) id l lv (by omega)
                              (evalSym64Fuel_fuel_eq env nodes hwf l fuel lv (by omega) hl)
                        have h2 := evalSym64Fuel_mono env nodes hwf (r + 1) id r rv (by omega)
                              (evalSym64Fuel_fuel_eq env nodes hwf r fuel rv (by omega) hr)
                        simp only [h1, h2]
                        exact congrArg some h

private theorem findSym64Aux_some (target : Sym64) :
    ∀ (xs : List Sym64) (base idx : Nat), findSym64Aux target xs base = some idx →
      idx ≥ base ∧ idx - base < xs.length ∧ xs[idx - base]? = some target
  | [], _, _, h => by simp [findSym64Aux] at h
  | x :: xs, base, idx, h => by
      simp only [findSym64Aux] at h
      by_cases hx : (x == target) = true
      · simp only [hx, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨Nat.le_refl _, by simp, by simp [beq_iff_eq.mp hx]⟩
      · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
        have ⟨hge, hlt, heq⟩ := findSym64Aux_some target xs (base + 1) idx h
        refine ⟨by omega, by simp; omega, ?_⟩
        rw [show idx - base = (idx - (base + 1)) + 1 by omega]; simpa using heq

theorem intern64_spec (nodes : List Sym64) (node : Sym64) (hwf : Sym64Wf nodes)
    (hnodeWf : match node with | .op _ l r => l < nodes.length ∧ r < nodes.length | _ => True) :
    let res := intern64 nodes node
    ArenaExtends nodes res.1 ∧ Sym64Wf res.1 ∧ res.2 < res.1.length ∧ res.1[res.2]? = some node := by
  dsimp only [intern64]
  cases hf : findSym64 nodes node with
  | some idx =>
      have ⟨_, hlt, heq⟩ := findSym64Aux_some node nodes 0 idx hf
      simp only [Nat.sub_zero] at hlt heq
      exact ⟨ArenaExtends.refl nodes, hwf, hlt, heq⟩
  | none =>
      have hext : ArenaExtends nodes (nodes ++ [node]) :=
        ⟨by simp, fun i hi => by rw [List.getElem?_append_left hi]⟩
      have hwf' : Sym64Wf (nodes ++ [node]) := by
        intro i hi
        by_cases hlt : i < nodes.length
        · rw [List.getElem_append_left hlt]; exact hwf i hlt
        · have heq : i = nodes.length := by simp at hi; omega
          subst heq
          have : (nodes ++ [node])[nodes.length] = node := by simp
          rw [this]; exact hnodeWf
      exact ⟨hext, hwf', by simp, by simp⟩

theorem c64_spec (env : Sym64Env) (nodes : List Sym64) (c : UInt64) (hwf : Sym64Wf nodes) :
    let res := c64 nodes c
    ArenaExtends nodes res.1 ∧ Sym64Wf res.1 ∧ evalSym64 env res.1 res.2 = some c := by
  obtain ⟨hext, hwf', _, hget⟩ := intern64_spec nodes (.const c) hwf trivial
  exact ⟨hext, hwf', evalSym64_const_eq env hget⟩

private theorem u64_and_all_ones (v : UInt64) : v &&& 0xFFFFFFFFFFFFFFFF = v := by
  apply u64_eq_of_testBit; intro i hi
  rw [u64_tb_and, show (0xFFFFFFFFFFFFFFFF : UInt64).toNat.testBit i = true by
    change (2 ^ 64 - 1).testBit i = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi]
  exact Bool.and_true _

private theorem u64_all_ones_and (v : UInt64) : (0xFFFFFFFFFFFFFFFF : UInt64) &&& v = v := by
  apply u64_eq_of_testBit; intro i hi
  rw [u64_tb_and, show (0xFFFFFFFFFFFFFFFF : UInt64).toNat.testBit i = true by
    change (2 ^ 64 - 1).testBit i = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi]
  exact Bool.true_and _

private theorem u64_xor_self (v : UInt64) : v ^^^ v = 0 := by
  apply u64_eq_of_testBit; intro i _; rw [u64_tb_xor, Bool.xor_self]; exact (Nat.zero_testBit i).symm

private theorem u64_or_self (v : UInt64) : v ||| v = v := by
  apply u64_eq_of_testBit; intro i _; rw [u64_tb_or, Bool.or_self]

private theorem u64_and_self (v : UInt64) : v &&& v = v := by
  apply u64_eq_of_testBit; intro i _; rw [u64_tb_and, Bool.and_self]

private theorem u64_or_zero (v : UInt64) : v ||| 0 = v := by
  apply u64_eq_of_testBit; intro i _
  rw [u64_tb_or, show (0 : UInt64).toNat.testBit i = false from Nat.zero_testBit i, Bool.or_false]

private theorem u64_zero_or (v : UInt64) : 0 ||| v = v := by
  apply u64_eq_of_testBit; intro i _
  rw [u64_tb_or, show (0 : UInt64).toNat.testBit i = false from Nat.zero_testBit i, Bool.false_or]

private theorem u64_and_zero (v : UInt64) : v &&& 0 = 0 := by
  apply u64_eq_of_testBit; intro i _
  rw [u64_tb_and, show (0 : UInt64).toNat.testBit i = false from Nat.zero_testBit i, Bool.and_false]

private theorem u64_zero_and (v : UInt64) : 0 &&& v = 0 := by
  apply u64_eq_of_testBit; intro i _
  rw [u64_tb_and, show (0 : UInt64).toNat.testBit i = false from Nat.zero_testBit i, Bool.false_and]

private theorem u64_xor_zero (v : UInt64) : v ^^^ 0 = v := by
  apply u64_eq_of_testBit; intro i _
  rw [u64_tb_xor, show (0 : UInt64).toNat.testBit i = false from Nat.zero_testBit i, Bool.xor_false]

private theorem u64_zero_xor (v : UInt64) : 0 ^^^ v = v := by
  apply u64_eq_of_testBit; intro i _
  rw [u64_tb_xor, show (0 : UInt64).toNat.testBit i = false from Nat.zero_testBit i, Bool.false_xor]

theorem mkOp64_spec (env : Sym64Env) (nodes : List Sym64) (hwf : Sym64Wf nodes)
    (op : A64AluOp) (lhs rhs : Nat) (lv rv : UInt64)
    (hl : evalSym64 env nodes lhs = some lv) (hr : evalSym64 env nodes rhs = some rv) :
    let res := mkOp64 nodes op lhs rhs
    ArenaExtends nodes res.1 ∧ Sym64Wf res.1 ∧
      evalSym64 env res.1 res.2 = some (evalA64Alu op lv rv) := by
  have hlLt := evalSym64_lt env hl
  have hrLt := evalSym64_lt env hr
  have hconst_of_is : ∀ {id : Nat} {c v : UInt64},
      isConstSym64 nodes[id]? = some c → evalSym64 env nodes id = some v → v = c := by
    intro id c v hi hv
    cases hn : nodes[id]? with
    | none => simp [hn, isConstSym64] at hi
    | some n =>
        simp [hn, isConstSym64] at hi
        cases n <;> simp at hi; subst hi
        have := evalSym64_const_eq env hn; rw [this] at hv; exact Option.some.inj hv.symm
  have hplain : ArenaExtends nodes (intern64 nodes (.op op lhs rhs)).1 ∧
      Sym64Wf (intern64 nodes (.op op lhs rhs)).1 ∧
      evalSym64 env (intern64 nodes (.op op lhs rhs)).1 (intern64 nodes (.op op lhs rhs)).2 =
        some (evalA64Alu op lv rv) := by
    obtain ⟨hext, hwf', _, hget⟩ := intern64_spec nodes (.op op lhs rhs) hwf ⟨hlLt, hrLt⟩
    exact ⟨hext, hwf', evalSym64_op_eq env hwf' hget (evalSym64_ext env hext hl) (evalSym64_ext env hext hr)⟩
  dsimp only [mkOp64]
  have hbody : ∀ lc rc,
      (∀ c, lc = some c → lv = c) → (∀ c, rc = some c → rv = c) →
      ArenaExtends nodes
        (match op with
        | .or64 =>
            if lc == some 0 then (nodes, rhs)
            else if rc == some 0 then (nodes, lhs)
            else if lhs == rhs then (nodes, lhs)
            else intern64 nodes (.op op lhs rhs)
        | .and64 =>
            if lc == some 0xFFFFFFFFFFFFFFFF then (nodes, rhs)
            else if rc == some 0xFFFFFFFFFFFFFFFF then (nodes, lhs)
            else if lc == some 0 || rc == some 0 then c64 nodes 0
            else if lhs == rhs then (nodes, lhs)
            else intern64 nodes (.op op lhs rhs)
        | .xor64 =>
            if lc == some 0 then (nodes, rhs)
            else if rc == some 0 then (nodes, lhs)
            else if lhs == rhs then c64 nodes 0
            else intern64 nodes (.op op lhs rhs)
        | .add64 =>
            if lc == some 0 then (nodes, rhs)
            else if rc == some 0 then (nodes, lhs)
            else intern64 nodes (.op op lhs rhs)
        | .sub64 =>
            if rc == some 0 then (nodes, lhs)
            else if lhs == rhs then c64 nodes 0
            else intern64 nodes (.op op lhs rhs)
        | _ => intern64 nodes (.op op lhs rhs)).1 ∧
      Sym64Wf
        (match op with
        | .or64 =>
            if lc == some 0 then (nodes, rhs)
            else if rc == some 0 then (nodes, lhs)
            else if lhs == rhs then (nodes, lhs)
            else intern64 nodes (.op op lhs rhs)
        | .and64 =>
            if lc == some 0xFFFFFFFFFFFFFFFF then (nodes, rhs)
            else if rc == some 0xFFFFFFFFFFFFFFFF then (nodes, lhs)
            else if lc == some 0 || rc == some 0 then c64 nodes 0
            else if lhs == rhs then (nodes, lhs)
            else intern64 nodes (.op op lhs rhs)
        | .xor64 =>
            if lc == some 0 then (nodes, rhs)
            else if rc == some 0 then (nodes, lhs)
            else if lhs == rhs then c64 nodes 0
            else intern64 nodes (.op op lhs rhs)
        | .add64 =>
            if lc == some 0 then (nodes, rhs)
            else if rc == some 0 then (nodes, lhs)
            else intern64 nodes (.op op lhs rhs)
        | .sub64 =>
            if rc == some 0 then (nodes, lhs)
            else if lhs == rhs then c64 nodes 0
            else intern64 nodes (.op op lhs rhs)
        | _ => intern64 nodes (.op op lhs rhs)).1 ∧
      evalSym64 env
        (match op with
        | .or64 =>
            if lc == some 0 then (nodes, rhs)
            else if rc == some 0 then (nodes, lhs)
            else if lhs == rhs then (nodes, lhs)
            else intern64 nodes (.op op lhs rhs)
        | .and64 =>
            if lc == some 0xFFFFFFFFFFFFFFFF then (nodes, rhs)
            else if rc == some 0xFFFFFFFFFFFFFFFF then (nodes, lhs)
            else if lc == some 0 || rc == some 0 then c64 nodes 0
            else if lhs == rhs then (nodes, lhs)
            else intern64 nodes (.op op lhs rhs)
        | .xor64 =>
            if lc == some 0 then (nodes, rhs)
            else if rc == some 0 then (nodes, lhs)
            else if lhs == rhs then c64 nodes 0
            else intern64 nodes (.op op lhs rhs)
        | .add64 =>
            if lc == some 0 then (nodes, rhs)
            else if rc == some 0 then (nodes, lhs)
            else intern64 nodes (.op op lhs rhs)
        | .sub64 =>
            if rc == some 0 then (nodes, lhs)
            else if lhs == rhs then c64 nodes 0
            else intern64 nodes (.op op lhs rhs)
        | _ => intern64 nodes (.op op lhs rhs)).1
        (match op with
        | .or64 =>
            if lc == some 0 then (nodes, rhs)
            else if rc == some 0 then (nodes, lhs)
            else if lhs == rhs then (nodes, lhs)
            else intern64 nodes (.op op lhs rhs)
        | .and64 =>
            if lc == some 0xFFFFFFFFFFFFFFFF then (nodes, rhs)
            else if rc == some 0xFFFFFFFFFFFFFFFF then (nodes, lhs)
            else if lc == some 0 || rc == some 0 then c64 nodes 0
            else if lhs == rhs then (nodes, lhs)
            else intern64 nodes (.op op lhs rhs)
        | .xor64 =>
            if lc == some 0 then (nodes, rhs)
            else if rc == some 0 then (nodes, lhs)
            else if lhs == rhs then c64 nodes 0
            else intern64 nodes (.op op lhs rhs)
        | .add64 =>
            if lc == some 0 then (nodes, rhs)
            else if rc == some 0 then (nodes, lhs)
            else intern64 nodes (.op op lhs rhs)
        | .sub64 =>
            if rc == some 0 then (nodes, lhs)
            else if lhs == rhs then c64 nodes 0
            else intern64 nodes (.op op lhs rhs)
        | _ => intern64 nodes (.op op lhs rhs)).2 = some (evalA64Alu op lv rv) := by
    intro lc rc hlc hrc
    cases op with
    | or64 =>
      cases h1 : (lc == some (0 : UInt64))
      · cases h2 : (rc == some (0 : UInt64))
        · cases h3 : (lhs == rhs)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hplain
          · simp only [Bool.false_eq_true, ↓reduceIte]; have := beq_iff_eq.mp h3; subst this; rw [hl] at hr; cases Option.some.inj hr
            exact ⟨ArenaExtends.refl _, hwf, by rw [hl]; congr 1; exact (u64_or_self lv).symm⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]; have := hrc 0 (beq_iff_eq.mp h2); subst this
          exact ⟨ArenaExtends.refl _, hwf, by rw [hl]; congr 1; exact (u64_or_zero lv).symm⟩
      · simp only [↓reduceIte]; have := hlc 0 (beq_iff_eq.mp h1); subst this
        exact ⟨ArenaExtends.refl _, hwf, by rw [hr]; congr 1; exact (u64_zero_or rv).symm⟩
    | and64 =>
      cases h1 : (lc == some (0xFFFFFFFFFFFFFFFF : UInt64))
      · cases h2 : (rc == some (0xFFFFFFFFFFFFFFFF : UInt64))
        · cases h3 : (lc == some (0 : UInt64) || rc == some (0 : UInt64))
          · cases h4 : (lhs == rhs)
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hplain
            · simp only [Bool.false_eq_true, ↓reduceIte]; have := beq_iff_eq.mp h4; subst this; rw [hl] at hr; cases Option.some.inj hr
              exact ⟨ArenaExtends.refl _, hwf, by rw [hl]; congr 1; exact (u64_and_self lv).symm⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rcases Bool.or_eq_true _ _ |>.mp h3 with hl0 | hr0
            · have := hlc 0 (beq_iff_eq.mp hl0); subst this
              have hc := c64_spec env nodes 0 hwf
              exact ⟨hc.1, hc.2.1, by rw [hc.2.2]; congr 1; exact (u64_zero_and rv).symm⟩
            · have := hrc 0 (beq_iff_eq.mp hr0); subst this
              have hc := c64_spec env nodes 0 hwf
              exact ⟨hc.1, hc.2.1, by rw [hc.2.2]; congr 1; exact (u64_and_zero lv).symm⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]; have := hrc _ (beq_iff_eq.mp h2); subst this
          exact ⟨ArenaExtends.refl _, hwf, by rw [hl]; congr 1; exact (u64_and_all_ones lv).symm⟩
      · simp only [↓reduceIte]; have := hlc _ (beq_iff_eq.mp h1); subst this
        exact ⟨ArenaExtends.refl _, hwf, by rw [hr]; congr 1; exact (u64_all_ones_and rv).symm⟩
    | xor64 =>
      cases h1 : (lc == some (0 : UInt64))
      · cases h2 : (rc == some (0 : UInt64))
        · cases h3 : (lhs == rhs)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hplain
          · simp only [Bool.false_eq_true, ↓reduceIte]; have := beq_iff_eq.mp h3; subst this; rw [hl] at hr; cases Option.some.inj hr
            have hc := c64_spec env nodes 0 hwf
            exact ⟨hc.1, hc.2.1, by rw [hc.2.2]; congr 1; exact (u64_xor_self lv).symm⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]; have := hrc 0 (beq_iff_eq.mp h2); subst this
          exact ⟨ArenaExtends.refl _, hwf, by rw [hl]; congr 1; exact (u64_xor_zero lv).symm⟩
      · simp only [↓reduceIte]; have := hlc 0 (beq_iff_eq.mp h1); subst this
        exact ⟨ArenaExtends.refl _, hwf, by rw [hr]; congr 1; exact (u64_zero_xor rv).symm⟩
    | add64 =>
      cases h1 : (lc == some (0 : UInt64))
      · cases h2 : (rc == some (0 : UInt64))
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hplain
        · simp only [Bool.false_eq_true, ↓reduceIte]; have := hrc 0 (beq_iff_eq.mp h2); subst this
          exact ⟨ArenaExtends.refl _, hwf, by rw [hl]; congr 1; exact (UInt64.add_zero lv).symm⟩
      · simp only [↓reduceIte]; have := hlc 0 (beq_iff_eq.mp h1); subst this
        exact ⟨ArenaExtends.refl _, hwf, by rw [hr]; congr 1; exact (UInt64.zero_add rv).symm⟩
    | sub64 =>
      cases h1 : (rc == some (0 : UInt64))
      · cases h2 : (lhs == rhs)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hplain
        · simp only [Bool.false_eq_true, ↓reduceIte]; have := beq_iff_eq.mp h2; subst this; rw [hl] at hr; cases Option.some.inj hr
          have hc := c64_spec env nodes 0 hwf
          exact ⟨hc.1, hc.2.1, by rw [hc.2.2]; congr 1; exact (UInt64.sub_self lv).symm⟩
      · simp only [↓reduceIte]; have := hrc 0 (beq_iff_eq.mp h1); subst this
        exact ⟨ArenaExtends.refl _, hwf, by rw [hl]; congr 1; exact (UInt64.sub_zero lv).symm⟩
    | _ => exact hplain
  cases hlc : isConstSym64 nodes[lhs]? with
  | some a =>
      cases hrc : isConstSym64 nodes[rhs]? with
      | some b =>
          have ha := hconst_of_is hlc hl; subst ha
          have hb := hconst_of_is hrc hr; subst hb
          exact c64_spec env nodes _ hwf
      | none =>
          exact hbody (some a) none (fun c h => by cases Option.some.inj h; exact hconst_of_is hlc hl) (fun _ h => by cases h)
  | none =>
      cases hrc : isConstSym64 nodes[rhs]? with
      | some b =>
          exact hbody none (some b) (fun _ h => by cases h) (fun c h => by cases Option.some.inj h; exact hconst_of_is hrc hr)
      | none =>
          exact hbody none none (fun _ h => by cases h) (fun _ h => by cases h)

/-! ## 3. Exact Lowering Proofs (`lowerBinOpSymA64_spec`, `lowerCastSymA64_spec`, `irLowerLoadA64_spec`) -/

private theorem u32_toUInt64_toUInt32 (x : UInt32) : x.toUInt64.toUInt32 = x := by
  apply u32_eq_of_toNat_eq
  rw [u64_toUInt32_of_lt x.toUInt64 (by rw [u32_toUInt64_toNat]; exact u32_toNat_lt x), u32_toUInt64_toNat]

private theorem sext8To32_eq (a : UInt64) : sext8To32 a = maskVal .u32 (sextToU64 .u8 a) := by
  apply u64_eq_of_testBit; intro i hi
  rw [maskVal_tb, sextToU64_tb .u8 a hi]
  have hs : ((a &&& 0xFF) &&& 0x80 != 0) = a.toNat.testBit 7 := u64_and_signBit_bne_zero .u8 a
  have h32m : (0xFFFFFFFF : UInt64).toNat.testBit i = decide (i < 32) := by
    change (2 ^ 32 - 1).testBit i = _; exact Nat.testBit_two_pow_sub_one 32 i
  have h8m : (0xFF : UInt64).toNat.testBit i = decide (i < 8) := by
    change (2 ^ 8 - 1).testBit i = _; exact Nat.testBit_two_pow_sub_one 8 i
  unfold sext8To32; dsimp only; rw [hs]
  cases hb : a.toNat.testBit 7
  · simp only [Bool.false_eq_true, ↓reduceIte, u64_tb_and, IntTy.bitWidth, h8m]
    by_cases h8 : i < 8
    · simp only [h8, ↓reduceIte, decide_true, Bool.and_true, show i < 32 by omega]
    · simp only [h8, ↓reduceIte, decide_false, Bool.and_false, hb, Bool.false_and]
  · simp only [↓reduceIte, u64_tb_or, u64_tb_and, IntTy.bitWidth, h8m, h32m]
    by_cases h8 : i < 8
    · have hhi : (0xFFFFFF00 : UInt64).toNat.testBit i = false := by
        have : ∀ j, j < 8 → (0xFFFFFF00 : UInt64).toNat.testBit j = false := by decide
        exact this i h8
      simp only [h8, ↓reduceIte, hhi, decide_true, Bool.and_true, Bool.or_false, show i < 32 by omega]
    · by_cases h32 : i < 32
      · have hhi : (0xFFFFFF00 : UInt64).toNat.testBit i = true := by
          have : ∀ j, j < 32 → 8 ≤ j → (0xFFFFFF00 : UInt64).toNat.testBit j = true := by decide
          exact this i h32 (by omega)
        simp only [h8, ↓reduceIte, hhi, h32, decide_true, Bool.and_true, Bool.or_true, hb]
      · simp only [h32, decide_false, Bool.and_false]

private theorem sext16To32_eq (a : UInt64) : sext16To32 a = maskVal .u32 (sextToU64 .u16 a) := by
  apply u64_eq_of_testBit; intro i hi
  rw [maskVal_tb, sextToU64_tb .u16 a hi]
  have hs : ((a &&& 0xFFFF) &&& 0x8000 != 0) = a.toNat.testBit 15 := u64_and_signBit_bne_zero .u16 a
  have h32m : (0xFFFFFFFF : UInt64).toNat.testBit i = decide (i < 32) := by
    change (2 ^ 32 - 1).testBit i = _; exact Nat.testBit_two_pow_sub_one 32 i
  have h16m : (0xFFFF : UInt64).toNat.testBit i = decide (i < 16) := by
    change (2 ^ 16 - 1).testBit i = _; exact Nat.testBit_two_pow_sub_one 16 i
  unfold sext16To32; dsimp only; rw [hs]
  cases hb : a.toNat.testBit 15
  · simp only [Bool.false_eq_true, ↓reduceIte, u64_tb_and, IntTy.bitWidth, h16m]
    by_cases h16 : i < 16
    · simp only [h16, ↓reduceIte, decide_true, Bool.and_true, show i < 32 by omega]
    · simp only [h16, ↓reduceIte, decide_false, Bool.and_false, hb, Bool.false_and]
  · simp only [↓reduceIte, u64_tb_or, u64_tb_and, IntTy.bitWidth, h16m, h32m]
    by_cases h16 : i < 16
    · have hhi : (0xFFFF0000 : UInt64).toNat.testBit i = false := by
        have : ∀ j, j < 16 → (0xFFFF0000 : UInt64).toNat.testBit j = false := by decide
        exact this i h16
      simp only [h16, ↓reduceIte, hhi, decide_true, Bool.and_true, Bool.or_false, show i < 32 by omega]
    · by_cases h32 : i < 32
      · have hhi : (0xFFFF0000 : UInt64).toNat.testBit i = true := by
          have : ∀ j, j < 32 → 16 ≤ j → (0xFFFF0000 : UInt64).toNat.testBit j = true := by decide
          exact this i h32 (by omega)
        simp only [h16, ↓reduceIte, hhi, h32, decide_true, Bool.and_true, Bool.or_true, hb]
      · simp only [h32, decide_false, Bool.and_false]

private theorem sext8To64_eq (a : UInt64) : sext8To64 a = sextToU64 .u8 a := rfl
private theorem sext16To64_eq (a : UInt64) : sext16To64 a = sextToU64 .u16 a := rfl
private theorem sext32To64_eq (a : UInt64) : sext32To64 a = sextToU64 .u32 a := rfl

private theorem u64_tb_sra32_eq (ty : IntTy) (a b : UInt64)
    (hty : ty.is64 = false) (ha : maskVal ty a = a) :
    maskVal ty (sra32 (sextToU64 ty a) (b.toUInt32 &&& ty.shiftMask).toUInt64) = shrSVal ty a b := by
  have hbw32 : ty.bitWidth ≤ 32 := by cases ty <;> simp [IntTy.is64] at hty <;> decide
  have hshNat : (b.toUInt32 &&& ty.shiftMask).toNat < ty.bitWidth := by
    cases ty <;> simp [IntTy.is64] at hty
    · show (b.toUInt32.toNat &&& (2 ^ 3 - 1)) < 8
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    · show (b.toUInt32.toNat &&& (2 ^ 3 - 1)) < 8
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    · show (b.toUInt32.toNat &&& (2 ^ 4 - 1)) < 16
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    · show (b.toUInt32.toNat &&& (2 ^ 4 - 1)) < 16
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    · show (b.toUInt32.toNat &&& (2 ^ 5 - 1)) < 32
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    · show (b.toUInt32.toNat &&& (2 ^ 5 - 1)) < 32
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hshU64 : ((b.toUInt32 &&& ty.shiftMask).toUInt64).toNat = (b.toUInt32 &&& ty.shiftMask).toNat :=
    u32_toUInt64_toNat _
  have hsh32Eq : ((b.toUInt32 &&& ty.shiftMask).toUInt64).toUInt32 &&& 31 = b.toUInt32 &&& ty.shiftMask := by
    apply u32_eq_of_toNat_eq
    have hu : ((b.toUInt32 &&& ty.shiftMask).toUInt64).toUInt32 = b.toUInt32 &&& ty.shiftMask := by
      apply u32_eq_of_toNat_eq; rw [u64_toUInt32_of_lt _ (by omega), hshU64]
    rw [hu]
    change ((b.toUInt32 &&& ty.shiftMask).toNat &&& (2 ^ 5 - 1)) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hmask_sext : maskVal ty ((sextToU64 ty a).toUInt32.toUInt64) = sextToU64 ty a &&& ty.mask := by
    apply u64_eq_of_testBit; intro i hi
    rw [maskVal_tb, u32_toUInt64_toNat, u64_toUInt32_tb, u64_tb_and, tb_IntTy_mask]
    by_cases h : i < ty.bitWidth
    · simp [h, show i < 32 by omega]
    · simp [h]
  have hmask_s : sextToU64 ty a &&& ty.mask = a := by
    change maskVal ty (sextToU64 ty a) = a; rw [maskVal_sextToU64, ha]
  unfold sra32 shrSVal; dsimp only; rw [hsh32Eq]
  by_cases h0 : (b.toUInt32 &&& ty.shiftMask == 0) = true
  · have h0' : ((b.toUInt32 &&& ty.shiftMask).toUInt64 == 0) = true := by
      rw [beq_iff_eq] at h0 ⊢; rw [h0]; rfl
    simp only [h0, h0', ↓reduceIte, hmask_sext]
  · have h0' : ((b.toUInt32 &&& ty.shiftMask).toUInt64 == 0) = false := by
      cases hc : ((b.toUInt32 &&& ty.shiftMask).toUInt64 == 0)
      · rfl
      · exfalso; apply h0; rw [beq_iff_eq] at hc ⊢
        apply u32_eq_of_toNat_eq; have := congrArg UInt64.toNat hc; rwa [hshU64] at this
    have hneg : (((sextToU64 ty a).toUInt32 &&& 0x80000000) != 0) = a.toNat.testBit (ty.bitWidth - 1) := by
      have h31 : (sextToU64 ty a).toUInt32.toNat.testBit 31 = a.toNat.testBit (ty.bitWidth - 1) := by
        rw [u64_toUInt32_tb, decide_eq_true (by omega : 31 < 32), Bool.true_and,
            sextToU64_tb ty a (by omega)]
        by_cases hlt : 31 < ty.bitWidth
        · have : ty.bitWidth = 32 := by omega
          simp [this]
        · simp [hlt]
      cases hb : a.toNat.testBit (ty.bitWidth - 1)
      · have hz : (sextToU64 ty a).toUInt32 &&& 0x80000000 = 0 := by
          apply u32_eq_of_testBit; intro i hi
          rw [u32_tb_and, show (0x80000000 : UInt32).toNat.testBit i = decide (i = 31) by
            change Nat.testBit (2 ^ 31) i = decide (i = 31); rw [Nat.testBit_two_pow]; simp [eq_comm]]
          by_cases he : i = 31
          · subst he; rw [h31, hb]; rfl
          · rw [decide_eq_false he, Bool.and_false]; exact (Nat.zero_testBit i).symm
        rw [hz]; rfl
      · have hne : (sextToU64 ty a).toUInt32 &&& 0x80000000 ≠ 0 := fun hz => by
          have ht := congrArg (fun x => x.toNat.testBit 31) hz
          rw [u32_tb_and, h31, hb, show (0x80000000 : UInt32).toNat.testBit 31 = true by decide] at ht
          simp at ht
        exact bne_iff_ne.mpr hne
    have hneg64 : ((sextToU64 ty a &&& 0x8000000000000000) != 0) = a.toNat.testBit (ty.bitWidth - 1) := by
      have h63 : (sextToU64 ty a).toNat.testBit 63 = a.toNat.testBit (ty.bitWidth - 1) := by
        rw [sextToU64_tb ty a (by omega), ite_eq_right (by omega : ¬(63 < ty.bitWidth))]
      cases hb : a.toNat.testBit (ty.bitWidth - 1)
      · have hz : sextToU64 ty a &&& 0x8000000000000000 = 0 := by
          apply u64_eq_of_testBit; intro i _
          rw [u64_tb_and, show (0x8000000000000000 : UInt64).toNat.testBit i = decide (i = 63) by
            change Nat.testBit (2 ^ 63) i = decide (i = 63); rw [Nat.testBit_two_pow]; simp [eq_comm]]
          by_cases he : i = 63
          · subst he; simp [h63, hb]
          · simp [he]
        rw [hz]; rfl
      · have hne : sextToU64 ty a &&& 0x8000000000000000 ≠ 0 := fun hz => by
          have ht := congrArg (fun x => x.toNat.testBit 63) hz
          rw [u64_tb_and, h63, hb, show (0x8000000000000000 : UInt64).toNat.testBit 63 = true by decide] at ht
          simp at ht
        exact bne_iff_ne.mpr hne
    simp only [h0, h0', hneg, hneg64, Bool.false_eq_true, ↓reduceIte]
    let sh32 := b.toUInt32 &&& ty.shiftMask
    have hshLt32 : sh32.toNat < 32 := by
      change (b.toUInt32 &&& ty.shiftMask).toNat < 32
      exact Nat.lt_of_lt_of_le hshNat hbw32
    have hshPos : 1 ≤ sh32.toNat := by
      have hne : sh32 ≠ 0 := fun hz => h0 (by simp [sh32, hz])
      have : sh32.toNat ≠ 0 := fun hz => hne (u32_eq_of_toNat_eq hz)
      omega
    cases hb : a.toNat.testBit (ty.bitWidth - 1)
    · -- non-negative
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply u64_eq_of_testBit; intro i hi
      rw [maskVal_tb, u32_toUInt64_toNat, u32_tb_shr _ sh32 hshLt32,
          u64_tb_and, tb_IntTy_mask, u64_tb_shr _ sh32.toUInt64 (by rw [hshU64]; omega), hshU64,
          u64_toUInt32_tb]
      by_cases hbw : i < ty.bitWidth
      · by_cases h32 : i + sh32.toNat < 32
        · rw [decide_eq_true hbw, decide_eq_true h32, Bool.and_true, Bool.true_and]
          exact (Bool.and_true _).symm
        · have hge : ¬(i + sh32.toNat < ty.bitWidth) := by omega
          have hf : (sextToU64 ty a).toNat.testBit (i + sh32.toNat) = false := by
            by_cases h64 : i + sh32.toNat < 64
            · rw [sextToU64_tb ty a h64, ite_eq_right hge, hb]
            · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u64_toNat_lt _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ i + sh32.toNat)))
          rw [decide_eq_true hbw, decide_eq_false h32, Bool.and_true, Bool.false_and, hf, Bool.false_and]
      · rw [decide_eq_false hbw, Bool.and_false, Bool.and_false]
    · -- negative
      simp only [↓reduceIte]
      apply u64_eq_of_testBit; intro i hi
      have hshLt64 : sh32.toUInt64.toNat < 64 := by rw [hshU64]; omega
      rw [maskVal_tb, u32_toUInt64_toNat, u32_tb_or, u32_tb_shr _ sh32 hshLt32,
          u64_tb_and, tb_IntTy_mask, u64_tb_or, u64_tb_shr _ sh32.toUInt64 hshLt64, hshU64,
          u64_toUInt32_tb]
      by_cases hbw : i < ty.bitWidth
      · have hi32 : i < 32 := by omega
        have hfill32 : ((0xFFFFFFFF : UInt32) <<< (32 - sh32)).toNat.testBit i =
            decide (32 - sh32.toNat ≤ i) := by
          have hsub : (32 - sh32).toNat = 32 - sh32.toNat := by
            show ((32 : UInt32).toBitVec - sh32.toBitVec).toNat = _
            rw [BitVec.toNat_sub]; show (2 ^ 32 - sh32.toNat + 32) % 2 ^ 32 = _
            have : 2 ^ 32 - sh32.toNat + 32 = 2 ^ 32 + (32 - sh32.toNat) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [u32_tb_shl _ _ (by rw [hsub]; omega) hi32, hsub]
          by_cases h : 32 - sh32.toNat ≤ i
          · rw [decide_eq_true h, Bool.true_and]
            change (2 ^ 32 - 1).testBit _ = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
          · rw [decide_eq_false h, Bool.false_and]
        have hfill64 : ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - sh32.toUInt64)).toNat.testBit i =
            decide (64 - sh32.toNat ≤ i) := by
          have hsub : (64 - sh32.toUInt64).toNat = 64 - sh32.toNat := by
            show ((64 : UInt64).toBitVec - sh32.toUInt64.toBitVec).toNat = _
            rw [BitVec.toNat_sub]; show (2 ^ 64 - sh32.toUInt64.toNat + 64) % 2 ^ 64 = _
            rw [hshU64]
            have : 2 ^ 64 - sh32.toNat + 64 = 2 ^ 64 + (64 - sh32.toNat) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [u64_tb_shl _ _ (by rw [hsub]; omega) hi, hsub]
          by_cases h : 64 - sh32.toNat ≤ i
          · rw [decide_eq_true h, Bool.true_and]
            change (2 ^ 64 - 1).testBit _ = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
          · rw [decide_eq_false h, Bool.false_and]
        rw [hfill32, hfill64, decide_eq_true hbw, Bool.and_true, Bool.and_true]
        by_cases h32 : i + sh32.toNat < 32
        · rw [decide_eq_true h32,
              decide_eq_false (show ¬(32 - sh32.toNat ≤ i) by omega),
              decide_eq_false (show ¬(64 - sh32.toNat ≤ i) by omega),
              Bool.true_and, Bool.or_false]
        · have hge : ¬(i + sh32.toNat < ty.bitWidth) := by omega
          have h64 : i + sh32.toNat < 64 := by omega
          have ht : (sextToU64 ty a).toNat.testBit (i + sh32.toNat) = true := by
            rw [sextToU64_tb ty a h64, ite_eq_right hge, hb]
          rw [decide_eq_false h32, Bool.false_and,
              decide_eq_true (show 32 - sh32.toNat ≤ i by omega),
              Bool.or_true, ht, Bool.true_or]
      · rw [decide_eq_false hbw, Bool.and_false, Bool.and_false]

private theorem u64_tb_sra64_eq (a b : UInt64) : sra64 a b = shrSVal .u64 a b := by
  unfold sra64 shrSVal
  have hm : ∀ x : UInt64, x &&& IntTy.u64.mask = x := fun x => u64_and_all_ones x
  have hsext : sextToU64 .u64 a = a := by
    unfold sextToU64; dsimp only; rw [hm]
    have hnot : (~~~IntTy.u64.mask) = 0 := by decide
    rw [hnot]; split <;> simp only [u64_or_zero]
  have hsh : (b.toUInt32 &&& IntTy.u64.shiftMask).toUInt64 = b &&& 63 := by
    apply u64_eq_of_toNat_eq
    rw [u32_toUInt64_toNat]
    change (b.toUInt32.toNat &&& (2 ^ 6 - 1)) = (b.toNat &&& (2 ^ 6 - 1))
    rw [u64_toUInt32_toNat, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 32)
  rw [hsext, hsh]; simp only [hm]

private theorem nat_xor_eq_add_of_and_eq_zero : ∀ (a b : Nat), a &&& b = 0 → (a ^^^ b) = a + b := by
  intro a
  refine Nat.strongRecOn a fun a ih b hdisj => ?_
  by_cases ha : a = 0
  · subst ha; simp
  · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
    have hdisj' : (a / 2) &&& (b / 2) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have := congrArg (fun n => n.testBit (i + 1)) hdisj
      rw [Nat.testBit_and, Nat.zero_testBit] at this
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_div_two, Nat.testBit_div_two]
      exact this
    have h0 : (a.testBit 0 && b.testBit 0) = false := by
      have := congrArg (fun n => n.testBit 0) hdisj
      rwa [Nat.testBit_and, Nat.zero_testBit] at this
    have hih := ih (a / 2) hlt (b / 2) hdisj'
    have hxor_div : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two]
    have hxor_mod : (a ^^^ b) % 2 = a % 2 + b % 2 := by
      have htb := Nat.testBit_xor a b 0
      simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one] at htb h0
      have ha2 := Nat.mod_lt a (by decide : 0 < 2)
      have hb2 := Nat.mod_lt b (by decide : 0 < 2)
      have hc2 := Nat.mod_lt (a ^^^ b) (by decide : 0 < 2)
      have htb0 : (a ^^^ b) % 2 = 1 ↔ (a % 2 = 1) ≠ (b % 2 = 1) := by
        have hx := Nat.testBit_xor a b 0
        simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one] at hx
        have hmod := Nat.mod_lt (a ^^^ b) (by decide : 0 < 2)
        have ha_m := Nat.mod_lt a (by decide : 0 < 2)
        have hb_m := Nat.mod_lt b (by decide : 0 < 2)
        by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1
        · rw [decide_eq_true ha1, decide_eq_true hb1] at hx
          have : (a ^^^ b) % 2 ≠ 1 := fun h => by rw [decide_eq_true h] at hx; cases hx
          exact ⟨fun h => absurd h this, fun h => absurd (by simp [ha1, hb1]) h⟩
        · rw [decide_eq_true ha1, decide_eq_false hb1] at hx
          have h1 : (a ^^^ b) % 2 = 1 := of_decide_eq_true (by simpa using hx)
          exact ⟨fun _ h => hb1 (h.mp ha1), fun _ => h1⟩
        · rw [decide_eq_false ha1, decide_eq_true hb1] at hx
          have h1 : (a ^^^ b) % 2 = 1 := of_decide_eq_true (by simpa using hx)
          exact ⟨fun _ h => ha1 (h.mpr hb1), fun _ => h1⟩
        · rw [decide_eq_false ha1, decide_eq_false hb1] at hx
          have : (a ^^^ b) % 2 ≠ 1 := fun h => by rw [decide_eq_true h] at hx; cases hx
          exact ⟨fun h => absurd h this, fun h => absurd (propext ⟨fun h' => absurd h' ha1, fun h' => absurd h' hb1⟩) h⟩
      by_cases ha1 : a % 2 = 1
      · by_cases hb1 : b % 2 = 1
        · simp [ha1, hb1] at h0
        · have hb0 : b % 2 = 0 := by omega
          have h1 : (a ^^^ b) % 2 = 1 := htb0.mpr (fun h => hb1 (h.mp ha1))
          rw [h1, hb0, ha1]
      · have ha0 : a % 2 = 0 := by omega
        by_cases hb1 : b % 2 = 1
        · have h1 : (a ^^^ b) % 2 = 1 := htb0.mpr (fun h => ha1 (h.mpr hb1))
          rw [h1, ha0, hb1]
        · have hb0 : b % 2 = 0 := by omega
          have h1 : (a ^^^ b) % 2 = 0 := by
            have hne : (a ^^^ b) % 2 ≠ 1 := fun hc => htb0.mp hc (propext ⟨fun h => absurd h ha1, fun h => absurd h hb1⟩)
            omega
          rw [h1, ha0, hb0]
    have ha_div : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
    have hb_div : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
    have hx_div : a ^^^ b = 2 * ((a ^^^ b) / 2) + (a ^^^ b) % 2 := (Nat.div_add_mod (a ^^^ b) 2).symm
    rw [hx_div, hxor_div, hih, hxor_mod]
    omega

private theorem nat_xor_pow_lt (y k : Nat) (hy : y < 2 ^ k) : (y ^^^ 2 ^ k) = y + 2 ^ k := by
  have hdisj : y &&& 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases he : k = i
    · subst he; rw [Nat.testBit_lt_two_pow hy]; rfl
    · rw [decide_eq_false he]; exact Bool.and_false _
  exact nat_xor_eq_add_of_and_eq_zero y (2 ^ k) hdisj

private theorem nat_xor_pow_ge (y k : Nat) (hge : 2 ^ k ≤ y) (hlt : y < 2 ^ (k + 1)) :
    (y ^^^ 2 ^ k) = y - 2 ^ k := by
  have hlo : y - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hlt; omega
  have h1 : ((y - 2 ^ k) ^^^ 2 ^ k) = y := by rw [nat_xor_pow_lt _ k hlo, Nat.sub_add_cancel hge]
  have h2 : (((y - 2 ^ k) ^^^ 2 ^ k) ^^^ 2 ^ k) = y - 2 ^ k := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, Nat.testBit_xor]
    cases (y - 2 ^ k).testBit i <;> cases (2 ^ k).testBit i <;> rfl
  rwa [h1] at h2

private theorem u64_sext_xor_key (ty : IntTy) (x : UInt64)
    (hty : ty.is64 = false) (hx : maskVal ty x = x) :
    ((sextToU64 ty x).toUInt32 ^^^ 0x80000000).toNat =
      ((x &&& ty.mask) ^^^ ty.signBit).toNat + (2 ^ 31 - 2 ^ (ty.bitWidth - 1)) := by
  have hxlt : x.toNat < 2 ^ ty.bitWidth := by rw [← hx]; exact maskVal_lt ty x
  have hor_fill : ∀ (bw : Nat), bw ≤ 32 → x.toNat < 2 ^ bw →
      (x.toNat ||| ((2 ^ 32 - 1) - (2 ^ bw - 1))) = x.toNat + (2 ^ 32 - 2 ^ bw) := by
    intro bw hbw hlt
    have hdisj : x.toNat &&& ((2 ^ 32 - 1) - (2 ^ bw - 1)) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i < bw
      · have hlo : ((2 ^ 32 - 1) - (2 ^ bw - 1)).testBit i = false := by
          have : (2 ^ 32 - 1) - (2 ^ bw - 1) = 2 ^ bw * (2 ^ (32 - bw) - 1) := by
            have hd : 2 ^ bw * 2 ^ (32 - bw) = 2 ^ 32 := by rw [← Nat.pow_add, Nat.add_sub_cancel' hbw]
            rw [Nat.mul_sub_left_distrib, hd, Nat.mul_one]
            have : 1 ≤ 2 ^ bw := Nat.two_pow_pos bw
            have : 2 ^ bw ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hbw
            omega
          rw [this, Nat.mul_comm, Nat.testBit_mul_two_pow]; simp [show ¬(bw ≤ i) by omega]
        rw [hlo, Bool.and_false]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : bw ≤ i))), Bool.false_and]
    have hxor_eq : (x.toNat ||| ((2 ^ 32 - 1) - (2 ^ bw - 1))) = (x.toNat ^^^ ((2 ^ 32 - 1) - (2 ^ bw - 1))) :=
      Nat.eq_of_testBit_eq fun i => by
        rw [Nat.testBit_or, Nat.testBit_xor]
        have := congrArg (fun n => n.testBit i) hdisj
        rw [Nat.testBit_and, Nat.zero_testBit] at this
        cases h1 : x.toNat.testBit i <;> cases h2 : ((2 ^ 32 - 1) - (2 ^ bw - 1)).testBit i
        · rfl
        · rfl
        · rfl
        · simp [h1, h2] at this
    rw [hxor_eq, nat_xor_eq_add_of_and_eq_zero _ _ hdisj]
    have : 1 ≤ 2 ^ bw := Nat.two_pow_pos bw
    have : 2 ^ bw ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hbw
    omega
  rw [show x &&& ty.mask = x from hx]
  have hbw32 : ty.bitWidth ≤ 32 := by cases ty <;> simp [IntTy.is64] at hty <;> decide
  have hbwPos : 1 ≤ ty.bitWidth := by cases ty <;> decide
  have hpowEq : 2 ^ ty.bitWidth = 2 ^ (ty.bitWidth - 1) * 2 := by
    cases ty
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · simp [IntTy.is64] at hty
    · simp [IntTy.is64] at hty
  have hsEq : ty.signBit.toNat = 2 ^ (ty.bitWidth - 1) := by
    cases ty <;> simp [IntTy.signBit, IntTy.bitWidth] at hty ⊢
  have hle31 : ty.bitWidth - 1 ≤ 31 := by omega
  have hlePow : 2 ^ (ty.bitWidth - 1) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide : 0 < 2) hle31
  by_cases hlt : x.toNat < 2 ^ (ty.bitWidth - 1)
  · have hsig : x.toNat.testBit (ty.bitWidth - 1) = false := Nat.testBit_lt_two_pow hlt
    have hsext : (sextToU64 ty x).toUInt32.toNat = x.toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [u64_toUInt32_tb]
      by_cases h32 : i < 32
      · rw [decide_eq_true h32, Bool.true_and, sextToU64_tb ty x (by omega)]
        by_cases hbw : i < ty.bitWidth
        · simp [hbw]
        · rw [ite_eq_right hbw, hsig, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
      · rw [decide_eq_false h32, Bool.false_and]
        symm; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    change ((sextToU64 ty x).toUInt32.toNat ^^^ 2 ^ 31) = (x.toNat ^^^ ty.signBit.toNat) + (2 ^ 31 - 2 ^ (ty.bitWidth - 1))
    rw [hsext, hsEq, nat_xor_pow_lt _ 31 (Nat.lt_of_lt_of_le hlt hlePow), nat_xor_pow_lt _ _ hlt]
    omega
  · have hge : 2 ^ (ty.bitWidth - 1) ≤ x.toNat := Nat.le_of_not_lt hlt
    have hsig : x.toNat.testBit (ty.bitWidth - 1) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true (by
        have hpos := Nat.two_pow_pos (ty.bitWidth - 1)
        have hd1 : 1 ≤ x.toNat / 2 ^ (ty.bitWidth - 1) := Nat.div_pos hge hpos
        have hd2 : x.toNat / 2 ^ (ty.bitWidth - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega)
    have hsext : (sextToU64 ty x).toUInt32.toNat = x.toNat + (2 ^ 32 - 2 ^ ty.bitWidth) := by
      rw [← hor_fill ty.bitWidth hbw32 hxlt]
      apply Nat.eq_of_testBit_eq; intro i
      rw [u64_toUInt32_tb, Nat.testBit_or]
      by_cases h32 : i < 32
      · rw [decide_eq_true h32, Bool.true_and, sextToU64_tb ty x (by omega)]
        by_cases hbw : i < ty.bitWidth
        · have hlo : ((2 ^ 32 - 1) - (2 ^ ty.bitWidth - 1)).testBit i = false := by
            have : (2 ^ 32 - 1) - (2 ^ ty.bitWidth - 1) = 2 ^ ty.bitWidth * (2 ^ (32 - ty.bitWidth) - 1) := by
              have hd : 2 ^ ty.bitWidth * 2 ^ (32 - ty.bitWidth) = 2 ^ 32 := by rw [← Nat.pow_add, Nat.add_sub_cancel' hbw32]
              rw [Nat.mul_sub_left_distrib, hd, Nat.mul_one]
              have : 1 ≤ 2 ^ ty.bitWidth := Nat.two_pow_pos _
              have : 2 ^ ty.bitWidth ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hbw32
              omega
            rw [this, Nat.mul_comm, Nat.testBit_mul_two_pow]; simp [show ¬(ty.bitWidth ≤ i) by omega]
          rw [ite_eq_left hbw, hlo, Bool.or_false]
        · have hhi : ((2 ^ 32 - 1) - (2 ^ ty.bitWidth - 1)).testBit i = true := by
            have : (2 ^ 32 - 1) - (2 ^ ty.bitWidth - 1) = 2 ^ ty.bitWidth * (2 ^ (32 - ty.bitWidth) - 1) := by
              have hd : 2 ^ ty.bitWidth * 2 ^ (32 - ty.bitWidth) = 2 ^ 32 := by rw [← Nat.pow_add, Nat.add_sub_cancel' hbw32]
              rw [Nat.mul_sub_left_distrib, hd, Nat.mul_one]
              have : 1 ≤ 2 ^ ty.bitWidth := Nat.two_pow_pos _
              have : 2 ^ ty.bitWidth ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hbw32
              omega
            rw [this, Nat.mul_comm, Nat.testBit_mul_two_pow, decide_eq_true (by omega : ty.bitWidth ≤ i),
                Bool.true_and, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
          rw [ite_eq_right hbw, hsig, hhi, Bool.or_true]
      · rw [decide_eq_false h32, Bool.false_and]
        have hf1 : x.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        have hf2 : ((2 ^ 32 - 1) - (2 ^ ty.bitWidth - 1)).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by
            have : 1 ≤ 2 ^ ty.bitWidth := Nat.two_pow_pos _
            have : 2 ^ ty.bitWidth ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hbw32
            omega : (2 ^ 32 - 1) - (2 ^ ty.bitWidth - 1) < 2 ^ 32) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        rw [hf1, hf2]; rfl
    change ((sextToU64 ty x).toUInt32.toNat ^^^ 2 ^ 31) = (x.toNat ^^^ ty.signBit.toNat) + (2 ^ 31 - 2 ^ (ty.bitWidth - 1))
    have hpow32 : 2 ^ 32 = 2 ^ 31 * 2 := by decide
    have hbwLe32 : 2 ^ ty.bitWidth ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hbw32
    rw [hsext, hsEq, nat_xor_pow_ge _ 31 (by omega) (by omega),
        nat_xor_pow_ge _ (ty.bitWidth - 1) hge (by rw [Nat.sub_add_cancel hbwPos]; exact hxlt)]
    omega

private theorem signedLt_eq_u64_slt (ty : IntTy) (a b : UInt64)
    (hty : ty.is64 = false) (ha : maskVal ty a = a) (hb : maskVal ty b = b) :
    signedLt ty a b = slt32 (sextToU64 ty a) (sextToU64 ty b) := by
  unfold signedLt slt32
  have h1 := u64_sext_xor_key ty a hty ha
  have h2 := u64_sext_xor_key ty b hty hb
  have hm32 : ∀ z : UInt64, (z &&& 0xFFFFFFFF ^^^ 0x80000000).toNat = (z.toUInt32 ^^^ 0x80000000).toNat := fun z => by
    apply Nat.eq_of_testBit_eq; intro i
    rw [u64_tb_xor, u64_tb_and, u32_tb_xor, u64_toUInt32_tb]
    by_cases hi : i < 32
    · rw [decide_eq_true hi, Bool.true_and,
          show (0xFFFFFFFF : UInt64).toNat.testBit i = true by
            change (2 ^ 32 - 1).testBit i = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi,
          Bool.and_true]
      rfl
    · rw [decide_eq_false hi, Bool.false_and,
          show (0xFFFFFFFF : UInt64).toNat.testBit i = false by
            change (2 ^ 32 - 1).testBit i = false; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hi,
          Bool.and_false,
          show (0x80000000 : UInt64).toNat.testBit i = false by
            change Nat.testBit (2 ^ 31) i = false; rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega),
          show (0x80000000 : UInt32).toNat.testBit i = false by
            change Nat.testBit (2 ^ 31) i = false; rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)]
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hm32, h1, h2]
  omega

private theorem u64_eq_tb_32 (ty : IntTy) (a b : UInt64)
    (hty : ty.is64 = false) (ha : maskVal ty a = a) (hb : maskVal ty b = b) :
    (a.toUInt32 == b.toUInt32) = (a == b) := by
  have ha32 : a.toNat < 2 ^ 32 := by rw [← ha]; exact maskVal_of_is64_false_lt ty a hty
  have hb32 : b.toNat < 2 ^ 32 := by rw [← hb]; exact maskVal_of_is64_false_lt ty b hty
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
  constructor
  · intro h; apply u64_eq_of_toNat_eq
    have := congrArg UInt32.toNat h; rwa [u64_toUInt32_of_lt a ha32, u64_toUInt32_of_lt b hb32] at this
  · intro h; rw [h]

private theorem u64_lt_32 (ty : IntTy) (a b : UInt64)
    (hty : ty.is64 = false) (ha : maskVal ty a = a) (hb : maskVal ty b = b) :
    (a.toUInt32 < b.toUInt32) ↔ (a < b) := by
  have ha32 : a.toNat < 2 ^ 32 := by rw [← ha]; exact maskVal_of_is64_false_lt ty a hty
  have hb32 : b.toNat < 2 ^ 32 := by rw [← hb]; exact maskVal_of_is64_false_lt ty b hty
  change a.toUInt32.toNat < b.toUInt32.toNat ↔ a.toNat < b.toNat
  rw [u64_toUInt32_of_lt a ha32, u64_toUInt32_of_lt b hb32]

private theorem u64_le_32 (ty : IntTy) (a b : UInt64)
    (hty : ty.is64 = false) (ha : maskVal ty a = a) (hb : maskVal ty b = b) :
    (a.toUInt32 ≤ b.toUInt32) ↔ (a ≤ b) := by
  have ha32 : a.toNat < 2 ^ 32 := by rw [← ha]; exact maskVal_of_is64_false_lt ty a hty
  have hb32 : b.toNat < 2 ^ 32 := by rw [← hb]; exact maskVal_of_is64_false_lt ty b hty
  change a.toUInt32.toNat ≤ b.toUInt32.toNat ↔ a.toNat ≤ b.toNat
  rw [u64_toUInt32_of_lt a ha32, u64_toUInt32_of_lt b hb32]

private theorem u64_and32_mask_eq (ty : IntTy) (v : UInt64) (hty : ty.is64 = false) :
    ((v.toUInt32 &&& ty.mask.toUInt32).toUInt64) = maskVal ty v := by
  apply u64_eq_of_testBit; intro i hi
  rw [u32_toUInt64_toNat, u32_tb_and, u64_toUInt32_tb, u64_toUInt32_tb, maskVal_tb, tb_IntTy_mask]
  by_cases hbw : i < ty.bitWidth
  · have h32 : i < 32 := by cases ty <;> simp [IntTy.is64] at hty <;> simp [IntTy.bitWidth] at hbw <;> omega
    simp [hbw, h32]
  · simp [hbw]

private theorem u64_and32_const_mask (v : UInt64) (m : UInt64) (k : Nat) (hk : k ≤ 32)
    (hm : m.toNat = 2 ^ k - 1) :
    (v.toUInt32 &&& m.toUInt32).toUInt64 = v &&& m := by
  apply u64_eq_of_testBit; intro i hi
  rw [u32_toUInt64_toNat, u32_tb_and, u64_toUInt32_tb, u64_toUInt32_tb, u64_tb_and]
  have hmtb : m.toNat.testBit i = decide (i < k) := by rw [hm, Nat.testBit_two_pow_sub_one]
  rw [hmtb]
  by_cases h : i < k
  · simp [h, show i < 32 by omega]
  · simp [h]

theorem maskSym64_spec (env : Sym64Env) (nodes : List Sym64) (hwf : Sym64Wf nodes)
    (ty : IntTy) (x : Nat) (v : UInt64) (hty : ty.is64 = false)
    (hx : evalSym64 env nodes x = some v) (hv32 : v.toNat < 2 ^ 32) :
    let res := maskSym64 nodes ty x
    ArenaExtends nodes res.1 ∧ Sym64Wf res.1 ∧
      evalSym64 env res.1 res.2 = some (maskVal ty v) := by
  dsimp only [maskSym64]
  cases ty with
  | u8 | i8 =>
      obtain ⟨he1, hw1, hm1⟩ := c64_spec env nodes 0xFF hwf
      obtain ⟨he2, hw2, ho2⟩ := mkOp64_spec env _ hw1 .and32 x _ v 0xFF (evalSym64_ext env he1 hx) hm1
      refine ⟨he1.trans he2, hw2, ?_⟩
      rw [ho2]; congr 1
      exact u64_and32_const_mask v 0xFF 8 (by decide) (by decide)
  | u16 | i16 =>
      obtain ⟨he1, hw1, hm1⟩ := c64_spec env nodes 0xFFFF hwf
      obtain ⟨he2, hw2, ho2⟩ := mkOp64_spec env _ hw1 .and32 x _ v 0xFFFF (evalSym64_ext env he1 hx) hm1
      refine ⟨he1.trans he2, hw2, ?_⟩
      rw [ho2]; congr 1
      exact u64_and32_const_mask v 0xFFFF 16 (by decide) (by decide)
  | u32 | i32 =>
      refine ⟨ArenaExtends.refl _, hwf, ?_⟩
      rw [hx]; congr 1
      apply u64_eq_of_testBit; intro i hi
      rw [maskVal_tb]
      simp only [IntTy.bitWidth]
      by_cases h32 : i < 32
      · simp only [h32, decide_true, Bool.and_true]
      · have hge32 : 32 ≤ i := Nat.le_of_not_lt h32
        have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hge32
        simp only [h32, decide_false, Bool.and_false, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv32 hpow)]
  | u64 | i64 => simp [IntTy.is64] at hty

theorem sextSym64_spec (env : Sym64Env) (nodes : List Sym64) (hwf : Sym64Wf nodes)
    (ty : IntTy) (x : Nat) (v : UInt64) (hty : ty.is64 = false)
    (hx : evalSym64 env nodes x = some v) (hv : maskVal ty v = v) :
    let res := sextSym64 nodes ty x
    ArenaExtends nodes res.1 ∧ Sym64Wf res.1 ∧
      evalSym64 env res.1 res.2 = some (maskVal .u32 (sextToU64 ty v)) := by
  dsimp only [sextSym64]
  obtain ⟨he0, hw0, hz0⟩ := c64_spec env nodes 0 hwf
  have hx0 := evalSym64_ext env he0 hx
  cases ty with
  | u8 | i8 =>
      obtain ⟨he1, hw1, ho1⟩ := mkOp64_spec env _ hw0 .sxtb32 x _ v 0 hx0 hz0
      refine ⟨he0.trans he1, hw1, ?_⟩
      rw [ho1]; congr 1; exact sext8To32_eq v
  | u16 | i16 =>
      obtain ⟨he1, hw1, ho1⟩ := mkOp64_spec env _ hw0 .sxth32 x _ v 0 hx0 hz0
      refine ⟨he0.trans he1, hw1, ?_⟩
      rw [ho1]; congr 1; exact sext16To32_eq v
  | u32 =>
      refine ⟨he0, hw0, ?_⟩
      rw [hx0]; congr 1; exact (maskVal_sextToU64 .u32 v).symm ▸ hv.symm
  | i32 =>
      refine ⟨he0, hw0, ?_⟩
      rw [hx0]; congr 1
      rw [maskVal_eq_of_width_eq (ty1 := .u32) (ty2 := .i32) rfl, maskVal_sextToU64 .i32 v, hv]
  | u64 | i64 => simp [IntTy.is64] at hty

theorem shiftMaskSym64_spec (env : Sym64Env) (nodes : List Sym64) (hwf : Sym64Wf nodes)
    (ty : IntTy) (b : Nat) (bv : UInt64) (hty : ty.is64 = false)
    (hb : evalSym64 env nodes b = some bv) :
    let res := shiftMaskSym64 nodes ty b
    ∃ shv, ArenaExtends nodes res.1 ∧ Sym64Wf res.1 ∧
      evalSym64 env res.1 res.2 = some shv ∧
      (shv.toUInt32 &&& 31) = (bv.toUInt32 &&& ty.shiftMask) := by
  dsimp only [shiftMaskSym64]
  cases ty with
  | u8 | i8 =>
      obtain ⟨he1, hw1, hm1⟩ := c64_spec env nodes 7 hwf
      obtain ⟨he2, hw2, ho2⟩ := mkOp64_spec env _ hw1 .and32 b _ bv 7 (evalSym64_ext env he1 hb) hm1
      refine ⟨_, he1.trans he2, hw2, ho2, ?_⟩
      dsimp only [evalA64Alu]
      apply u32_eq_of_toNat_eq
      change (((bv.toUInt32 &&& (7 : UInt32)).toUInt64.toUInt32 &&& 31).toNat) = (bv.toUInt32 &&& (7 : UInt32)).toNat
      rw [u32_toUInt64_toUInt32]
      change ((bv.toUInt32.toNat &&& 7) &&& 31) = (bv.toUInt32.toNat &&& 7)
      rw [show (31 : Nat) = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
          show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  | u16 | i16 =>
      obtain ⟨he1, hw1, hm1⟩ := c64_spec env nodes 15 hwf
      obtain ⟨he2, hw2, ho2⟩ := mkOp64_spec env _ hw1 .and32 b _ bv 15 (evalSym64_ext env he1 hb) hm1
      refine ⟨_, he1.trans he2, hw2, ho2, ?_⟩
      dsimp only [evalA64Alu]
      apply u32_eq_of_toNat_eq
      change (((bv.toUInt32 &&& (15 : UInt32)).toUInt64.toUInt32 &&& 31).toNat) = (bv.toUInt32 &&& (15 : UInt32)).toNat
      rw [u32_toUInt64_toUInt32]
      change ((bv.toUInt32.toNat &&& 15) &&& 31) = (bv.toUInt32.toNat &&& 15)
      rw [show (31 : Nat) = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
          show (15 : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  | u32 | i32 =>
      exact ⟨bv, ArenaExtends.refl _, hwf, hb, rfl⟩
  | u64 | i64 => simp [IntTy.is64] at hty

theorem lowerBinOpSymA64_spec (env : Sym64Env) (nodes : List Sym64) (hwf : Sym64Wf nodes)
    (op : BinOpV2) (opTy : IntTy) (sa sb : Nat) (a b : UInt64)
    (ha : evalSym64 env nodes sa = some a) (hb : evalSym64 env nodes sb = some b)
    (haM : maskVal opTy a = a) (hbM : maskVal opTy b = b) :
    let res := lowerBinOpSymA64 nodes op opTy sa sb
    ArenaExtends nodes res.1 ∧ Sym64Wf res.1 ∧
      evalSym64 env res.1 res.2 = some (evalBinOpV2 op opTy a b) := by
  dsimp only [lowerBinOpSymA64]
  by_cases h64 : opTy.is64 = true
  · rw [ite_eq_left h64]
    have hmA : maskVal opTy a = a := haM
    have hmB : maskVal opTy b = b := hbM
    have hbw : opTy.bitWidth = 64 := by cases opTy <;> simp [IntTy.is64] at h64 <;> rfl
    have hsm : opTy.shiftMask = 63 := by cases opTy <;> simp [IntTy.is64] at h64 <;> rfl
    have hsh64 : (b.toUInt32 &&& opTy.shiftMask).toUInt64 = b &&& 63 := by
      rw [hsm]; apply u64_eq_of_toNat_eq; rw [u32_toUInt64_toNat]
      change (b.toUInt32.toNat &&& (2 ^ 6 - 1)) = (b.toNat &&& (2 ^ 6 - 1))
      rw [u64_toUInt32_toNat, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 32)
    have hslt : ∀ x y : UInt64, slt64 x y = signedLt opTy x y := fun x y => by
      cases opTy <;> simp [IntTy.is64] at h64
      all_goals (unfold slt64 signedLt; dsimp only; simp only [IntTy.mask, IntTy.signBit, u64_and_all_ones])
    cases op
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .add64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, haM, hbM, maskVal_u64_id opTy h64]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .sub64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, haM, hbM, maskVal_u64_id opTy h64]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .and64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, haM, hbM]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .or64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, haM, hbM]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .xor64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, haM, hbM]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .shl64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, haM, hbM, hsh64, maskVal_u64_id opTy h64]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .shrU64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, haM, hbM, hsh64, maskVal_u64_id opTy h64]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .shrS64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, haM, hbM]; cases opTy <;> simp [IntTy.is64] at h64 <;> exact u64_tb_sra64_eq a b⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .eq64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .ne64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .ltU64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, decide_eq_true_eq]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .leU64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, decide_eq_true_eq]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .gtU64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, decide_eq_true_eq, gt_iff_lt]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .geU64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, decide_eq_true_eq, ge_iff_le]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .ltS64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, hslt a b]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .leS64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, hslt b a]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .gtS64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, hslt b a]⟩
    · obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .geS64 sa sb a b ha hb
      exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, hslt a b]⟩
  · have h32 : opTy.is64 = false := Bool.eq_false_iff.mpr h64
    rw [ite_eq_right h64]
    have ha32 : a.toNat < 2 ^ 32 := by rw [← haM]; exact maskVal_of_is64_false_lt opTy a h32
    have hb32 : b.toNat < 2 ^ 32 := by rw [← hbM]; exact maskVal_of_is64_false_lt opTy b h32
    have hbw32 : opTy.bitWidth ≤ 32 := by cases opTy <;> simp [IntTy.is64] at h32 <;> decide
    have hsh_wf : ∃ n1 sh shv, shiftMaskSym64 nodes opTy sb = (n1, sh) ∧
        ArenaExtends nodes n1 ∧ Sym64Wf n1 ∧ evalSym64 env n1 sh = some shv ∧
        shv.toUInt32 &&& 31 = b.toUInt32 &&& opTy.shiftMask := by
      have ⟨shv, he1, hw1, hsh1, hmask⟩ := shiftMaskSym64_spec env nodes hwf opTy sb b h32 hb
      exact ⟨_, _, shv, rfl, he1, hw1, hsh1, hmask⟩
    have hshift_u64_eq : ∀ (x y : UInt64), y.toNat < 32 →
        (x.toUInt32 <<< y.toUInt32).toUInt64 = (x <<< y) &&& 0xFFFFFFFF := fun x y hy => by
      apply u64_eq_of_testBit; intro i hi
      rw [u32_toUInt64_toNat, u64_tb_and, show (0xFFFFFFFF : UInt64).toNat.testBit i = decide (i < 32) by
        change (2 ^ 32 - 1).testBit i = _; exact Nat.testBit_two_pow_sub_one 32 i]
      by_cases hlt32 : i < 32
      · rw [decide_eq_true hlt32, Bool.and_true, u32_tb_shl _ _ (by rw [u64_toUInt32_of_lt y (by omega)]; exact hy) hlt32,
            u64_tb_shl _ _ (by omega) hi, u64_toUInt32_of_lt y (by omega)]
        by_cases hle : y.toNat ≤ i
        · rw [decide_eq_true hle, Bool.true_and, Bool.true_and, u64_toUInt32_tb,
              decide_eq_true (show i - y.toNat < 32 by omega), Bool.true_and]
        · rw [decide_eq_false hle, Bool.false_and, Bool.false_and]
      · rw [decide_eq_false hlt32, Bool.and_false]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u32_toNat_lt _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    have hshr_u64_eq : ∀ (x y : UInt64), maskVal opTy x = x → y.toNat < 32 →
        (x.toUInt32 >>> y.toUInt32).toUInt64 = maskVal opTy (x >>> y) := fun x y hx hy => by
      have hxlt : x.toNat < 2 ^ opTy.bitWidth := by rw [← hx]; exact maskVal_lt opTy x
      apply u64_eq_of_testBit; intro i hi
      rw [u32_toUInt64_toNat, u32_tb_shr _ _ (by rw [u64_toUInt32_of_lt y (by omega)]; exact hy),
          u64_toUInt32_of_lt y (by omega), u64_toUInt32_tb, maskVal_tb, u64_tb_shr _ _ (by omega)]
      by_cases hbw : i < opTy.bitWidth
      · rw [decide_eq_true hbw, Bool.and_true]
        by_cases h32i : i + y.toNat < 32
        · rw [decide_eq_true h32i, Bool.true_and]
        · rw [decide_eq_false h32i, Bool.false_and,
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
      · rw [decide_eq_false hbw, Bool.and_false]
        by_cases h32i : i + y.toNat < 32
        · rw [decide_eq_true h32i, Bool.true_and,
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
        · rw [decide_eq_false h32i, Bool.false_and]
    have hsext_eq_u32 : ∀ (x y : UInt64), maskVal opTy x = x → maskVal opTy y = y →
        slt32 (maskVal .u32 (sextToU64 opTy x)) (maskVal .u32 (sextToU64 opTy y)) = signedLt opTy x y := by
      intro x y hx hy
      rw [signedLt_eq_u64_slt opTy x y h32 hx hy]
      unfold slt32
      have hm32 : ∀ z : UInt64, maskVal .u32 z &&& 0xFFFFFFFF = z &&& 0xFFFFFFFF := fun z =>
        maskVal_idemp .u32 z
      rw [hm32, hm32]
    cases op with
    | add =>
        obtain ⟨he1, hw1, ho1⟩ := mkOp64_spec env nodes hwf .add32 sa sb a b ha hb
        have hlt32 : (a.toUInt32 + b.toUInt32).toUInt64.toNat < 2 ^ 32 := by rw [u32_toUInt64_toNat]; exact u32_toNat_lt _
        obtain ⟨he2, hw2, ho2⟩ := maskSym64_spec env _ hw1 opTy _ _ h32 ho1 hlt32
        refine ⟨he1.trans he2, hw2, ?_⟩
        rw [ho2]; congr 1
        simp only [evalA64Alu, evalBinOpV2, haM, hbM]
        apply u64_eq_of_toNat_eq
        have hmod : ∀ x : UInt64, (maskVal opTy x).toNat = x.toNat % 2 ^ opTy.bitWidth := fun x => by
          apply Nat.eq_of_testBit_eq; intro i; rw [maskVal_tb, Nat.testBit_mod_two_pow, Bool.and_comm]
        have hd1 : 2 ^ opTy.bitWidth ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hbw32
        have hd2 : 2 ^ opTy.bitWidth ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
        rw [hmod, hmod, u32_toUInt64_toNat]
        change (a.toUInt32.toNat + b.toUInt32.toNat) % 2 ^ 32 % 2 ^ opTy.bitWidth =
               (a.toNat + b.toNat) % 2 ^ 64 % 2 ^ opTy.bitWidth
        rw [Nat.mod_mod_of_dvd _ hd1, Nat.mod_mod_of_dvd _ hd2, u64_toUInt32_of_lt a ha32, u64_toUInt32_of_lt b hb32]
    | sub =>
        obtain ⟨he1, hw1, ho1⟩ := mkOp64_spec env nodes hwf .sub32 sa sb a b ha hb
        have hlt32 : (a.toUInt32 - b.toUInt32).toUInt64.toNat < 2 ^ 32 := by rw [u32_toUInt64_toNat]; exact u32_toNat_lt _
        obtain ⟨he2, hw2, ho2⟩ := maskSym64_spec env _ hw1 opTy _ _ h32 ho1 hlt32
        refine ⟨he1.trans he2, hw2, ?_⟩
        rw [ho2]; congr 1
        simp only [evalA64Alu, evalBinOpV2, haM, hbM]
        apply u64_eq_of_toNat_eq
        have hmod : ∀ x : UInt64, (maskVal opTy x).toNat = x.toNat % 2 ^ opTy.bitWidth := fun x => by
          apply Nat.eq_of_testBit_eq; intro i; rw [maskVal_tb, Nat.testBit_mod_two_pow, Bool.and_comm]
        have hd1 : 2 ^ opTy.bitWidth ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hbw32
        have hd2 : 2 ^ opTy.bitWidth ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
        have hsub32 : (a.toUInt32 - b.toUInt32).toNat = (a.toNat + (2 ^ 32 - b.toNat)) % 2 ^ 32 := by
          change (a.toUInt32.toBitVec - b.toUInt32.toBitVec).toNat = _
          rw [BitVec.toNat_sub]
          change (2 ^ 32 - b.toUInt32.toNat + a.toUInt32.toNat) % 2 ^ 32 = _
          rw [u64_toUInt32_of_lt a ha32, u64_toUInt32_of_lt b hb32, Nat.add_comm]
        have hsub64 : (a - b).toNat = (a.toNat + (2 ^ 64 - b.toNat)) % 2 ^ 64 := by
          change (a.toBitVec - b.toBitVec).toNat = _
          rw [BitVec.toNat_sub]; change (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = _; rw [Nat.add_comm]
        rw [hmod, hmod, u32_toUInt64_toNat, hsub32, hsub64, Nat.mod_mod_of_dvd _ hd1, Nat.mod_mod_of_dvd _ hd2]
        obtain ⟨k1, hk1⟩ := hd1; obtain ⟨k2, hk2⟩ := hd2
        have hpos := Nat.two_pow_pos opTy.bitWidth
        have hq1 : (2 ^ 32 - b.toNat) % 2 ^ opTy.bitWidth = (2 ^ 64 - b.toNat) % 2 ^ opTy.bitWidth := by
          have s1 : ((2 ^ 32 - b.toNat) + b.toNat) % 2 ^ opTy.bitWidth = 0 := by
            rw [Nat.sub_add_cancel (Nat.le_of_lt hb32), hk1, Nat.mul_mod_right]
          have s2 : ((2 ^ 64 - b.toNat) + b.toNat) % 2 ^ opTy.bitWidth = 0 := by
            rw [Nat.sub_add_cancel (Nat.le_of_lt (u64_toNat_lt b)), hk2, Nat.mul_mod_right]
          rw [Nat.add_mod] at s1 s2
          have hzero : ∀ (x y : Nat), x < 2 ^ opTy.bitWidth → y < 2 ^ opTy.bitWidth →
              (x + y) % 2 ^ opTy.bitWidth = 0 → x = if y = 0 then 0 else 2 ^ opTy.bitWidth - y := by
            intro x y hx hy hs
            by_cases hz : y = 0
            · subst hz; rw [ite_eq_left rfl]; rwa [Nat.add_zero, Nat.mod_eq_of_lt hx] at hs
            · rw [ite_eq_right hz]
              by_cases hlt : x + y < 2 ^ opTy.bitWidth
              · rw [Nat.mod_eq_of_lt hlt] at hs; omega
              · have : (x + y) % 2 ^ opTy.bitWidth = x + y - 2 ^ opTy.bitWidth := by
                  have hlt' : x + y - 2 ^ opTy.bitWidth < 2 ^ opTy.bitWidth := by omega
                  calc (x + y) % 2 ^ opTy.bitWidth
                      = ((x + y - 2 ^ opTy.bitWidth) + 2 ^ opTy.bitWidth) % 2 ^ opTy.bitWidth := by congr 1; omega
                    _ = (x + y - 2 ^ opTy.bitWidth) % 2 ^ opTy.bitWidth := Nat.add_mod_right _ _
                    _ = x + y - 2 ^ opTy.bitWidth := Nat.mod_eq_of_lt hlt'
                rw [this] at hs; omega
          rw [hzero _ _ (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) s1,
              hzero _ _ (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) s2]
        rw [Nat.add_mod, hq1, ← Nat.add_mod]
    | and =>
        obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .and32 sa sb a b ha hb
        refine ⟨he, hw, ?_⟩; rw [ho]; congr 1
        simp only [evalA64Alu, evalBinOpV2, haM, hbM]
        apply u64_eq_of_testBit; intro i _; rw [u32_toUInt64_toNat, u32_tb_and, u64_toUInt32_tb, u64_toUInt32_tb, u64_tb_and]
        by_cases h32i : i < 32
        · rw [decide_eq_true h32i, Bool.true_and, Bool.true_and]
        · rw [decide_eq_false h32i, Bool.false_and, Bool.false_and,
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha32 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))), Bool.false_and]
    | or =>
        obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .or32 sa sb a b ha hb
        refine ⟨he, hw, ?_⟩; rw [ho]; congr 1
        simp only [evalA64Alu, evalBinOpV2, haM, hbM]
        apply u64_eq_of_testBit; intro i _; rw [u32_toUInt64_toNat, u32_tb_or, u64_toUInt32_tb, u64_toUInt32_tb, u64_tb_or]
        by_cases h32i : i < 32
        · rw [decide_eq_true h32i, Bool.true_and, Bool.true_and]
        · rw [decide_eq_false h32i, Bool.false_and, Bool.false_and, Bool.false_or,
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha32 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))),
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb32 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))), Bool.false_or]
    | xor =>
        obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .xor32 sa sb a b ha hb
        refine ⟨he, hw, ?_⟩; rw [ho]; congr 1
        simp only [evalA64Alu, evalBinOpV2, haM, hbM]
        apply u64_eq_of_testBit; intro i _; rw [u32_toUInt64_toNat, u32_tb_xor, u64_toUInt32_tb, u64_toUInt32_tb, u64_tb_xor]
        by_cases h32i : i < 32
        · rw [decide_eq_true h32i, Bool.true_and, Bool.true_and]
        · rw [decide_eq_false h32i, Bool.false_and, Bool.false_and, Bool.xor_self,
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha32 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))),
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb32 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))), Bool.xor_self]
    | shl =>
        obtain ⟨n1, sh, shv, hshdef, he1, hw1, hsh1, hshmask⟩ := hsh_wf
        rw [hshdef]
        obtain ⟨he2, hw2, ho2⟩ := mkOp64_spec env n1 hw1 .shl32 sa sh a shv (evalSym64_ext env he1 ha) hsh1
        have hlt32 : (a.toUInt32 <<< (shv.toUInt32 &&& 31)).toUInt64.toNat < 2 ^ 32 := by rw [u32_toUInt64_toNat]; exact u32_toNat_lt _
        obtain ⟨he3, hw3, ho3⟩ := maskSym64_spec env _ hw2 opTy _ _ h32 ho2 hlt32
        refine ⟨he1.trans (he2.trans he3), hw3, ?_⟩
        rw [ho3]; congr 1
        simp only [evalA64Alu, evalBinOpV2, haM, hbM, hshmask]
        have hshLt : (b.toUInt32 &&& opTy.shiftMask).toUInt64.toNat < 32 := by
          rw [u32_toUInt64_toNat]
          cases opTy <;> simp [IntTy.is64] at h32
          · show (b.toUInt32.toNat &&& (2 ^ 3 - 1)) < 32
            rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.mod_lt b.toUInt32.toNat (by decide : 0 < 8); omega
          · show (b.toUInt32.toNat &&& (2 ^ 3 - 1)) < 32
            rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.mod_lt b.toUInt32.toNat (by decide : 0 < 8); omega
          · show (b.toUInt32.toNat &&& (2 ^ 4 - 1)) < 32
            rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.mod_lt b.toUInt32.toNat (by decide : 0 < 16); omega
          · show (b.toUInt32.toNat &&& (2 ^ 4 - 1)) < 32
            rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.mod_lt b.toUInt32.toNat (by decide : 0 < 16); omega
          · show (b.toUInt32.toNat &&& (2 ^ 5 - 1)) < 32
            rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
          · show (b.toUInt32.toNat &&& (2 ^ 5 - 1)) < 32
            rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
        have heq32 := hshift_u64_eq a (b.toUInt32 &&& opTy.shiftMask).toUInt64 hshLt
        have hu : ((b.toUInt32 &&& opTy.shiftMask).toUInt64).toUInt32 = b.toUInt32 &&& opTy.shiftMask :=
          u32_toUInt64_toUInt32 _
        rw [hu] at heq32; rw [heq32]
        apply u64_eq_of_testBit; intro i hi; rw [maskVal_tb, maskVal_tb, u64_tb_and, show (0xFFFFFFFF : UInt64).toNat.testBit i = decide (i < 32) by
          change (2 ^ 32 - 1).testBit i = _; exact Nat.testBit_two_pow_sub_one 32 i]
        by_cases hbw : i < opTy.bitWidth
        · rw [decide_eq_true hbw, decide_eq_true (show i < 32 by omega), Bool.and_true, Bool.and_true]
        · rw [decide_eq_false hbw, Bool.and_false, Bool.and_false]
    | shrU =>
        obtain ⟨n1, sh, shv, hshdef, he1, hw1, hsh1, hshmask⟩ := hsh_wf
        rw [hshdef]
        obtain ⟨he2, hw2, ho2⟩ := mkOp64_spec env n1 hw1 .shrU32 sa sh a shv (evalSym64_ext env he1 ha) hsh1
        refine ⟨he1.trans he2, hw2, ?_⟩
        rw [ho2]; congr 1
        simp only [evalA64Alu, evalBinOpV2, haM, hbM, hshmask]
        have hshLt : (b.toUInt32 &&& opTy.shiftMask).toUInt64.toNat < 32 := by
          rw [u32_toUInt64_toNat]
          cases opTy <;> simp [IntTy.is64] at h32
          · show (b.toUInt32.toNat &&& (2 ^ 3 - 1)) < 32
            rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.mod_lt b.toUInt32.toNat (by decide : 0 < 8); omega
          · show (b.toUInt32.toNat &&& (2 ^ 3 - 1)) < 32
            rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.mod_lt b.toUInt32.toNat (by decide : 0 < 8); omega
          · show (b.toUInt32.toNat &&& (2 ^ 4 - 1)) < 32
            rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.mod_lt b.toUInt32.toNat (by decide : 0 < 16); omega
          · show (b.toUInt32.toNat &&& (2 ^ 4 - 1)) < 32
            rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.mod_lt b.toUInt32.toNat (by decide : 0 < 16); omega
          · show (b.toUInt32.toNat &&& (2 ^ 5 - 1)) < 32
            rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
          · show (b.toUInt32.toNat &&& (2 ^ 5 - 1)) < 32
            rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
        have hu : ((b.toUInt32 &&& opTy.shiftMask).toUInt64).toUInt32 = b.toUInt32 &&& opTy.shiftMask :=
          u32_toUInt64_toUInt32 _
        have := hshr_u64_eq a (b.toUInt32 &&& opTy.shiftMask).toUInt64 haM hshLt
        rwa [hu] at this
    | shrS =>
        obtain ⟨he1, hw1, hse1⟩ := sextSym64_spec env nodes hwf opTy sa a h32 ha haM
        have hsh_wf' : ∃ n2 sh shv, shiftMaskSym64 (sextSym64 nodes opTy sa).1 opTy sb = (n2, sh) ∧
            ArenaExtends (sextSym64 nodes opTy sa).1 n2 ∧ Sym64Wf n2 ∧ evalSym64 env n2 sh = some shv ∧
            shv.toUInt32 &&& 31 = b.toUInt32 &&& opTy.shiftMask := by
          have ⟨shv, he2, hw2, hs2, hmask⟩ := shiftMaskSym64_spec env _ hw1 opTy sb b h32 (evalSym64_ext env he1 hb)
          exact ⟨_, _, shv, rfl, he2, hw2, hs2, hmask⟩
        obtain ⟨n2, sh, shv, hshdef, he2, hw2, hs2, hshmask⟩ := hsh_wf'
        rw [hshdef]
        obtain ⟨he3, hw3, ho3⟩ := mkOp64_spec env n2 hw2 .shrS32 _ sh _ shv (evalSym64_ext env he2 hse1) hs2
        have hlt32 : (sra32 (maskVal .u32 (sextToU64 opTy a)) shv).toNat < 2 ^ 32 := by
          unfold sra32; dsimp only; split <;> rw [u32_toUInt64_toNat] <;> exact u32_toNat_lt _
        obtain ⟨he4, hw4, ho4⟩ := maskSym64_spec env _ hw3 opTy _ _ h32 ho3 hlt32
        refine ⟨he1.trans (he2.trans (he3.trans he4)), hw4, ?_⟩
        rw [ho4]; congr 1
        simp only [evalA64Alu, evalBinOpV2, haM, hbM]
        have hsra_eq : sra32 (maskVal .u32 (sextToU64 opTy a)) shv =
            sra32 (sextToU64 opTy a) (b.toUInt32 &&& opTy.shiftMask).toUInt64 := by
          unfold sra32; dsimp only
          have hm32 : (maskVal .u32 (sextToU64 opTy a)).toUInt32 = (sextToU64 opTy a).toUInt32 := by
            apply u32_eq_of_testBit; intro i hi; rw [u64_toUInt32_tb, u64_toUInt32_tb, maskVal_tb]; simp [IntTy.bitWidth, hi]
          have hsh' : ((b.toUInt32 &&& opTy.shiftMask).toUInt64).toUInt32 &&& 31 = b.toUInt32 &&& opTy.shiftMask := by
            have hlt : (b.toUInt32 &&& opTy.shiftMask).toNat < 32 := by
              cases opTy <;> simp [IntTy.is64] at h32
              · show (b.toUInt32.toNat &&& (2 ^ 3 - 1)) < 32
                rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.mod_lt b.toUInt32.toNat (by decide : 0 < 8); omega
              · show (b.toUInt32.toNat &&& (2 ^ 3 - 1)) < 32
                rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.mod_lt b.toUInt32.toNat (by decide : 0 < 8); omega
              · show (b.toUInt32.toNat &&& (2 ^ 4 - 1)) < 32
                rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.mod_lt b.toUInt32.toNat (by decide : 0 < 16); omega
              · show (b.toUInt32.toNat &&& (2 ^ 4 - 1)) < 32
                rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.mod_lt b.toUInt32.toNat (by decide : 0 < 16); omega
              · show (b.toUInt32.toNat &&& (2 ^ 5 - 1)) < 32
                rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
              · show (b.toUInt32.toNat &&& (2 ^ 5 - 1)) < 32
                rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
            apply u32_eq_of_toNat_eq
            rw [u32_toUInt64_toUInt32]
            change ((b.toUInt32 &&& opTy.shiftMask).toNat &&& (2 ^ 5 - 1)) = _
            rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
          rw [hm32, hshmask, hsh']
        rw [hsra_eq]
        exact u64_tb_sra32_eq opTy a b h32 haM
    | eq =>
        obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .eq32 sa sb a b ha hb
        exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, u64_eq_tb_32 opTy a b h32 haM hbM]⟩
    | ne =>
        obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .ne32 sa sb a b ha hb
        exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, bne, u64_eq_tb_32 opTy a b h32 haM hbM]⟩
    | ltU =>
        obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .ltU32 sa sb a b ha hb
        exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, decide_eq_true_eq, u64_lt_32 opTy a b h32 haM hbM]⟩
    | leU =>
        obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .leU32 sa sb a b ha hb
        exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, decide_eq_true_eq, u64_le_32 opTy a b h32 haM hbM]⟩
    | gtU =>
        obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .gtU32 sa sb a b ha hb
        exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, decide_eq_true_eq, gt_iff_lt, u64_lt_32 opTy b a h32 hbM haM]⟩
    | geU =>
        obtain ⟨he, hw, ho⟩ := mkOp64_spec env nodes hwf .geU32 sa sb a b ha hb
        exact ⟨he, hw, by rw [ho]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, decide_eq_true_eq, ge_iff_le, u64_le_32 opTy b a h32 hbM haM]⟩
    | ltS =>
        obtain ⟨he1, hw1, hse1⟩ := sextSym64_spec env nodes hwf opTy sa a h32 ha haM
        obtain ⟨he2, hw2, hse2⟩ := sextSym64_spec env _ hw1 opTy sb b h32 (evalSym64_ext env he1 hb) hbM
        obtain ⟨he3, hw3, ho3⟩ := mkOp64_spec env _ hw2 .ltS32 _ _ _ _ (evalSym64_ext env he2 hse1) hse2
        exact ⟨he1.trans (he2.trans he3), hw3, by rw [ho3]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, hsext_eq_u32 a b haM hbM]⟩
    | leS =>
        obtain ⟨he1, hw1, hse1⟩ := sextSym64_spec env nodes hwf opTy sa a h32 ha haM
        obtain ⟨he2, hw2, hse2⟩ := sextSym64_spec env _ hw1 opTy sb b h32 (evalSym64_ext env he1 hb) hbM
        obtain ⟨he3, hw3, ho3⟩ := mkOp64_spec env _ hw2 .leS32 _ _ _ _ (evalSym64_ext env he2 hse1) hse2
        exact ⟨he1.trans (he2.trans he3), hw3, by rw [ho3]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, hsext_eq_u32 b a hbM haM]⟩
    | gtS =>
        obtain ⟨he1, hw1, hse1⟩ := sextSym64_spec env nodes hwf opTy sa a h32 ha haM
        obtain ⟨he2, hw2, hse2⟩ := sextSym64_spec env _ hw1 opTy sb b h32 (evalSym64_ext env he1 hb) hbM
        obtain ⟨he3, hw3, ho3⟩ := mkOp64_spec env _ hw2 .gtS32 _ _ _ _ (evalSym64_ext env he2 hse1) hse2
        exact ⟨he1.trans (he2.trans he3), hw3, by rw [ho3]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, hsext_eq_u32 b a hbM haM]⟩
    | geS =>
        obtain ⟨he1, hw1, hse1⟩ := sextSym64_spec env nodes hwf opTy sa a h32 ha haM
        obtain ⟨he2, hw2, hse2⟩ := sextSym64_spec env _ hw1 opTy sb b h32 (evalSym64_ext env he1 hb) hbM
        obtain ⟨he3, hw3, ho3⟩ := mkOp64_spec env _ hw2 .geS32 _ _ _ _ (evalSym64_ext env he2 hse1) hse2
        exact ⟨he1.trans (he2.trans he3), hw3, by rw [ho3]; congr 1; simp only [evalA64Alu, evalBinOpV2, cmpBool, haM, hbM, hsext_eq_u32 a b haM hbM]⟩

theorem lowerCastSymA64_spec (env : Sym64Env) (nodes : List Sym64) (hwf : Sym64Wf nodes)
    (op : CastOp) (srcTy dstTy : IntTy) (ss : Nat) (v : UInt64)
    (hvalid : castOpValid op srcTy dstTy = true)
    (hs : evalSym64 env nodes ss = some v) (hvM : maskVal srcTy v = v) :
    let res := lowerCastSymA64 nodes op srcTy dstTy ss
    ArenaExtends nodes res.1 ∧ Sym64Wf res.1 ∧
      evalSym64 env res.1 res.2 = some (evalCastV2 op srcTy dstTy v) := by
  dsimp only [lowerCastSymA64]
  obtain ⟨he0, hw0, hz0⟩ := c64_spec env nodes 0 hwf
  have hs0 := evalSym64_ext env he0 hs
  cases op with
  | zext =>
      simp only [castOpValid, decide_eq_true_eq] at hvalid
      exact ⟨he0, hw0, by rw [hs0]; congr 1; simp only [evalCastV2, hvM]; rw [← hvM, maskVal_maskVal_le srcTy dstTy v (by omega), hvM]⟩
  | bitcast =>
      simp only [castOpValid, decide_eq_true_eq] at hvalid
      exact ⟨he0, hw0, by rw [hs0]; congr 1; simp only [evalCastV2, maskVal_eq_of_width_eq hvalid.symm v, hvM]⟩
  | trunc =>
      simp only [castOpValid, decide_eq_true_eq] at hvalid
      cases dstTy with
      | u8 | i8 =>
          obtain ⟨he1, hw1, hm1⟩ := c64_spec env _ 0xFF hw0
          obtain ⟨he2, hw2, ho2⟩ := mkOp64_spec env _ hw1 .and32 ss _ v 0xFF (evalSym64_ext env he1 hs0) hm1
          exact ⟨he0.trans (he1.trans he2), hw2, by rw [ho2]; congr 1; exact u64_and32_const_mask v 0xFF 8 (by decide) (by decide)⟩
      | u16 | i16 =>
          obtain ⟨he1, hw1, hm1⟩ := c64_spec env _ 0xFFFF hw0
          obtain ⟨he2, hw2, ho2⟩ := mkOp64_spec env _ hw1 .and32 ss _ v 0xFFFF (evalSym64_ext env he1 hs0) hm1
          exact ⟨he0.trans (he1.trans he2), hw2, by rw [ho2]; congr 1; exact u64_and32_const_mask v 0xFFFF 16 (by decide) (by decide)⟩
      | u32 | i32 =>
          obtain ⟨he1, hw1, ho1⟩ := mkOp64_spec env _ hw0 .or32 _ ss 0 v hz0 hs0
          refine ⟨he0.trans he1, hw1, ?_⟩; rw [ho1]; congr 1
          simp only [evalA64Alu, evalCastV2, maskVal, IntTy.mask]
          change ((0 : UInt32) ||| v.toUInt32).toUInt64 = v &&& 0xFFFFFFFF
          rw [show ((0 : UInt32) ||| v.toUInt32) = v.toUInt32 from by
            apply u32_eq_of_testBit; intro i _; rw [u32_tb_or, show (0 : UInt32).toNat.testBit i = false from Nat.zero_testBit i, Bool.false_or], u64_toUInt32_toUInt64]
      | u64 | i64 => cases srcTy <;> simp [IntTy.bitWidth] at hvalid
  | sext =>
      simp only [castOpValid, decide_eq_true_eq] at hvalid
      cases dstTy with
      | u64 | i64 =>
          simp only [IntTy.is64, ↓reduceIte]
          cases srcTy with
          | u8 | i8 =>
              obtain ⟨he1, hw1, ho1⟩ := mkOp64_spec env _ hw0 .sxtb64 ss _ v 0 hs0 hz0
              refine ⟨he0.trans he1, hw1, ?_⟩
              rw [ho1]; congr 1
              simp only [evalA64Alu, evalCastV2, sext8To64_eq]
              first | rw [maskVal_u64_id .u64 rfl] | rw [maskVal_u64_id .i64 rfl]
              try exact sextToU64_eq_of_width_eq rfl v
          | u16 | i16 =>
              obtain ⟨he1, hw1, ho1⟩ := mkOp64_spec env _ hw0 .sxth64 ss _ v 0 hs0 hz0
              refine ⟨he0.trans he1, hw1, ?_⟩
              rw [ho1]; congr 1
              simp only [evalA64Alu, evalCastV2, sext16To64_eq]
              first | rw [maskVal_u64_id .u64 rfl] | rw [maskVal_u64_id .i64 rfl]
              try exact sextToU64_eq_of_width_eq rfl v
          | u32 | i32 =>
              obtain ⟨he1, hw1, ho1⟩ := mkOp64_spec env _ hw0 .sxtw64 ss _ v 0 hs0 hz0
              refine ⟨he0.trans he1, hw1, ?_⟩
              rw [ho1]; congr 1
              simp only [evalA64Alu, evalCastV2, sext32To64_eq]
              first | rw [maskVal_u64_id .u64 rfl] | rw [maskVal_u64_id .i64 rfl]
              try exact sextToU64_eq_of_width_eq rfl v
          | u64 | i64 => simp [IntTy.bitWidth] at hvalid
      | u32 =>
          have ⟨he1, hw1, hse1⟩ := sextSym64_spec env _ hw0 srcTy ss v (by cases srcTy <;> simp [IntTy.bitWidth] at hvalid <;> rfl) hs0 hvM
          have hlt32 : (maskVal .u32 (sextToU64 srcTy v)).toNat < 2 ^ 32 := maskVal_lt .u32 _
          obtain ⟨he2, hw2, hm2⟩ := maskSym64_spec env _ hw1 .u32 _ (maskVal .u32 (sextToU64 srcTy v)) rfl hse1 hlt32
          refine ⟨he0.trans (he1.trans he2), hw2, ?_⟩
          simp only [IntTy.is64, Bool.false_eq_true, ↓reduceIte]
          rw [hm2]; congr 1; simp only [evalCastV2]
          exact maskVal_idemp .u32 _
      | i32 =>
          have ⟨he1, hw1, hse1⟩ := sextSym64_spec env _ hw0 srcTy ss v (by cases srcTy <;> simp [IntTy.bitWidth] at hvalid <;> rfl) hs0 hvM
          have hlt32 : (maskVal .u32 (sextToU64 srcTy v)).toNat < 2 ^ 32 := maskVal_lt .u32 _
          obtain ⟨he2, hw2, hm2⟩ := maskSym64_spec env _ hw1 .i32 _ (maskVal .u32 (sextToU64 srcTy v)) rfl hse1 hlt32
          refine ⟨he0.trans (he1.trans he2), hw2, ?_⟩
          simp only [IntTy.is64, Bool.false_eq_true, ↓reduceIte]
          rw [hm2]; congr 1; simp only [evalCastV2]
          exact (maskVal_eq_of_width_eq (ty1 := .u32) (ty2 := .i32) rfl _).symm ▸ maskVal_idemp .i32 _
      | u16 =>
          have ⟨he1, hw1, hse1⟩ := sextSym64_spec env _ hw0 srcTy ss v (by cases srcTy <;> simp [IntTy.bitWidth] at hvalid <;> rfl) hs0 hvM
          have hlt32 : (maskVal .u32 (sextToU64 srcTy v)).toNat < 2 ^ 32 := maskVal_lt .u32 _
          obtain ⟨he2, hw2, hm2⟩ := maskSym64_spec env _ hw1 .u16 _ (maskVal .u32 (sextToU64 srcTy v)) rfl hse1 hlt32
          refine ⟨he0.trans (he1.trans he2), hw2, ?_⟩
          simp only [IntTy.is64, Bool.false_eq_true, ↓reduceIte]
          rw [hm2]; congr 1; simp only [evalCastV2]
          exact maskVal_maskVal_ge .u32 _ _ (by decide)
      | i16 =>
          have ⟨he1, hw1, hse1⟩ := sextSym64_spec env _ hw0 srcTy ss v (by cases srcTy <;> simp [IntTy.bitWidth] at hvalid <;> rfl) hs0 hvM
          have hlt32 : (maskVal .u32 (sextToU64 srcTy v)).toNat < 2 ^ 32 := maskVal_lt .u32 _
          obtain ⟨he2, hw2, hm2⟩ := maskSym64_spec env _ hw1 .i16 _ (maskVal .u32 (sextToU64 srcTy v)) rfl hse1 hlt32
          refine ⟨he0.trans (he1.trans he2), hw2, ?_⟩
          simp only [IntTy.is64, Bool.false_eq_true, ↓reduceIte]
          rw [hm2]; congr 1; simp only [evalCastV2]
          exact maskVal_maskVal_ge .u32 _ _ (by decide)
      | u8 | i8 => cases srcTy <;> simp [IntTy.bitWidth] at hvalid

/-! ## 4. Machine-Effect Semantics & `lowerIrBlockSymA64` Simulation -/

/-- Exact execution of a list of `A64MachEffect`s against `MiniIR v2` linear memory and module `m`.
    Matches `evalV2Core`'s exact fuel/memory/error threading. -/
inductive ExecA64MachEffects (fw : Nat → Nat) (peakBound : Nat) (m : ModuleV2)
    (nodes : List Sym64) (params : List UInt64) (memBase : UInt64) :
    List A64MachEffect → List UInt64 → List UInt8 → Nat → List UInt64 → List UInt8 → Nat → Prop where
  | nil (effs : List UInt64) (mem : List UInt8) (fuel : Nat) :
      ExecA64MachEffects fw peakBound m nodes params memBase [] effs mem fuel effs mem fuel
  | load64 {width : MemWidth} {signed dst64 : Bool} {addrSym : Nat}
      {rest : List A64MachEffect} {effs effsEnd : List UInt64}
      {mem memEnd : List UInt8} {fuel fuelEnd : Nat}
      {addr raw : UInt64}
      (haddr : evalSym64 ⟨params, effs, memBase⟩ nodes addrSym = some addr)
      (hload : memLoadLE mem addr.toUInt32 width = .ok raw)
      (hrest : ExecA64MachEffects fw peakBound m nodes params memBase rest
        (effs ++ [if signed then maskSf dst64 (sextToU64 width.asIntTy raw) else raw])
        mem fuel effsEnd memEnd fuelEnd) :
      ExecA64MachEffects fw peakBound m nodes params memBase
        (.load64 width signed dst64 addrSym :: rest) effs mem fuel effsEnd memEnd fuelEnd
  | store64 {width : MemWidth} {addrSym valSym : Nat}
      {rest : List A64MachEffect} {effs effsEnd : List UInt64}
      {mem mem' memEnd : List UInt8} {fuel fuelEnd : Nat}
      {addr val : UInt64}
      (haddr : evalSym64 ⟨params, effs, memBase⟩ nodes addrSym = some addr)
      (hval : evalSym64 ⟨params, effs, memBase⟩ nodes valSym = some val)
      (hstore : memStoreLE mem addr.toUInt32 width val = .ok mem')
      (hrest : ExecA64MachEffects fw peakBound m nodes params memBase rest
        (effs ++ [0]) mem' fuel effsEnd memEnd fuelEnd) :
      ExecA64MachEffects fw peakBound m nodes params memBase
        (.store64 width addrSym valSym :: rest) effs mem fuel effsEnd memEnd fuelEnd
  | call {callee : Nat} {argSyms : List Nat}
      {rest : List A64MachEffect} {effs effsEnd : List UInt64}
      {mem mem2 memEnd : List UInt8} {fuel' remFuel fuelEnd : Nat}
      {argVals : List UInt64} {retVal : UInt64}
      (hargs : ∀ i (hi : i < argSyms.length), ∃ v,
        evalSym64 ⟨params, effs, memBase⟩ nodes argSyms[i] = some v ∧ argVals[i]? = some v)
      (hlen : argVals.length = argSyms.length)
      (hcallee : ∃ cf cb0 cenv,
        m.functions[callee]? = some cf ∧ cf.blocks[0]? = some cb0 ∧
        bindParams cf.valueTypes.length cf.valueTypes cb0.params argVals = .ok cenv ∧
        (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
          cb0.params[j]? = some p → argVals[j]? = some v → cf.valueTypes[p]? = some ty → maskVal ty v = v) ∧
        evalV2Core m fuel' mem (.block callee 0 cenv) = .ok (retVal, mem2, remFuel) ∧
        fw callee + evalV2CorePeak fw m fuel' mem (.block callee 0 cenv) ≤ peakBound)
      (hrest : ExecA64MachEffects fw peakBound m nodes params memBase rest
        (effs ++ [retVal]) mem2 (min remFuel fuel') effsEnd memEnd fuelEnd) :
      ExecA64MachEffects fw peakBound m nodes params memBase
        (.call callee argSyms :: rest) effs mem (fuel' + 1) effsEnd memEnd fuelEnd

/-- Trapping execution of a prefix of `A64MachEffect`s ending in a `.trapped` callee call
    while respecting `peakBound`. Mirrors `ExecMachEffectsTrap`. -/
inductive ExecA64MachEffectsTrap (fw : Nat → Nat) (peakBound : Nat) (m : ModuleV2)
    (nodes : List Sym64) (params : List UInt64) (memBase : UInt64) :
    List A64MachEffect → List UInt64 → List UInt8 → Nat → Prop where
  | callTrap {callee : Nat} {argSyms : List Nat}
      {rest : List A64MachEffect} {effs : List UInt64} {mem : List UInt8} {fuel' : Nat}
      {argVals : List UInt64}
      (hargs : ∀ i (hi : i < argSyms.length), ∃ v,
        evalSym64 ⟨params, effs, memBase⟩ nodes argSyms[i] = some v ∧ argVals[i]? = some v)
      (hlen : argVals.length = argSyms.length)
      (hcallee : ∃ cf cb0 cenv,
        m.functions[callee]? = some cf ∧ cf.blocks[0]? = some cb0 ∧
        bindParams cf.valueTypes.length cf.valueTypes cb0.params argVals = .ok cenv ∧
        (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
          cb0.params[j]? = some p → argVals[j]? = some v → cf.valueTypes[p]? = some ty → maskVal ty v = v) ∧
        evalV2Core m fuel' mem (.block callee 0 cenv) = .error .trapped ∧
        fw callee + evalV2CorePeak fw m fuel' mem (.block callee 0 cenv) ≤ peakBound) :
      ExecA64MachEffectsTrap fw peakBound m nodes params memBase
        (.call callee argSyms :: rest) effs mem (fuel' + 1)
  | loadStep {width : MemWidth} {signed dst64 : Bool} {addrSym : Nat}
      {rest : List A64MachEffect} {effs : List UInt64} {mem : List UInt8} {fuel : Nat}
      {addr raw : UInt64}
      (haddr : evalSym64 ⟨params, effs, memBase⟩ nodes addrSym = some addr)
      (hload : memLoadLE mem addr.toUInt32 width = .ok raw)
      (hrest : ExecA64MachEffectsTrap fw peakBound m nodes params memBase rest
        (effs ++ [if signed then maskSf dst64 (sextToU64 width.asIntTy raw) else raw])
        mem fuel) :
      ExecA64MachEffectsTrap fw peakBound m nodes params memBase
        (.load64 width signed dst64 addrSym :: rest) effs mem fuel
  | storeStep {width : MemWidth} {addrSym valSym : Nat}
      {rest : List A64MachEffect} {effs : List UInt64} {mem mem' : List UInt8} {fuel : Nat}
      {addr val : UInt64}
      (haddr : evalSym64 ⟨params, effs, memBase⟩ nodes addrSym = some addr)
      (hval : evalSym64 ⟨params, effs, memBase⟩ nodes valSym = some val)
      (hstore : memStoreLE mem addr.toUInt32 width val = .ok mem')
      (hrest : ExecA64MachEffectsTrap fw peakBound m nodes params memBase rest (effs ++ [0]) mem' fuel) :
      ExecA64MachEffectsTrap fw peakBound m nodes params memBase
        (.store64 width addrSym valSym :: rest) effs mem fuel
  | callStep {callee : Nat} {argSyms : List Nat}
      {rest : List A64MachEffect} {effs : List UInt64} {mem mem2 : List UInt8} {fuel' remFuel : Nat}
      {argVals : List UInt64} {retVal : UInt64}
      (hargs : ∀ i (hi : i < argSyms.length), ∃ v,
        evalSym64 ⟨params, effs, memBase⟩ nodes argSyms[i] = some v ∧ argVals[i]? = some v)
      (hlen : argVals.length = argSyms.length)
      (hcallee : ∃ cf cb0 cenv,
        m.functions[callee]? = some cf ∧ cf.blocks[0]? = some cb0 ∧
        bindParams cf.valueTypes.length cf.valueTypes cb0.params argVals = .ok cenv ∧
        (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
          cb0.params[j]? = some p → argVals[j]? = some v → cf.valueTypes[p]? = some ty → maskVal ty v = v) ∧
        evalV2Core m fuel' mem (.block callee 0 cenv) = .ok (retVal, mem2, remFuel) ∧
        fw callee + evalV2CorePeak fw m fuel' mem (.block callee 0 cenv) ≤ peakBound)
      (hrest : ExecA64MachEffectsTrap fw peakBound m nodes params memBase rest
        (effs ++ [retVal]) mem2 (min remFuel fuel')) :
      ExecA64MachEffectsTrap fw peakBound m nodes params memBase
        (.call callee argSyms :: rest) effs mem (fuel' + 1)

theorem irLowerLoadA64_spec (env : Sym64Env) (nodes : List Sym64) (hwf : Sym64Wf nodes)
    (width : MemWidth) (signed : Bool) (dstTy : IntTy) (addrSym : Nat)
    (effects : List A64MachEffect) (raw : UInt64)
    (hfit : width.bits ≤ dstTy.bitWidth) (hraw : maskVal width.asIntTy raw = raw)
    (heffLen : env.effs.length = effects.length) :
    let (n1, effs', id) := irLowerLoadA64 nodes width signed dstTy addrSym effects
    ∃ newEff effVal,
      ArenaExtends nodes n1 ∧ Sym64Wf n1 ∧ effs' = effects ++ [newEff] ∧
      (match newEff with
       | .load64 w s d a =>
           w = width ∧ a = addrSym ∧
           effVal = (if s then maskSf d (sextToU64 w.asIntTy raw) else raw)
       | _ => False) ∧
      evalSym64 { env with effs := env.effs ++ [effVal] } n1 id =
        some (if signed then maskVal dstTy (sextToU64 width.asIntTy raw) else maskVal dstTy raw) := by
  have hfit_mask : maskVal dstTy raw = raw := by
    have : width.asIntTy.bitWidth ≤ dstTy.bitWidth := by
      cases width <;> simp [MemWidth.bits, MemWidth.asIntTy, IntTy.bitWidth] at hfit ⊢ <;> omega
    rw [← hraw]; exact maskVal_maskVal_le width.asIntTy dstTy raw this
  have heff_get : ∀ {n1 : List Sym64} {id : Nat},
      n1[id]? = some (.eff effects.length) →
      ∀ (v : UInt64), evalSym64 { env with effs := env.effs ++ [v] } n1 id = some v := by
    intro n1 id hg v
    rw [evalSym64_eff_eq _ hg, ← heffLen]; simp
  dsimp only [irLowerLoadA64]
  cases width with
  | byte =>
      by_cases hs : (signed && decide (dstTy.bitWidth > 8)) = true
      · rw [ite_eq_left hs]
        obtain ⟨hsTrue, hgt8⟩ := Bool.and_eq_true _ _ |>.mp hs
        simp only [decide_eq_true_eq] at hgt8
        obtain ⟨he1, hw1, _, hg1⟩ := intern64_spec nodes (.eff effects.length) hwf trivial
        by_cases h16 : (dstTy.bitWidth == 16) = true
        · rw [ite_eq_left h16]
          have hbw16 : dstTy.bitWidth = 16 := beq_iff_eq.mp h16
          have hdst32 : dstTy.is64 = false := by cases dstTy <;> simp [IntTy.bitWidth] at hbw16 <;> rfl
          let ev := maskSf dstTy.is64 (sextToU64 .u8 raw)
          have hlt32 : ev.toNat < 2 ^ 32 := by
            dsimp only [ev]; rw [hdst32]; exact maskVal_lt .u32 _
          obtain ⟨he2, hw2, hm2⟩ := maskSym64_spec { env with effs := env.effs ++ [ev] } _ hw1 dstTy _ ev hdst32 (heff_get hg1 ev) hlt32
          refine ⟨.load64 .byte true dstTy.is64 addrSym, ev, he1.trans he2, hw2, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
          rw [hm2, hsTrue]; congr 1
          simp only [ev, hdst32, maskSf, MemWidth.asIntTy]
          exact maskVal_maskVal_ge .u32 dstTy _ (by cases dstTy <;> simp [IntTy.bitWidth] at hbw16 ⊢)
        · rw [ite_eq_right h16]
          let ev := maskSf dstTy.is64 (sextToU64 .u8 raw)
          refine ⟨.load64 .byte true dstTy.is64 addrSym, ev, he1, hw1, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
          rw [heff_get hg1 ev, hsTrue]; congr 1
          cases dstTy <;> simp only [IntTy.bitWidth, IntTy.is64, ev, maskSf, MemWidth.asIntTy] at hgt8 h16 ⊢
          all_goals first
            | contradiction
            | exact (maskVal_u64_id _ rfl _).symm
            | exact (maskVal_eq_of_width_eq (ty1 := _) (ty2 := .u32) rfl _).symm
            | rfl
      · rw [ite_eq_right hs]
        obtain ⟨he1, hw1, _, hg1⟩ := intern64_spec nodes (.eff effects.length) hwf trivial
        refine ⟨.load64 .byte false false addrSym, raw, he1, hw1, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
        rw [heff_get hg1 raw]; congr 1
        cases signed
        · exact hfit_mask.symm
        · simp only [↓reduceIte, MemWidth.asIntTy]
          have hbw8 : dstTy.bitWidth = 8 := by
            cases dstTy <;> simp [MemWidth.bits, IntTy.bitWidth] at hfit hs ⊢ <;> omega
          have heq := maskVal_eq_of_width_eq (ty1 := dstTy) (ty2 := .u8) hbw8
          rw [heq, maskVal_sextToU64, show maskVal .u8 raw = raw from hraw]
  | half =>
      by_cases hs : (signed && decide (dstTy.bitWidth > 16)) = true
      · rw [ite_eq_left hs]
        obtain ⟨hsTrue, hgt16⟩ := Bool.and_eq_true _ _ |>.mp hs
        simp only [decide_eq_true_eq] at hgt16
        obtain ⟨he1, hw1, _, hg1⟩ := intern64_spec nodes (.eff effects.length) hwf trivial
        let ev := maskSf dstTy.is64 (sextToU64 .u16 raw)
        refine ⟨.load64 .half true dstTy.is64 addrSym, ev, he1, hw1, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
        rw [heff_get hg1 ev, hsTrue]; congr 1
        cases dstTy <;> simp only [IntTy.bitWidth, IntTy.is64, ev, maskSf, MemWidth.asIntTy] at hgt16 ⊢
        all_goals first
          | contradiction
          | exact (maskVal_u64_id _ rfl _).symm
          | exact (maskVal_eq_of_width_eq (ty1 := _) (ty2 := .u32) rfl _).symm
          | rfl
      · rw [ite_eq_right hs]
        obtain ⟨he1, hw1, _, hg1⟩ := intern64_spec nodes (.eff effects.length) hwf trivial
        refine ⟨.load64 .half false false addrSym, raw, he1, hw1, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
        rw [heff_get hg1 raw]; congr 1
        cases signed
        · exact hfit_mask.symm
        · simp only [↓reduceIte, MemWidth.asIntTy]
          have hbw16 : dstTy.bitWidth = 16 := by
            cases dstTy <;> simp [MemWidth.bits, IntTy.bitWidth] at hfit hs ⊢ <;> omega
          have heq := maskVal_eq_of_width_eq (ty1 := dstTy) (ty2 := .u16) hbw16
          rw [heq, maskVal_sextToU64, show maskVal .u16 raw = raw from hraw]
  | word =>
      obtain ⟨he1, hw1, _, hg1⟩ := intern64_spec nodes (.eff effects.length) hwf trivial
      let se := signed && dstTy.is64
      let ev := if se then maskSf se (sextToU64 .u32 raw) else raw
      refine ⟨.load64 .word se se addrSym, ev, he1, hw1, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
      rw [heff_get hg1 ev]; congr 1
      cases signed
      · simp [se, ev, hfit_mask]
      · cases h64 : dstTy.is64
        · have hbw32 : dstTy.bitWidth = 32 := by
            cases dstTy <;> simp [MemWidth.bits, IntTy.is64, IntTy.bitWidth] at hfit h64 ⊢ <;> omega
          simp only [se, ev, h64, Bool.and_false, Bool.false_eq_true, ↓reduceIte, MemWidth.asIntTy]
          rw [maskVal_eq_of_width_eq (ty1 := dstTy) (ty2 := .u32) hbw32, maskVal_sextToU64, show maskVal .u32 raw = raw from hraw]
        · simp only [se, ev, h64, Bool.and_true, ↓reduceIte, maskSf, MemWidth.asIntTy]
          exact (maskVal_u64_id dstTy h64 _).symm
  | dword =>
      obtain ⟨he1, hw1, _, hg1⟩ := intern64_spec nodes (.eff effects.length) hwf trivial
      refine ⟨.load64 .dword false true addrSym, raw, he1, hw1, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
      rw [heff_get hg1 raw]; congr 1
      have h64 : dstTy.is64 = true := by
        cases dstTy <;> simp [MemWidth.bits, IntTy.bitWidth, IntTy.is64] at hfit ⊢
      cases signed
      · exact hfit_mask.symm
      · have hdstEq : maskVal dstTy (sextToU64 .u64 raw) = sextToU64 .u64 raw := maskVal_u64_id dstTy h64 _
        have hs64 : sextToU64 .u64 raw = raw := by
          unfold sextToU64; dsimp only
          rw [show IntTy.u64.mask = 0xFFFFFFFFFFFFFFFF from rfl, u64_and_all_ones,
              show (~~~(0xFFFFFFFFFFFFFFFF : UInt64)) = 0 by decide]
          split <;> simp only [u64_or_zero]
        show raw = maskVal dstTy (sextToU64 .u64 raw)
        rw [hdstEq, hs64]

/-- Relational invariant tying `MiniIR v2` runtime `env` to `IrLowerStateA64`. -/
def IrEnvRelA64 (f : FunctionV2) (nodes : List Sym64) (params effs : List UInt64)
    (memBase : UInt64) (env : List UInt64) (st : IrLowerStateA64) : Prop :=
  env.length = f.valueTypes.length ∧
  st.valSym.length = f.valueTypes.length ∧
  st.valDef.length = f.valueTypes.length ∧
  effs.length = st.effects.length ∧
  (∀ id, id < f.valueTypes.length →
    match st.valDef[id]?, st.valSym[id]?, env[id]?, f.valueTypes[id]? with
    | some true, some sym, some v, some ty =>
        evalSym64 ⟨params, effs, memBase⟩ nodes sym = some v ∧ maskVal ty v = v
    | _, _, _, _ => True)

theorem irEnvRelA64_ext {f : FunctionV2} {n1 n2 : List Sym64} {params effs : List UInt64}
    {memBase : UInt64} {env : List UInt64} {st : IrLowerStateA64}
    (hext : ArenaExtends n1 n2) (hrel : IrEnvRelA64 f n1 params effs memBase env st) :
    IrEnvRelA64 f n2 params effs memBase env st := by
  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, fun id hid => ?_⟩
  have h := hrel.2.2.2.2 id hid
  cases hdef : st.valDef[id]? <;> cases hsym : st.valSym[id]? <;>
    cases henv : env[id]? <;> cases hty : f.valueTypes[id]? <;>
    simp only [hdef, hsym, henv, hty] at h ⊢
  all_goals try trivial
  rename_i b _ _ _
  cases b
  · trivial
  · exact ⟨evalSym64_ext _ hext h.1, h.2⟩

theorem irEnvRelA64_get {f : FunctionV2} {nodes : List Sym64} {params effs : List UInt64}
    {memBase : UInt64} {env : List UInt64} {st : IrLowerStateA64}
    (hrel : IrEnvRelA64 f nodes params effs memBase env st)
    {id sym : Nat} {v : UInt64} {ty : IntTy}
    (hdef : st.valDef[id]? = some true) (hsym : st.valSym[id]? = some sym)
    (henv : env[id]? = some v) (hty : f.valueTypes[id]? = some ty) :
    evalSym64 ⟨params, effs, memBase⟩ nodes sym = some v ∧ maskVal ty v = v := by
  have hlt := lt_length_of_getElem?_some hty
  have h := hrel.2.2.2.2 id hlt
  simp only [hdef, hsym, henv, hty] at h
  exact h

theorem gatherSyms_eval {f : FunctionV2} {nodes : List Sym64} {params effs : List UInt64}
    {memBase : UInt64} {env : List UInt64} {st : IrLowerStateA64}
    (hrel : IrEnvRelA64 f nodes params effs memBase env st) :
    ∀ {ids syms : List Nat} {vals : List UInt64},
      gatherSyms st.valSym st.valDef ids = some syms →
      gatherArgs env ids = .ok vals →
      syms.length = vals.length ∧
      ∀ i (hi : i < syms.length), ∃ v,
        evalSym64 ⟨params, effs, memBase⟩ nodes syms[i] = some v ∧ vals[i]? = some v
  | [], _, _, hg, ha => by
      simp [gatherSyms] at hg; simp [gatherArgs] at ha; subst hg; subst ha; exact ⟨rfl, fun _ hi => by cases hi⟩
  | id :: rest, syms, vals, hg, ha => by
      simp only [gatherSyms] at hg
      cases hs : st.valSym[id]? with
      | none => simp [hs] at hg
      | some s =>
          cases hd : st.valDef[id]? with
          | none => simp [hs, hd] at hg
          | some b =>
              cases b
              · simp [hs, hd] at hg
              · simp only [hs, hd] at hg
                cases hgr : gatherSyms st.valSym st.valDef rest with
                | none => simp [hgr] at hg
                | some stail =>
                    simp only [hgr, Option.some.injEq] at hg; subst hg
                    simp only [gatherArgs] at ha
                    cases hv : env[id]? with
                    | none => simp [hv] at ha
                    | some v =>
                        simp only [hv] at ha
                        cases har : gatherArgs env rest with
                        | error _ => simp [har] at ha
                        | ok vtail =>
                            simp only [har, Except.ok.injEq] at ha; subst ha
                            have hlt := lt_length_of_getElem?_some hv
                            rw [hrel.1] at hlt
                            have ⟨ty, hty⟩ : ∃ ty, f.valueTypes[id]? = some ty :=
                              ⟨f.valueTypes[id], List.getElem?_eq_getElem hlt⟩
                            have ⟨heval, _⟩ := irEnvRelA64_get hrel hd hs hv hty
                            have ⟨hlen, hall⟩ := gatherSyms_eval hrel hgr har
                            refine ⟨by simp [hlen], fun i hi => ?_⟩
                            cases i with
                            | zero => exact ⟨v, heval, rfl⟩
                            | succ j => exact hall j (Nat.lt_of_succ_lt_succ hi)

private theorem irEnvRelA64_set {f : FunctionV2} {nodes n2 : List Sym64}
    {params effs effs2 : List UInt64} {memBase : UInt64} {env : List UInt64}
    {st : IrLowerStateA64} {dst sym : Nat} {val : UInt64} {ty : IntTy} {extraEffs : List A64MachEffect}
    (hext : ArenaExtends nodes n2)
    (heffs : effs2.length = (st.effects ++ extraEffs).length)
    (hpref : ∃ extra, effs2 = effs ++ extra)
    (hrel : IrEnvRelA64 f nodes params effs memBase env st)
    (hty : f.valueTypes[dst]? = some ty)
    (hval : evalSym64 ⟨params, effs2, memBase⟩ n2 sym = some val)
    (hmask : maskVal ty val = val) :
    IrEnvRelA64 f n2 params effs2 memBase (env.set dst val)
      { valSym := st.valSym.set dst sym
        valDef := st.valDef.set dst true
        effects := st.effects ++ extraEffs } := by
  obtain ⟨extra, rfl⟩ := hpref
  refine ⟨by rw [List.length_set, hrel.1], by rw [List.length_set, hrel.2.1],
    by rw [List.length_set, hrel.2.2.1], heffs, fun id hid => ?_⟩
  by_cases he : id = dst
  · subst he; simp [hty, hval, hmask, show id < env.length by rw [hrel.1]; exact hid,
      show id < st.valSym.length by rw [hrel.2.1]; exact hid,
      show id < st.valDef.length by rw [hrel.2.2.1]; exact hid]
  · simp only [List.getElem?_set_ne (Ne.symm he)]
    have h := hrel.2.2.2.2 id hid
    cases hdef : st.valDef[id]? <;> cases hsym : st.valSym[id]? <;>
      cases henv : env[id]? <;> cases hty' : f.valueTypes[id]? <;>
      simp only [hdef, hsym, henv, hty'] at h ⊢
    all_goals try trivial
    rename_i b _ _ _
    cases b
    · trivial
    · exact ⟨evalSym64_eff_append ⟨params, effs, memBase⟩ n2 extra (evalSym64_ext _ hext h.1), h.2⟩

/-- Per-instruction typing/well-formedness extracted from `validateBlockInstrs`. -/
def InstrWfA64 (f : FunctionV2) : InstrV2 → Prop
  | .const dst ty _ => f.valueTypes[dst]? = some ty
  | .copy dst src =>
      ∃ ty, f.valueTypes[dst]? = some ty ∧ f.valueTypes[src]? = some ty
  | .binary dst op opTy lhs rhs =>
      f.valueTypes[lhs]? = some opTy ∧
      f.valueTypes[rhs]? = some opTy ∧
      f.valueTypes[dst]? = some (op.resultTy opTy)
  | .cast dst op srcTy dstTy src =>
      castOpValid op srcTy dstTy = true ∧
      f.valueTypes[src]? = some srcTy ∧
      f.valueTypes[dst]? = some dstTy
  | .load dst width _ dstTy addr =>
      f.valueTypes[addr]? = some .u32 ∧
      width.bits ≤ dstTy.bitWidth ∧
      f.valueTypes[dst]? = some dstTy
  | .store width addr val =>
      f.valueTypes[addr]? = some .u32 ∧
      ∃ vty, f.valueTypes[val]? = some vty ∧ width.bits ≤ vty.bitWidth
  | .call dst callee _ =>
      ∃ dt, f.valueTypes[dst]? = some dt ∧ callee = callee

/-- Extract `InstrWfA64` for every instruction from `validateBlockInstrs`. -/
theorem validateBlockInstrs_wf {m : ModuleV2} {f : FunctionV2} :
    ∀ {instrs : List InstrV2} {defG defB defG' defB' : List Bool},
      validateBlockInstrs m f instrs defG defB = some (defG', defB') →
      ∀ ins ∈ instrs, InstrWfA64 f ins
  | [], _, _, _, _, _ => by intro _ hm; cases hm
  | instr :: rest, defG, defB, defG', defB', hv => by
      simp only [validateBlockInstrs] at hv
      split at hv; · cases hv
      have hhead : InstrWfA64 f instr ∧ ∃ dG1 dB1, validateBlockInstrs m f rest dG1 dB1 = some (defG', defB') := by
        cases instr with
        | const dst ty val =>
            dsimp only at hv
            cases hd : defG[dst]? with
            | none => simp [hd] at hv
            | some b => cases b
                        · cases ht : f.valueTypes[dst]? with
                          | none => simp [hd, ht] at hv
                          | some dt =>
                              simp only [hd, ht] at hv
                              by_cases he : (dt == ty) = true
                              · simp only [he, ↓reduceIte] at hv
                                exact ⟨by dsimp only [InstrWfA64]; rw [ht]; exact congrArg some (beq_iff_eq.mp he), _, _, hv⟩
                              · simp only [he] at hv; cases hv
                        · simp [hd] at hv
        | copy dst src =>
            dsimp only at hv
            cases hd : defG[dst]? with
            | none => simp [hd] at hv
            | some b => cases b
                        · cases hb : defB[src]? with
                          | none => simp [hd, hb] at hv
                          | some b2 => cases b2
                                       · simp [hd, hb] at hv
                                       · cases hdt : f.valueTypes[dst]? with
                                         | none => simp [hd, hb, hdt] at hv
                                         | some dt =>
                                             cases hst : f.valueTypes[src]? with
                                             | none => simp [hd, hb, hdt, hst] at hv
                                             | some st =>
                                                 simp only [hd, hb, hdt, hst] at hv
                                                 by_cases he : (dt == st) = true
                                                 · simp only [he, ↓reduceIte] at hv
                                                   exact ⟨⟨dt, hdt, by rw [hst, ← beq_iff_eq.mp he]⟩, _, _, hv⟩
                                                 · simp only [he] at hv; cases hv
                        · simp [hd] at hv
        | binary dst op opTy lhs rhs =>
            dsimp only at hv
            cases hd : defG[dst]? with
            | none => simp [hd] at hv
            | some b => cases b
                        · cases hl : defB[lhs]? with
                          | none => simp [hd, hl] at hv
                          | some bl => cases bl
                                       · simp [hd, hl] at hv
                                       · cases hr : defB[rhs]? with
                                         | none => simp [hd, hl, hr] at hv
                                         | some br => cases br
                                                      · simp [hd, hl, hr] at hv
                                                      · cases hdt : f.valueTypes[dst]? with
                                                        | none => simp [hd, hl, hr, hdt] at hv
                                                        | some dt =>
                                                            cases hlt : f.valueTypes[lhs]? with
                                                            | none => simp [hd, hl, hr, hdt, hlt] at hv
                                                            | some lt =>
                                                                cases hrt : f.valueTypes[rhs]? with
                                                                | none => simp [hd, hl, hr, hdt, hlt, hrt] at hv
                                                                | some rt =>
                                                                    simp only [hd, hl, hr, hdt, hlt, hrt] at hv
                                                                    by_cases he : (lt == opTy && rt == opTy && dt == op.resultTy opTy) = true
                                                                    · simp only [he, ↓reduceIte] at hv
                                                                      obtain ⟨h12, h3⟩ := Bool.and_eq_true _ _ |>.mp he
                                                                      obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h12
                                                                      exact ⟨⟨by rw [hlt, beq_iff_eq.mp h1], by rw [hrt, beq_iff_eq.mp h2], by rw [hdt, beq_iff_eq.mp h3]⟩, _, _, hv⟩
                                                                    · simp only [he] at hv; cases hv
                        · simp [hd] at hv
        | cast dst op srcTy dstTy src =>
            dsimp only at hv
            cases hd : defG[dst]? with
            | none => simp [hd] at hv
            | some b => cases b
                        · cases hs : defB[src]? with
                          | none => simp [hd, hs] at hv
                          | some bs => cases bs
                                       · simp [hd, hs] at hv
                                       · cases hdt : f.valueTypes[dst]? with
                                         | none => simp [hd, hs, hdt] at hv
                                         | some dt =>
                                             cases hst : f.valueTypes[src]? with
                                             | none => simp [hd, hs, hdt, hst] at hv
                                             | some st =>
                                                 simp only [hd, hs, hdt, hst] at hv
                                                 by_cases he : (castOpValid op srcTy dstTy && st == srcTy && dt == dstTy) = true
                                                 · simp only [he, ↓reduceIte] at hv
                                                   obtain ⟨h12, h3⟩ := Bool.and_eq_true _ _ |>.mp he
                                                   obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h12
                                                   exact ⟨⟨h1, by rw [hst, beq_iff_eq.mp h2], by rw [hdt, beq_iff_eq.mp h3]⟩, _, _, hv⟩
                                                 · simp only [he] at hv; cases hv
                        · simp [hd] at hv
        | load dst width signed dstTy addr =>
            dsimp only at hv
            split at hv; · cases hv
            cases hd : defG[dst]? with
            | none => simp [hd] at hv
            | some b => cases b
                        · cases ha : defB[addr]? with
                          | none => simp [hd, ha] at hv
                          | some ba => cases ba
                                       · simp [hd, ha] at hv
                                       · cases hdt : f.valueTypes[dst]? with
                                         | none => simp [hd, ha, hdt] at hv
                                         | some dt =>
                                             cases hat : f.valueTypes[addr]? with
                                             | none => simp [hd, ha, hdt, hat] at hv
                                             | some aty =>
                                                 simp only [hd, ha, hdt, hat] at hv
                                                 by_cases he : (aty == .u32 && decide (width.bits ≤ dstTy.bitWidth) && dt == dstTy) = true
                                                 · simp only [he, ↓reduceIte] at hv
                                                   obtain ⟨h12, h3⟩ := Bool.and_eq_true _ _ |>.mp he
                                                   obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h12
                                                   exact ⟨⟨by rw [hat, beq_iff_eq.mp h1], decide_eq_true_eq.mp h2, by rw [hdt, beq_iff_eq.mp h3]⟩, _, _, hv⟩
                                                 · simp only [he] at hv; cases hv
                        · simp [hd] at hv
        | store width addr val =>
            dsimp only at hv
            split at hv; · cases hv
            cases ha : defB[addr]? with
            | none => simp [ha] at hv
            | some ba => cases ba
                         · simp [ha] at hv
                         · cases hvv : defB[val]? with
                           | none => simp [ha, hvv] at hv
                           | some bv => cases bv
                                        · simp [ha, hvv] at hv
                                        · cases hat : f.valueTypes[addr]? with
                                          | none => simp [ha, hvv, hat] at hv
                                          | some aty =>
                                              cases hvt : f.valueTypes[val]? with
                                              | none => simp [ha, hvv, hat, hvt] at hv
                                              | some vty =>
                                                  simp only [ha, hvv, hat, hvt] at hv
                                                  by_cases he : (aty == .u32 && decide (width.bits ≤ vty.bitWidth)) = true
                                                  · simp only [he, ↓reduceIte] at hv
                                                    obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp he
                                                    exact ⟨⟨by rw [hat, beq_iff_eq.mp h1], vty, hvt, decide_eq_true_eq.mp h2⟩, _, _, hv⟩
                                                  · simp only [he] at hv; cases hv
        | call dst callee args =>
            dsimp only at hv
            cases hd : defG[dst]? with
            | none => simp [hd] at hv
            | some b => cases b
                        · simp only [hd] at hv
                          by_cases hc : checkCallArgs m f defB callee args dst = true
                          · simp only [hc, ↓reduceIte] at hv
                            unfold checkCallArgs at hc
                            cases hcf : m.functions[callee]? with
                            | none => simp [hcf] at hc
                            | some cf =>
                                cases hdt : f.valueTypes[dst]? with
                                | none => simp [hcf, hdt] at hc
                                | some dt => exact ⟨⟨dt, hdt, rfl⟩, _, _, hv⟩
                          · simp only [hc] at hv; cases hv
                        · simp [hd] at hv
      intro ins hins
      rcases List.mem_cons.mp hins with rfl | hmem
      · exact hhead.1
      · obtain ⟨_, _, hrest⟩ := hhead.2
        exact validateBlockInstrs_wf hrest ins hmem

/-- Every call return value produced by `evalV2Core` is already canonical for `cf.retTy`. -/
theorem evalV2Core_ret_canonical {m : ModuleV2} :
    ∀ (fuel : Nat) (mem : List UInt8) (t : EvalTarget) (rv : UInt64) (mem' : List UInt8) (rem : Nat)
      {fi : Nat} {cf : FunctionV2},
      (match t with | .block fi' _ _ => fi' | .instrs fi' _ _ _ => fi') = fi →
      m.functions[fi]? = some cf →
      evalV2Core m fuel mem t = .ok (rv, mem', rem) →
      maskVal cf.retTy rv = rv := by
  have go_instrs : ∀ (fuel : Nat)
      (ih : ∀ f', f' < fuel → ∀ (mem : List UInt8) (t : EvalTarget) (rv : UInt64) (mem' : List UInt8) (rem : Nat)
              {fi : Nat} {cf : FunctionV2},
              (match t with | .block fi' _ _ => fi' | .instrs fi' _ _ _ => fi') = fi →
              m.functions[fi]? = some cf →
              evalV2Core m f' mem t = .ok (rv, mem', rem) →
              maskVal cf.retTy rv = rv)
      {fi bi : Nat} {cf : FunctionV2} {mem mem' : List UInt8}
      {rv : UInt64} {rem : Nat} (hf : m.functions[fi]? = some cf),
      ∀ (remI : List InstrV2) (env : List UInt64),
        evalV2Core m fuel mem (.instrs fi bi remI env) = .ok (rv, mem', rem) →
        maskVal cf.retTy rv = rv := by
    intro fuel ih fi bi cf mem mem' rv rem hf remI
    induction remI generalizing mem with
    | nil =>
        intro env hev
        rw [evalV2Core] at hev; simp only [hf] at hev
        cases hbl : cf.blocks[bi]? with
        | none => simp [hbl] at hev
        | some b =>
            simp only [hbl] at hev
            cases htm : b.term with
            | ret val =>
                simp only [htm] at hev
                cases hv : env[val]? with
                | none => simp [hv] at hev
                | some v => simp [hv] at hev; obtain ⟨rfl, _, _⟩ := hev; exact maskVal_idemp _ _
            | trap => simp [htm] at hev
            | jump target args =>
                simp only [htm] at hev
                cases fuel with
                | zero => simp at hev
                | succ k =>
                    cases htb : cf.blocks[target]? with
                    | none => simp [htb] at hev
                    | some tb =>
                        cases hg : gatherArgs env args with
                        | error _ => simp [htb, hg] at hev
                        | ok na =>
                            cases hb : bindParams cf.valueTypes.length cf.valueTypes tb.params na with
                            | error _ => simp [htb, hg, hb] at hev
                            | ok ne =>
                                simp only [htb, hg, hb] at hev
                                exact ih k (Nat.lt_succ_self k) mem (.block fi target ne) rv mem' rem rfl hf hev
            | brIf cond tt ta et ea =>
                simp only [htm] at hev
                cases fuel with
                | zero => simp at hev
                | succ k =>
                    cases hc : env[cond]? with
                    | none => simp [hc] at hev
                    | some cv =>
                        simp only [hc] at hev
                        cases hcv : (cv != 0) <;> simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hev
                        · cases htb : cf.blocks[et]? with
                          | none => simp [htb] at hev
                          | some tb =>
                              cases hg : gatherArgs env ea with
                              | error _ => simp [htb, hg] at hev
                              | ok na =>
                                  cases hb : bindParams cf.valueTypes.length cf.valueTypes tb.params na with
                                  | error _ => simp [htb, hg, hb] at hev
                                  | ok ne => simp only [htb, hg, hb] at hev; exact ih k (Nat.lt_succ_self k) mem (.block fi _ ne) rv mem' rem rfl hf hev
                        · cases htb : cf.blocks[tt]? with
                          | none => simp [htb] at hev
                          | some tb =>
                              cases hg : gatherArgs env ta with
                              | error _ => simp [htb, hg] at hev
                              | ok na =>
                                  cases hb : bindParams cf.valueTypes.length cf.valueTypes tb.params na with
                                  | error _ => simp [htb, hg, hb] at hev
                                  | ok ne => simp only [htb, hg, hb] at hev; exact ih k (Nat.lt_succ_self k) mem (.block fi _ ne) rv mem' rem rfl hf hev
    | cons instr rest ihR =>
        intro env hev
        rw [evalV2Core.eq_def] at hev; dsimp only at hev
        cases instr with
        | const dst ty val =>
            dsimp only at hev; split at hev
            · exact ihR _ hev
            · cases hev
        | copy dst src =>
            dsimp only at hev; cases h : env[src]? with
            | none => simp [h] at hev
            | some v =>
                simp only [h] at hev; split at hev
                · exact ihR _ hev
                · cases hev
        | binary dst op opTy lhs rhs =>
            dsimp only at hev; cases h1 : env[lhs]? with
            | none => simp [h1] at hev
            | some a =>
                cases h2 : env[rhs]? with
                | none => simp [h1, h2] at hev
                | some b =>
                    simp only [h1, h2] at hev; split at hev
                    · exact ihR _ hev
                    · cases hev
        | cast dst op srcTy dstTy src =>
            dsimp only at hev; cases h : env[src]? with
            | none => simp [h] at hev
            | some v =>
                simp only [h] at hev; split at hev
                · exact ihR _ hev
                · cases hev
        | load dst width signed dstTy addr =>
            dsimp only at hev; cases h : env[addr]? with
            | none => simp [h] at hev
            | some av =>
                simp only [h] at hev; split at hev
                · cases hl : memLoadLE mem av.toUInt32 width with
                  | error _ => simp [hl] at hev
                  | ok _ => simp only [hl] at hev; exact ihR _ hev
                · cases hev
        | store width addr val =>
            dsimp only at hev; cases h1 : env[addr]? with
            | none => simp [h1] at hev
            | some av =>
                cases h2 : env[val]? with
                | none => simp [h1, h2] at hev
                | some vv =>
                    simp only [h1, h2] at hev
                    cases hs : memStoreLE mem av.toUInt32 width vv with
                    | error _ => simp [hs] at hev
                    | ok _ => simp only [hs] at hev; exact ihR _ hev
        | call dst callee args =>
            dsimp only at hev; split at hev
            · cases hg : gatherArgs env args with
              | error _ => simp [hg] at hev
              | ok ca =>
                  simp only [hg] at hev
                  cases fuel with
                  | zero => simp at hev
                  | succ k =>
                      cases hcf : m.functions[callee]? with
                      | none => simp [hcf] at hev
                      | some cfn =>
                          cases hcb : cfn.blocks[0]? with
                          | none => simp [hcf, hcb] at hev
                          | some cb0 =>
                              cases hbp : bindParams cfn.valueTypes.length cfn.valueTypes cb0.params ca with
                              | error _ => simp [hcf, hcb, hbp] at hev
                              | ok cenv =>
                                  simp only [hcf, hcb, hbp] at hev
                                  cases hcall : evalV2Core m k mem (.block callee 0 cenv) with
                                  | error _ => simp [hcall] at hev
                                  | ok res =>
                                      simp only [hcall] at hev
                                      exact ih (min res.2.2 k) (Nat.lt_succ_of_le (Nat.min_le_right _ _))
                                        res.2.1 (.instrs fi bi rest (env.set dst res.1)) rv mem' rem rfl hf hev
            · cases hev
  intro fuel
  refine Nat.strongRecOn fuel fun fuel ih mem t rv mem' rem fi cf hfi hf hev => ?_
  cases t with
  | block fi' bi env =>
      subst hfi; rw [evalV2Core] at hev; simp only [hf] at hev
      cases hbl : cf.blocks[bi]? with
      | none => simp [hbl] at hev
      | some b => simp only [hbl] at hev; exact go_instrs fuel ih hf b.instrs env hev
  | instrs fi' bi remI env =>
      subst hfi; exact go_instrs fuel ih hf remI env hev

theorem bindIrBlockParamsA64_sim {f : FunctionV2} {nodes nodesEnd : List Sym64}
    {memBase : UInt64} {params : List Nat} {vals : List UInt64} {env : List UInt64}
    {st0 st1 : IrLowerStateA64}
    (hwf : Sym64Wf nodes)
    (hrel0 : IrEnvRelA64 f nodes vals [] memBase env st0)
    (hcanon : ∀ (i : Nat) p ty v, params[i]? = some p → f.valueTypes[p]? = some ty →
      vals[i]? = some v → maskVal ty v = v)
    (hbind : bindIrBlockParamsA64 f.valueTypes.length nodes params 0 st0 = some (nodesEnd, st1)) :
    ∀ (envOut : List UInt64),
      params.length = vals.length →
      bindParams.go f.valueTypes params vals env = .ok envOut →
      ArenaExtends nodes nodesEnd ∧ Sym64Wf nodesEnd ∧
      IrEnvRelA64 f nodesEnd vals [] memBase envOut st1 := by
  have hgen : ∀ (ps : List Nat) (vs : List UInt64) (pIdx : Nat) (ns nsEnd : List Sym64)
      (s sEnd : IrLowerStateA64) (e eOut : List UInt64),
      Sym64Wf ns →
      IrEnvRelA64 f ns vals [] memBase e s →
      (∀ (j : Nat) (hj : j < vs.length), vals[pIdx + j]? = some vs[j]) →
      (∀ (j : Nat) p ty v, ps[j]? = some p → f.valueTypes[p]? = some ty → vs[j]? = some v → maskVal ty v = v) →
      bindIrBlockParamsA64 f.valueTypes.length ns ps pIdx s = some (nsEnd, sEnd) →
      bindParams.go f.valueTypes ps vs e = .ok eOut →
      ArenaExtends ns nsEnd ∧ Sym64Wf nsEnd ∧
      IrEnvRelA64 f nsEnd vals [] memBase eOut sEnd := by
    intro ps
    induction ps with
    | nil =>
        intro vs pIdx ns nsEnd s sEnd e eOut hw hr _ _ hb hg
        cases vs with
        | cons _ _ => simp [bindParams.go] at hg
        | nil =>
            simp [bindIrBlockParamsA64] at hb; obtain ⟨rfl, rfl⟩ := hb
            simp [bindParams.go] at hg; subst hg
            exact ⟨ArenaExtends.refl _, hw, hr⟩
    | cons p rest ih =>
        intro vs pIdx ns nsEnd s sEnd e eOut hw hr hvals hc hb hg
        cases vs with
        | nil => simp [bindParams.go] at hg
        | cons v vrest =>
            simp only [bindIrBlockParamsA64] at hb
            by_cases hbd : (p < f.valueTypes.length && p < s.valSym.length && p < s.valDef.length) = true
            · simp only [hbd, ↓reduceIte] at hb
              simp only [bindParams.go] at hg
              have hpe : p < e.length := by
                have h1 := (Bool.and_eq_true _ _ |>.mp hbd).1
                have h2 := (Bool.and_eq_true _ _ |>.mp h1).1
                rw [hr.1]; exact decide_eq_true_eq.mp h2
              rw [ite_eq_left hpe] at hg
              cases hty : f.valueTypes[p]? with
              | none => simp [hty] at hg
              | some ty =>
                  simp only [hty] at hg
                  obtain ⟨he1, hw1, _, hget1⟩ := intern64_spec ns (.param pIdx) hw trivial
                  have hv0 : vals[pIdx]? = some v := by simpa using hvals 0 (Nat.zero_lt_succ _)
                  have hev : evalSym64 ⟨vals, [], memBase⟩ (intern64 ns (.param pIdx)).1 (intern64 ns (.param pIdx)).2 = some v := by
                    rw [evalSym64_param_eq _ hget1]; exact hv0
                  have hmv : maskVal ty v = v := hc 0 p ty v rfl hty rfl
                  rw [hmv] at hg
                  have hr1 : IrEnvRelA64 f (intern64 ns (.param pIdx)).1 vals [] memBase (e.set p v)
                      { valSym := s.valSym.set p (intern64 ns (.param pIdx)).2
                        valDef := s.valDef.set p true
                        effects := s.effects } := by
                    simpa using irEnvRelA64_set (extraEffs := []) he1
                      (by simpa using hr.2.2.2.1) ⟨[], by simp⟩ hr hty hev hmv
                  obtain ⟨he2, hw2, hr2⟩ := ih vrest (pIdx + 1) _ nsEnd _ sEnd (e.set p v) eOut hw1 hr1
                    (fun j hj => by
                      have h := hvals (j + 1) (Nat.succ_lt_succ hj)
                      rwa [show pIdx + (j + 1) = (pIdx + 1) + j by omega] at h)
                    (fun j p' ty' v' hp ht hv => hc (j + 1) p' ty' v' hp ht hv)
                    hb hg
                  exact ⟨he1.trans he2, hw2, hr2⟩
            · simp only [hbd] at hb; cases hb
  intro envOut _ hg
  exact hgen params vals 0 nodes nodesEnd st0 st1 env envOut hwf hrel0
    (fun j hj => by rw [Nat.zero_add]; exact List.getElem?_eq_getElem hj) hcanon hbind hg

theorem execA64MachEffects_ext {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2}
    {n1 n2 : List Sym64} {params : List UInt64} {memBase : UInt64}
    {effsList : List A64MachEffect} {effs effsEnd : List UInt64}
    {mem memEnd : List UInt8} {fuel fuelEnd : Nat}
    (hext : ArenaExtends n1 n2)
    (h : ExecA64MachEffects fw peakBound m n1 params memBase effsList effs mem fuel effsEnd memEnd fuelEnd) :
    ExecA64MachEffects fw peakBound m n2 params memBase effsList effs mem fuel effsEnd memEnd fuelEnd := by
  induction h with
  | nil effs mem fuel => exact .nil effs mem fuel
  | load64 haddr hload _ ih => exact .load64 (evalSym64_ext _ hext haddr) hload ih
  | store64 haddr hval hstore _ ih =>
      exact .store64 (evalSym64_ext _ hext haddr) (evalSym64_ext _ hext hval) hstore ih
  | call hargs hlen hcallee _ ih =>
      refine .call (fun i hi => ?_) hlen hcallee ih
      obtain ⟨v, hev, hv⟩ := hargs i hi
      exact ⟨v, evalSym64_ext _ hext hev, hv⟩

theorem execA64MachEffectsTrap_ext {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2}
    {n1 n2 : List Sym64} {params : List UInt64} {memBase : UInt64}
    {effsList : List A64MachEffect} {effs : List UInt64} {mem : List UInt8} {fuel : Nat}
    (hext : ArenaExtends n1 n2)
    (h : ExecA64MachEffectsTrap fw peakBound m n1 params memBase effsList effs mem fuel) :
    ExecA64MachEffectsTrap fw peakBound m n2 params memBase effsList effs mem fuel := by
  induction h with
  | callTrap hargs hlen hcallee =>
      refine .callTrap (fun i hi => ?_) hlen hcallee
      obtain ⟨v, hev, hv⟩ := hargs i hi
      exact ⟨v, evalSym64_ext _ hext hev, hv⟩
  | loadStep haddr hload _ ih => exact .loadStep (evalSym64_ext _ hext haddr) hload ih
  | storeStep haddr hval hstore _ ih =>
      exact .storeStep (evalSym64_ext _ hext haddr) (evalSym64_ext _ hext hval) hstore ih
  | callStep hargs hlen hcallee _ ih =>
      refine .callStep (fun i hi => ?_) hlen hcallee ih
      obtain ⟨v, hev, hv⟩ := hargs i hi
      exact ⟨v, evalSym64_ext _ hext hev, hv⟩

private theorem execA64MachEffects_mono_bound {fw : Nat → Nat} {m : ModuleV2}
    {nodes : List Sym64} {params : List UInt64} {memBase : UInt64}
    {effsList : List A64MachEffect} {effs effsEnd : List UInt64}
    {mem memEnd : List UInt8} {fuel fuelEnd : Nat}
    {b1 b2 : Nat} (hle : b1 ≤ b2)
    (h : ExecA64MachEffects fw b1 m nodes params memBase effsList effs mem fuel effsEnd memEnd fuelEnd) :
    ExecA64MachEffects fw b2 m nodes params memBase effsList effs mem fuel effsEnd memEnd fuelEnd := by
  induction h with
  | nil effs mem fuel => exact .nil effs mem fuel
  | load64 haddr hload _ ih => exact .load64 haddr hload ih
  | store64 haddr hval hstore _ ih => exact .store64 haddr hval hstore ih
  | call hargs hlen hcallee _ ih =>
      obtain ⟨cf, cb0, cenv, hf, hb0, hbp, hmk, hcall, hpk⟩ := hcallee
      exact .call hargs hlen ⟨cf, cb0, cenv, hf, hb0, hbp, hmk, hcall, Nat.le_trans hpk hle⟩ ih

theorem execA64MachEffects_append {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2}
    {nodes : List Sym64} {params : List UInt64} {memBase : UInt64}
    {e1 e2 : List A64MachEffect} {effs0 effs1 effs2 : List UInt64}
    {mem0 mem1 mem2 : List UInt8} {fuel0 fuel1 fuel2 : Nat}
    (h1 : ExecA64MachEffects fw peakBound m nodes params memBase e1 effs0 mem0 fuel0 effs1 mem1 fuel1)
    (h2 : ExecA64MachEffects fw peakBound m nodes params memBase e2 effs1 mem1 fuel1 effs2 mem2 fuel2) :
    ExecA64MachEffects fw peakBound m nodes params memBase (e1 ++ e2) effs0 mem0 fuel0 effs2 mem2 fuel2 := by
  induction h1 with
  | nil _ _ _ => exact h2
  | load64 ha hl _ ih => exact .load64 ha hl (ih h2)
  | store64 ha hv hs _ ih => exact .store64 ha hv hs (ih h2)
  | call ha hln hc _ ih => exact .call ha hln hc (ih h2)

theorem execA64MachEffectsTrap_append_right {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2}
    {nodes : List Sym64} {params : List UInt64} {memBase : UInt64}
    {e1 : List A64MachEffect} (e2 : List A64MachEffect) {effs : List UInt64}
    {mem : List UInt8} {fuel : Nat}
    (h : ExecA64MachEffectsTrap fw peakBound m nodes params memBase e1 effs mem fuel) :
    ExecA64MachEffectsTrap fw peakBound m nodes params memBase (e1 ++ e2) effs mem fuel := by
  induction h with
  | callTrap ha hln hc => exact .callTrap ha hln hc
  | loadStep ha hl _ ih => exact .loadStep ha hl ih
  | storeStep ha hv hs _ ih => exact .storeStep ha hv hs ih
  | callStep ha hln hc _ ih => exact .callStep ha hln hc ih

theorem execA64MachEffects_append_trap {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2}
    {nodes : List Sym64} {params : List UInt64} {memBase : UInt64}
    {e1 e2 : List A64MachEffect} {effs0 effs1 : List UInt64}
    {mem0 mem1 : List UInt8} {fuel0 fuel1 : Nat}
    (h1 : ExecA64MachEffects fw peakBound m nodes params memBase e1 effs0 mem0 fuel0 effs1 mem1 fuel1)
    (h2 : ExecA64MachEffectsTrap fw peakBound m nodes params memBase e2 effs1 mem1 fuel1) :
    ExecA64MachEffectsTrap fw peakBound m nodes params memBase (e1 ++ e2) effs0 mem0 fuel0 := by
  induction h1 with
  | nil _ _ _ => exact h2
  | load64 ha hl _ ih => exact .loadStep ha hl (ih h2)
  | store64 ha hv hs _ ih => exact .storeStep ha hv hs (ih h2)
  | call ha hln hc _ ih => exact .callStep ha hln hc (ih h2)

theorem gatherArgs_error_eq (e : List UInt64) :
    ∀ (xs : List Nat) (er : EvalErrorV2), gatherArgs e xs = .error er → er = .internalInvariant
  | [], _, h => by simp [gatherArgs] at h
  | x :: rs, er, h => by
      simp only [gatherArgs] at h
      cases h1 : e[x]? with
      | none => simp [h1] at h; exact h.symm
      | some v =>
          simp only [h1] at h
          cases hg : gatherArgs e rs with
          | error e' => simp [hg] at h; rw [← h]; exact gatherArgs_error_eq e rs e' hg
          | ok vs => simp [hg] at h

private theorem bindParams_go_error_eq (ts : List IntTy) :
    ∀ (ps : List Nat) (vs acc : List UInt64) (er : EvalErrorV2),
      bindParams.go ts ps vs acc = .error er → er = .internalInvariant
  | [], [], _, _, h => by simp [bindParams.go] at h
  | [], _ :: _, _, _, h => by simp [bindParams.go] at h; exact h.symm
  | _ :: _, [], _, _, h => by simp [bindParams.go] at h; exact h.symm
  | p :: pr, v :: vr, acc, er, h => by
      simp only [bindParams.go] at h
      cases ht : ts[p]? with
      | none => simp [ht] at h; exact h.symm
      | some ty =>
          simp only [ht] at h
          split at h
          · exact bindParams_go_error_eq ts pr vr _ er h
          · simp at h; exact h.symm

theorem bindParams_error_eq (n : Nat) (ts : List IntTy) (ps : List Nat) (vs : List UInt64)
    (er : EvalErrorV2) (h : bindParams n ts ps vs = .error er) : er = .internalInvariant := by
  unfold bindParams at h; split at h
  · simp at h; exact h.symm
  · exact bindParams_go_error_eq ts ps vs _ er h

theorem bindIrBlockParamsA64_wf {n : Nat} :
    ∀ {nodes nodesEnd : List Sym64} {params : List Nat} {pi : Nat} {st st1 : IrLowerStateA64},
      Sym64Wf nodes →
      bindIrBlockParamsA64 n nodes params pi st = some (nodesEnd, st1) →
      ArenaExtends nodes nodesEnd ∧ Sym64Wf nodesEnd ∧
      st1.valSym.length = st.valSym.length ∧ st1.valDef.length = st.valDef.length ∧
      st1.effects = st.effects
  | nodes, _, [], _, st, _, hw, hb => by
      simp [bindIrBlockParamsA64] at hb; obtain ⟨rfl, rfl⟩ := hb
      exact ⟨ArenaExtends.refl _, hw, rfl, rfl, rfl⟩
  | nodes, nodesEnd, p :: ps, pi, st, st1, hw, hb => by
      simp only [bindIrBlockParamsA64] at hb
      split at hb
      · obtain ⟨he1, hw1, _, _⟩ := intern64_spec nodes (.param pi) hw trivial
        obtain ⟨he2, hw2, hlenS, hlenD, heff⟩ := bindIrBlockParamsA64_wf hw1 hb
        exact ⟨he1.trans he2, hw2, by simpa [List.length_set] using hlenS,
          by simpa [List.length_set] using hlenD, heff⟩
      · cases hb

private theorem evalV2Core_fuel_le {m : ModuleV2} :
    ∀ (fuel : Nat) (mem : List UInt8) (t : EvalTarget) (rv : UInt64) (mem' : List UInt8) (rem : Nat),
      evalV2Core m fuel mem t = .ok (rv, mem', rem) → rem ≤ fuel := by
  have go : ∀ (fuel : Nat)
      (ih : ∀ f', f' < fuel → ∀ (mem : List UInt8) (t : EvalTarget) (rv : UInt64) (mem' : List UInt8) (rem : Nat),
              evalV2Core m f' mem t = .ok (rv, mem', rem) → rem ≤ f')
      (fi bi : Nat) (mem mem' : List UInt8) (rv : UInt64) (rem : Nat) (remI : List InstrV2) (env : List UInt64),
      evalV2Core m fuel mem (.instrs fi bi remI env) = .ok (rv, mem', rem) → rem ≤ fuel := by
    intro fuel ih fi bi mem mem' rv rem remI
    induction remI generalizing mem with
    | nil =>
        intro env hev; rw [evalV2Core] at hev
        cases hf : m.functions[fi]? with
        | none => simp [hf] at hev
        | some f =>
            cases hb : f.blocks[bi]? with
            | none => simp [hf, hb] at hev
            | some b =>
                simp only [hf, hb] at hev
                cases htm : b.term with
                | ret val =>
                    simp only [htm] at hev
                    cases hv : env[val]? with
                    | none => simp [hv] at hev
                    | some _ => simp [hv] at hev; obtain ⟨_, _, rfl⟩ := hev; exact Nat.le_refl _
                | trap => simp [htm] at hev
                | jump target args =>
                    simp only [htm] at hev
                    cases fuel with
                    | zero => simp at hev
                    | succ k =>
                        cases htb : f.blocks[target]? with
                        | none => simp [htb] at hev
                        | some tb =>
                            cases hg : gatherArgs env args with
                            | error _ => simp [htb, hg] at hev
                            | ok na =>
                                cases hbp : bindParams f.valueTypes.length f.valueTypes tb.params na with
                                | error _ => simp [htb, hg, hbp] at hev
                                | ok ne =>
                                    simp only [htb, hg, hbp] at hev
                                    exact Nat.le_trans (ih k (Nat.lt_succ_self k) mem _ rv mem' rem hev) (Nat.le_succ k)
                | brIf cond tt ta et ea =>
                    simp only [htm] at hev
                    cases fuel with
                    | zero => simp at hev
                    | succ k =>
                        cases hc : env[cond]? with
                        | none => simp [hc] at hev
                        | some cv =>
                            simp only [hc] at hev
                            cases hcv : (cv != 0) <;> simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hev
                            · cases htb : f.blocks[et]? with
                              | none => simp [htb] at hev
                              | some tb =>
                                  cases hg : gatherArgs env ea with
                                  | error _ => simp [htb, hg] at hev
                                  | ok na =>
                                      cases hbp : bindParams f.valueTypes.length f.valueTypes tb.params na with
                                      | error _ => simp [htb, hg, hbp] at hev
                                      | ok ne => simp only [htb, hg, hbp] at hev; exact Nat.le_trans (ih k (Nat.lt_succ_self k) mem _ rv mem' rem hev) (Nat.le_succ k)
                            · cases htb : f.blocks[tt]? with
                              | none => simp [htb] at hev
                              | some tb =>
                                  cases hg : gatherArgs env ta with
                                  | error _ => simp [htb, hg] at hev
                                  | ok na =>
                                      cases hbp : bindParams f.valueTypes.length f.valueTypes tb.params na with
                                      | error _ => simp [htb, hg, hbp] at hev
                                      | ok ne => simp only [htb, hg, hbp] at hev; exact Nat.le_trans (ih k (Nat.lt_succ_self k) mem _ rv mem' rem hev) (Nat.le_succ k)
    | cons instr rest ihR =>
        intro env hev; rw [evalV2Core.eq_def] at hev; dsimp only at hev
        cases instr with
        | const dst ty val =>
            dsimp only at hev; split at hev
            · exact ihR mem _ hev
            · cases hev
        | copy dst src =>
            dsimp only at hev; cases h : env[src]? with
            | none => simp [h] at hev
            | some v =>
                simp only [h] at hev; split at hev
                · exact ihR mem _ hev
                · cases hev
        | binary dst op opTy lhs rhs =>
            dsimp only at hev; cases h1 : env[lhs]? with
            | none => simp [h1] at hev
            | some a =>
                cases h2 : env[rhs]? with
                | none => simp [h1, h2] at hev
                | some b =>
                    simp only [h1, h2] at hev; split at hev
                    · exact ihR mem _ hev
                    · cases hev
        | cast dst op srcTy dstTy src =>
            dsimp only at hev; cases h : env[src]? with
            | none => simp [h] at hev
            | some v =>
                simp only [h] at hev; split at hev
                · exact ihR mem _ hev
                · cases hev
        | load dst width signed dstTy addr =>
            dsimp only at hev; cases h : env[addr]? with
            | none => simp [h] at hev
            | some av =>
                simp only [h] at hev; split at hev
                · cases hl : memLoadLE mem av.toUInt32 width with
                  | error _ => simp [hl] at hev
                  | ok _ => simp only [hl] at hev; exact ihR mem _ hev
                · cases hev
        | store width addr val =>
            dsimp only at hev; cases h1 : env[addr]? with
            | none => simp [h1] at hev
            | some av =>
                cases h2 : env[val]? with
                | none => simp [h1, h2] at hev
                | some vv =>
                    simp only [h1, h2] at hev
                    cases hs : memStoreLE mem av.toUInt32 width vv with
                    | error _ => simp [hs] at hev
                    | ok _ => simp only [hs] at hev; exact ihR _ _ hev
        | call dst callee args =>
            dsimp only at hev; split at hev
            · cases hg : gatherArgs env args with
              | error _ => simp [hg] at hev
              | ok ca =>
                  simp only [hg] at hev
                  cases fuel with
                  | zero => simp at hev
                  | succ k =>
                      cases hcf : m.functions[callee]? with
                      | none => simp [hcf] at hev
                      | some cfn =>
                          cases hcb : cfn.blocks[0]? with
                          | none => simp [hcf, hcb] at hev
                          | some cb0 =>
                              cases hbp : bindParams cfn.valueTypes.length cfn.valueTypes cb0.params ca with
                              | error _ => simp [hcf, hcb, hbp] at hev
                              | ok cenv =>
                                  simp only [hcf, hcb, hbp] at hev
                                  cases hcall : evalV2Core m k mem (.block callee 0 cenv) with
                                  | error _ => simp [hcall] at hev
                                  | ok res =>
                                      simp only [hcall] at hev
                                      have hle := ih (min res.2.2 k) (Nat.lt_succ_of_le (Nat.min_le_right _ _))
                                        res.2.1 _ rv mem' rem hev
                                      exact Nat.le_trans hle (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ k))
            · cases hev
  intro fuel
  refine Nat.strongRecOn fuel fun fuel ih mem t rv mem' rem hev => ?_
  cases t with
  | block fi bi env =>
      rw [evalV2Core] at hev
      cases hf : m.functions[fi]? with
      | none => simp [hf] at hev
      | some f =>
          cases hb : f.blocks[bi]? with
          | none => simp [hf, hb] at hev
          | some b => simp only [hf, hb] at hev; exact go fuel ih fi bi mem mem' rv rem b.instrs env hev
  | instrs fi bi remI env =>
      exact go fuel ih fi bi mem mem' rv rem remI env hev

private theorem mkOp64_wf {nodes : List Sym64} (hwf : Sym64Wf nodes)
    (op : A64AluOp) (lhs rhs : Nat) (hl : lhs < nodes.length) (hr : rhs < nodes.length) :
    let res := mkOp64 nodes op lhs rhs
    ArenaExtends nodes res.1 ∧ Sym64Wf res.1 ∧ res.2 < res.1.length := by
  have hplain := intern64_spec nodes (.op op lhs rhs) hwf ⟨hl, hr⟩
  have hc0 := intern64_spec nodes (.const 0) hwf trivial
  dsimp only [mkOp64]
  cases hlc : isConstSym64 nodes[lhs]? <;> cases hrc : isConstSym64 nodes[rhs]?
  all_goals first
    | (rename_i a b
       have h := intern64_spec nodes (.const (evalA64Alu op a b)) hwf trivial
       exact ⟨h.1, h.2.1, h.2.2.1⟩)
    | (dsimp only; cases op <;> (repeat (first
        | exact ⟨ArenaExtends.refl _, hwf, hl⟩
        | exact ⟨ArenaExtends.refl _, hwf, hr⟩
        | exact ⟨hc0.1, hc0.2.1, hc0.2.2.1⟩
        | exact ⟨hplain.1, hplain.2.1, hplain.2.2.1⟩
        | split)))

private theorem maskSym64_wf {nodes : List Sym64} (hwf : Sym64Wf nodes) (ty : IntTy) (x : Nat) (hx : x < nodes.length) :
    let res := maskSym64 nodes ty x
    ArenaExtends nodes res.1 ∧ Sym64Wf res.1 ∧ res.2 < res.1.length := by
  dsimp only [maskSym64]
  cases ty
  · have hc := intern64_spec nodes (.const 0xFF) hwf trivial
    have hm := mkOp64_wf hc.2.1 .and32 x _ (Nat.lt_of_lt_of_le hx hc.1.1) hc.2.2.1
    exact ⟨hc.1.trans hm.1, hm.2.1, hm.2.2⟩
  · have hc := intern64_spec nodes (.const 0xFF) hwf trivial
    have hm := mkOp64_wf hc.2.1 .and32 x _ (Nat.lt_of_lt_of_le hx hc.1.1) hc.2.2.1
    exact ⟨hc.1.trans hm.1, hm.2.1, hm.2.2⟩
  · have hc := intern64_spec nodes (.const 0xFFFF) hwf trivial
    have hm := mkOp64_wf hc.2.1 .and32 x _ (Nat.lt_of_lt_of_le hx hc.1.1) hc.2.2.1
    exact ⟨hc.1.trans hm.1, hm.2.1, hm.2.2⟩
  · have hc := intern64_spec nodes (.const 0xFFFF) hwf trivial
    have hm := mkOp64_wf hc.2.1 .and32 x _ (Nat.lt_of_lt_of_le hx hc.1.1) hc.2.2.1
    exact ⟨hc.1.trans hm.1, hm.2.1, hm.2.2⟩
  all_goals exact ⟨ArenaExtends.refl _, hwf, hx⟩

private theorem sextSym64_wf {nodes : List Sym64} (hwf : Sym64Wf nodes) (ty : IntTy) (x : Nat) (hx : x < nodes.length) :
    let res := sextSym64 nodes ty x
    ArenaExtends nodes res.1 ∧ Sym64Wf res.1 ∧ res.2 < res.1.length := by
  dsimp only [sextSym64]
  have hc := intern64_spec nodes (.const 0) hwf trivial
  cases ty
  · have hm := mkOp64_wf hc.2.1 .sxtb32 x _ (Nat.lt_of_lt_of_le hx hc.1.1) hc.2.2.1
    exact ⟨hc.1.trans hm.1, hm.2.1, hm.2.2⟩
  · have hm := mkOp64_wf hc.2.1 .sxtb32 x _ (Nat.lt_of_lt_of_le hx hc.1.1) hc.2.2.1
    exact ⟨hc.1.trans hm.1, hm.2.1, hm.2.2⟩
  · have hm := mkOp64_wf hc.2.1 .sxth32 x _ (Nat.lt_of_lt_of_le hx hc.1.1) hc.2.2.1
    exact ⟨hc.1.trans hm.1, hm.2.1, hm.2.2⟩
  · have hm := mkOp64_wf hc.2.1 .sxth32 x _ (Nat.lt_of_lt_of_le hx hc.1.1) hc.2.2.1
    exact ⟨hc.1.trans hm.1, hm.2.1, hm.2.2⟩
  all_goals exact ⟨hc.1, hc.2.1, Nat.lt_of_lt_of_le hx hc.1.1⟩

private theorem shiftMaskSym64_wf {nodes : List Sym64} (hwf : Sym64Wf nodes) (ty : IntTy) (x : Nat) (hx : x < nodes.length) :
    let res := shiftMaskSym64 nodes ty x
    ArenaExtends nodes res.1 ∧ Sym64Wf res.1 ∧ res.2 < res.1.length := by
  dsimp only [shiftMaskSym64]
  cases ty
  · have hc := intern64_spec nodes (.const 7) hwf trivial
    have hm := mkOp64_wf hc.2.1 .and32 x _ (Nat.lt_of_lt_of_le hx hc.1.1) hc.2.2.1
    exact ⟨hc.1.trans hm.1, hm.2.1, hm.2.2⟩
  · have hc := intern64_spec nodes (.const 7) hwf trivial
    have hm := mkOp64_wf hc.2.1 .and32 x _ (Nat.lt_of_lt_of_le hx hc.1.1) hc.2.2.1
    exact ⟨hc.1.trans hm.1, hm.2.1, hm.2.2⟩
  · have hc := intern64_spec nodes (.const 15) hwf trivial
    have hm := mkOp64_wf hc.2.1 .and32 x _ (Nat.lt_of_lt_of_le hx hc.1.1) hc.2.2.1
    exact ⟨hc.1.trans hm.1, hm.2.1, hm.2.2⟩
  · have hc := intern64_spec nodes (.const 15) hwf trivial
    have hm := mkOp64_wf hc.2.1 .and32 x _ (Nat.lt_of_lt_of_le hx hc.1.1) hc.2.2.1
    exact ⟨hc.1.trans hm.1, hm.2.1, hm.2.2⟩
  all_goals exact ⟨ArenaExtends.refl _, hwf, hx⟩

private theorem lowerBinOpSymA64_wf {nodes : List Sym64} (hwf : Sym64Wf nodes)
    (op : BinOpV2) (opTy : IntTy) (ls rs : Nat) (hl : ls < nodes.length) (hr : rs < nodes.length) :
    let res := lowerBinOpSymA64 nodes op opTy ls rs
    ArenaExtends nodes res.1 ∧ Sym64Wf res.1 ∧ res.2 < res.1.length := by
  dsimp only [lowerBinOpSymA64]
  by_cases h64 : opTy.is64 = true
  · simp only [h64]
    cases op <;> exact mkOp64_wf hwf _ ls rs hl hr
  · simp only [h64]
    cases op with
    | add =>
        have h1 := mkOp64_wf hwf .add32 ls rs hl hr
        have h2 := maskSym64_wf h1.2.1 opTy _ h1.2.2
        exact ⟨h1.1.trans h2.1, h2.2.1, h2.2.2⟩
    | sub =>
        have h1 := mkOp64_wf hwf .sub32 ls rs hl hr
        have h2 := maskSym64_wf h1.2.1 opTy _ h1.2.2
        exact ⟨h1.1.trans h2.1, h2.2.1, h2.2.2⟩
    | and | or | xor | eq | ne | ltU | leU | gtU | geU =>
        exact mkOp64_wf hwf _ ls rs hl hr
    | shl =>
        have h1 := shiftMaskSym64_wf hwf opTy rs hr
        have h2 := mkOp64_wf h1.2.1 .shl32 ls _ (Nat.lt_of_lt_of_le hl h1.1.1) h1.2.2
        have h3 := maskSym64_wf h2.2.1 opTy _ h2.2.2
        exact ⟨h1.1.trans (h2.1.trans h3.1), h3.2.1, h3.2.2⟩
    | shrU =>
        have h1 := shiftMaskSym64_wf hwf opTy rs hr
        have h2 := mkOp64_wf h1.2.1 .shrU32 ls _ (Nat.lt_of_lt_of_le hl h1.1.1) h1.2.2
        exact ⟨h1.1.trans h2.1, h2.2.1, h2.2.2⟩
    | shrS =>
        have h1 := sextSym64_wf hwf opTy ls hl
        have h2 := shiftMaskSym64_wf h1.2.1 opTy rs (Nat.lt_of_lt_of_le hr h1.1.1)
        have h3 := mkOp64_wf h2.2.1 .shrS32 _ _ (Nat.lt_of_lt_of_le h1.2.2 h2.1.1) h2.2.2
        have h4 := maskSym64_wf h3.2.1 opTy _ h3.2.2
        exact ⟨h1.1.trans (h2.1.trans (h3.1.trans h4.1)), h4.2.1, h4.2.2⟩
    | ltS =>
        have h1 := sextSym64_wf hwf opTy ls hl
        have h2 := sextSym64_wf h1.2.1 opTy rs (Nat.lt_of_lt_of_le hr h1.1.1)
        have h3 := mkOp64_wf h2.2.1 .ltS32 _ _ (Nat.lt_of_lt_of_le h1.2.2 h2.1.1) h2.2.2
        exact ⟨h1.1.trans (h2.1.trans h3.1), h3.2.1, h3.2.2⟩
    | leS =>
        have h1 := sextSym64_wf hwf opTy ls hl
        have h2 := sextSym64_wf h1.2.1 opTy rs (Nat.lt_of_lt_of_le hr h1.1.1)
        have h3 := mkOp64_wf h2.2.1 .leS32 _ _ (Nat.lt_of_lt_of_le h1.2.2 h2.1.1) h2.2.2
        exact ⟨h1.1.trans (h2.1.trans h3.1), h3.2.1, h3.2.2⟩
    | gtS =>
        have h1 := sextSym64_wf hwf opTy ls hl
        have h2 := sextSym64_wf h1.2.1 opTy rs (Nat.lt_of_lt_of_le hr h1.1.1)
        have h3 := mkOp64_wf h2.2.1 .gtS32 _ _ (Nat.lt_of_lt_of_le h1.2.2 h2.1.1) h2.2.2
        exact ⟨h1.1.trans (h2.1.trans h3.1), h3.2.1, h3.2.2⟩
    | geS =>
        have h1 := sextSym64_wf hwf opTy ls hl
        have h2 := sextSym64_wf h1.2.1 opTy rs (Nat.lt_of_lt_of_le hr h1.1.1)
        have h3 := mkOp64_wf h2.2.1 .geS32 _ _ (Nat.lt_of_lt_of_le h1.2.2 h2.1.1) h2.2.2
        exact ⟨h1.1.trans (h2.1.trans h3.1), h3.2.1, h3.2.2⟩

private theorem lowerCastSymA64_wf {nodes : List Sym64} (hwf : Sym64Wf nodes)
    (op : CastOp) (srcTy dstTy : IntTy) (sv : Nat) (hs : sv < nodes.length) :
    let res := lowerCastSymA64 nodes op srcTy dstTy sv
    ArenaExtends nodes res.1 ∧ Sym64Wf res.1 ∧ res.2 < res.1.length := by
  dsimp only [lowerCastSymA64]
  have hz := intern64_spec nodes (.const 0) hwf trivial
  have hs0 : sv < (c64 nodes 0).1.length := Nat.lt_of_lt_of_le hs hz.1.1
  cases op with
  | zext | bitcast => exact ⟨hz.1, hz.2.1, hs0⟩
  | sext =>
      by_cases h64 : dstTy.is64 = true
      · simp only [h64]
        cases srcTy with
        | u8 | i8 =>
            have h := mkOp64_wf hz.2.1 .sxtb64 sv _ hs0 hz.2.2.1
            exact ⟨hz.1.trans h.1, h.2.1, h.2.2⟩
        | u16 | i16 =>
            have h := mkOp64_wf hz.2.1 .sxth64 sv _ hs0 hz.2.2.1
            exact ⟨hz.1.trans h.1, h.2.1, h.2.2⟩
        | u32 | i32 =>
            have h := mkOp64_wf hz.2.1 .sxtw64 sv _ hs0 hz.2.2.1
            exact ⟨hz.1.trans h.1, h.2.1, h.2.2⟩
        | u64 | i64 => exact ⟨hz.1, hz.2.1, hs0⟩
      · simp only [h64]
        have h1 := sextSym64_wf hz.2.1 srcTy sv hs0
        have h2 := maskSym64_wf h1.2.1 dstTy _ h1.2.2
        exact ⟨hz.1.trans (h1.1.trans h2.1), h2.2.1, h2.2.2⟩
  | trunc =>
      cases dstTy with
      | u8 | i8 =>
          have hc := intern64_spec _ (.const 0xFF) hz.2.1 trivial
          have hm := mkOp64_wf hc.2.1 .and32 sv _ (Nat.lt_of_lt_of_le hs0 hc.1.1) hc.2.2.1
          exact ⟨hz.1.trans (hc.1.trans hm.1), hm.2.1, hm.2.2⟩
      | u16 | i16 =>
          have hc := intern64_spec _ (.const 0xFFFF) hz.2.1 trivial
          have hm := mkOp64_wf hc.2.1 .and32 sv _ (Nat.lt_of_lt_of_le hs0 hc.1.1) hc.2.2.1
          exact ⟨hz.1.trans (hc.1.trans hm.1), hm.2.1, hm.2.2⟩
      | u32 | i32 =>
          have hm := mkOp64_wf hz.2.1 .or32 _ sv hz.2.2.1 hs0
          exact ⟨hz.1.trans hm.1, hm.2.1, hm.2.2⟩
      | u64 | i64 => exact ⟨hz.1, hz.2.1, hs0⟩

private theorem irLowerLoadA64_wf {nodes : List Sym64} (hwf : Sym64Wf nodes)
    (width : MemWidth) (signed : Bool) (dstTy : IntTy) (addrSym : Nat) (effs : List A64MachEffect) :
    let res := irLowerLoadA64 nodes width signed dstTy addrSym effs
    ArenaExtends nodes res.1 ∧ Sym64Wf res.1 ∧ res.2.2 < res.1.length ∧
      ∃ e, res.2.1 = effs ++ [e] := by
  dsimp only [irLowerLoadA64]
  have he := intern64_spec nodes (.eff effs.length) hwf trivial
  cases width with
  | byte =>
      cases hsg : signed <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      · exact ⟨he.1, he.2.1, he.2.2.1, _, rfl⟩
      · by_cases hgt : dstTy.bitWidth > 8
        · simp only [hgt, decide_true, ↓reduceIte]
          by_cases h16 : dstTy.bitWidth = 16
          · simp only [h16, beq_self_eq_true, ↓reduceIte]
            have hm := maskSym64_wf he.2.1 dstTy _ he.2.2.1
            exact ⟨he.1.trans hm.1, hm.2.1, hm.2.2, _, rfl⟩
          · simp only [show (dstTy.bitWidth == 16) = false from beq_false_of_ne h16, Bool.false_eq_true, ↓reduceIte]
            exact ⟨he.1, he.2.1, he.2.2.1, _, rfl⟩
        · simp only [show decide (dstTy.bitWidth > 8) = false from decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte]
          exact ⟨he.1, he.2.1, he.2.2.1, _, rfl⟩
  | half =>
      cases hsg : signed <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      · exact ⟨he.1, he.2.1, he.2.2.1, _, rfl⟩
      · by_cases hgt : dstTy.bitWidth > 16
        · simp only [hgt, decide_true, ↓reduceIte]
          exact ⟨he.1, he.2.1, he.2.2.1, _, rfl⟩
        · simp only [show decide (dstTy.bitWidth > 16) = false from decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte]
          exact ⟨he.1, he.2.1, he.2.2.1, _, rfl⟩
  | word | dword =>
      exact ⟨he.1, he.2.1, he.2.2.1, _, rfl⟩

theorem evalV2Core_mem_length {m : ModuleV2} :
    ∀ (fuel : Nat) (mem : List UInt8) (t : EvalTarget) (rv : UInt64) (mem' : List UInt8) (rem : Nat),
      evalV2Core m fuel mem t = .ok (rv, mem', rem) → mem'.length = mem.length := by
  have go : ∀ (fuel : Nat)
      (ih : ∀ f', f' < fuel → ∀ (mem : List UInt8) (t : EvalTarget) (rv : UInt64) (mem' : List UInt8) (rem : Nat),
              evalV2Core m f' mem t = .ok (rv, mem', rem) → mem'.length = mem.length)
      (fi bi : Nat) (mem mem' : List UInt8) (rv : UInt64) (rem : Nat) (remI : List InstrV2) (env : List UInt64),
      evalV2Core m fuel mem (.instrs fi bi remI env) = .ok (rv, mem', rem) → mem'.length = mem.length := by
    intro fuel ih fi bi mem mem' rv rem remI
    induction remI generalizing mem with
    | nil =>
        intro env hev; rw [evalV2Core] at hev
        cases hf : m.functions[fi]? with
        | none => simp [hf] at hev
        | some f =>
            cases hb : f.blocks[bi]? with
            | none => simp [hf, hb] at hev
            | some b =>
                simp only [hf, hb] at hev
                cases htm : b.term with
                | ret val =>
                    simp only [htm] at hev
                    cases hv : env[val]? with
                    | none => simp [hv] at hev
                    | some _ => simp [hv] at hev; obtain ⟨_, rfl, _⟩ := hev; rfl
                | trap => simp [htm] at hev
                | jump target args =>
                    simp only [htm] at hev
                    cases fuel with
                    | zero => simp at hev
                    | succ k =>
                        cases htb : f.blocks[target]? with
                        | none => simp [htb] at hev
                        | some tb =>
                            cases hg : gatherArgs env args with
                            | error _ => simp [htb, hg] at hev
                            | ok na =>
                                cases hbp : bindParams f.valueTypes.length f.valueTypes tb.params na with
                                | error _ => simp [htb, hg, hbp] at hev
                                | ok ne =>
                                    simp only [htb, hg, hbp] at hev
                                    exact ih k (Nat.lt_succ_self k) mem _ rv mem' rem hev
                | brIf cond tt ta et ea =>
                    simp only [htm] at hev
                    cases fuel with
                    | zero => simp at hev
                    | succ k =>
                        cases hc : env[cond]? with
                        | none => simp [hc] at hev
                        | some cv =>
                            simp only [hc] at hev
                            cases hcv : (cv != 0) <;> simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hev
                            · cases htb : f.blocks[et]? with
                              | none => simp [htb] at hev
                              | some tb =>
                                  cases hg : gatherArgs env ea with
                                  | error _ => simp [htb, hg] at hev
                                  | ok na =>
                                      cases hbp : bindParams f.valueTypes.length f.valueTypes tb.params na with
                                      | error _ => simp [htb, hg, hbp] at hev
                                      | ok ne => simp only [htb, hg, hbp] at hev; exact ih k (Nat.lt_succ_self k) mem _ rv mem' rem hev
                            · cases htb : f.blocks[tt]? with
                              | none => simp [htb] at hev
                              | some tb =>
                                  cases hg : gatherArgs env ta with
                                  | error _ => simp [htb, hg] at hev
                                  | ok na =>
                                      cases hbp : bindParams f.valueTypes.length f.valueTypes tb.params na with
                                      | error _ => simp [htb, hg, hbp] at hev
                                      | ok ne => simp only [htb, hg, hbp] at hev; exact ih k (Nat.lt_succ_self k) mem _ rv mem' rem hev
    | cons instr rest ihR =>
        intro env hev; rw [evalV2Core.eq_def] at hev; dsimp only at hev
        cases instr with
        | const dst ty val =>
            dsimp only at hev; split at hev
            · exact ihR mem _ hev
            · cases hev
        | copy dst src =>
            dsimp only at hev; cases h : env[src]? with
            | none => simp [h] at hev
            | some v =>
                simp only [h] at hev; split at hev
                · exact ihR mem _ hev
                · cases hev
        | binary dst op opTy lhs rhs =>
            dsimp only at hev; cases h1 : env[lhs]? with
            | none => simp [h1] at hev
            | some a =>
                cases h2 : env[rhs]? with
                | none => simp [h1, h2] at hev
                | some b =>
                    simp only [h1, h2] at hev; split at hev
                    · exact ihR mem _ hev
                    · cases hev
        | cast dst op srcTy dstTy src =>
            dsimp only at hev; cases h : env[src]? with
            | none => simp [h] at hev
            | some v =>
                simp only [h] at hev; split at hev
                · exact ihR mem _ hev
                · cases hev
        | load dst width signed dstTy addr =>
            dsimp only at hev; cases h : env[addr]? with
            | none => simp [h] at hev
            | some av =>
                simp only [h] at hev; split at hev
                · cases hl : memLoadLE mem av.toUInt32 width with
                  | error _ => simp [hl] at hev
                  | ok _ => simp only [hl] at hev; exact ihR mem _ hev
                · cases hev
        | store width addr val =>
            dsimp only at hev; cases h1 : env[addr]? with
            | none => simp [h1] at hev
            | some av =>
                cases h2 : env[val]? with
                | none => simp [h1, h2] at hev
                | some vv =>
                    simp only [h1, h2] at hev
                    cases hs : memStoreLE mem av.toUInt32 width vv with
                    | error _ => simp [hs] at hev
                    | ok m1 => simp only [hs] at hev; exact (ihR m1 _ hev).trans (memStoreLE_length hs)
        | call dst callee args =>
            dsimp only at hev; split at hev
            · cases hg : gatherArgs env args with
              | error _ => simp [hg] at hev
              | ok ca =>
                  simp only [hg] at hev
                  cases fuel with
                  | zero => simp at hev
                  | succ k =>
                      cases hcf : m.functions[callee]? with
                      | none => simp [hcf] at hev
                      | some cfn =>
                          cases hcb : cfn.blocks[0]? with
                          | none => simp [hcf, hcb] at hev
                          | some cb0 =>
                              cases hbp : bindParams cfn.valueTypes.length cfn.valueTypes cb0.params ca with
                              | error _ => simp [hcf, hcb, hbp] at hev
                              | ok cenv =>
                                  simp only [hcf, hcb, hbp] at hev
                                  cases hcall : evalV2Core m k mem (.block callee 0 cenv) with
                                  | error _ => simp [hcall] at hev
                                  | ok res =>
                                      simp only [hcall] at hev
                                      have h1 := ih k (Nat.lt_succ_self k) mem _ res.1 res.2.1 res.2.2 hcall
                                      have h2 := ih (min res.2.2 k) (Nat.lt_succ_of_le (Nat.min_le_right _ _))
                                        res.2.1 _ rv mem' rem hev
                                      exact h2.trans h1
            · cases hev
  intro fuel
  refine Nat.strongRecOn fuel fun fuel ih mem t rv mem' rem hev => ?_
  cases t with
  | block fi bi env =>
      rw [evalV2Core] at hev
      cases hf : m.functions[fi]? with
      | none => simp [hf] at hev
      | some f =>
          cases hb : f.blocks[bi]? with
          | none => simp [hf, hb] at hev
          | some b => simp only [hf, hb] at hev; exact go fuel ih fi bi mem mem' rv rem b.instrs env hev
  | instrs fi bi remI env =>
      exact go fuel ih fi bi mem mem' rv rem remI env hev

/-- Helper: `irLowerInstrsA64` preserves `ArenaExtends` and `Sym64Wf` and appends effects. -/
theorem irLowerInstrsA64_wf {m : ModuleV2} {n : Nat} :
    ∀ {instrs : List InstrV2} {nodes nodesEnd : List Sym64} {st stEnd : IrLowerStateA64},
      Sym64Wf nodes →
      (∀ (id : Nat), st.valDef[id]? = some true → ∀ s, st.valSym[id]? = some s → s < nodes.length) →
      irLowerInstrsA64 m n nodes instrs st = some (nodesEnd, stEnd) →
      ArenaExtends nodes nodesEnd ∧ Sym64Wf nodesEnd ∧
      stEnd.valSym.length = st.valSym.length ∧ stEnd.valDef.length = st.valDef.length ∧
      (∀ (id : Nat), stEnd.valDef[id]? = some true → ∀ s, stEnd.valSym[id]? = some s → s < nodesEnd.length) ∧
      ∃ extraEffs, stEnd.effects = st.effects ++ extraEffs
  | [], nodes, _, st, _, hw, hsyms, hl => by
      simp [irLowerInstrsA64] at hl; obtain ⟨rfl, rfl⟩ := hl
      exact ⟨ArenaExtends.refl _, hw, rfl, rfl, hsyms, [], by simp⟩
  | instr :: rest, nodes, nodesEnd, st, stEnd, hw, hsyms, hl => by
      simp only [irLowerInstrsA64] at hl
      cases ho : irLowerOneInstrA64 m n nodes instr st with
      | none => simp [ho] at hl
      | some p =>
          simp only [ho] at hl
          obtain ⟨he1, hw1, hs1, hd1, hsy1, ex1, hex1⟩ := irLowerOneInstrA64_wf hw hsyms ho
          obtain ⟨he2, hw2, hs2, hd2, hsy2, ex2, hex2⟩ := irLowerInstrsA64_wf hw1 hsy1 hl
          exact ⟨he1.trans he2, hw2, hs2.trans hs1, hd2.trans hd1, hsy2,
            ex1 ++ ex2, by rw [hex2, hex1, List.append_assoc]⟩
where
  irLowerOneInstrA64_wf {m : ModuleV2} {n : Nat} {nodes n1 : List Sym64} {instr : InstrV2}
      {st st1 : IrLowerStateA64} (hw : Sym64Wf nodes)
      (hsyms : ∀ (id : Nat), st.valDef[id]? = some true → ∀ s, st.valSym[id]? = some s → s < nodes.length)
      (ho : irLowerOneInstrA64 m n nodes instr st = some (n1, st1)) :
      ArenaExtends nodes n1 ∧ Sym64Wf n1 ∧
      st1.valSym.length = st.valSym.length ∧ st1.valDef.length = st.valDef.length ∧
      (∀ (id : Nat), st1.valDef[id]? = some true → ∀ s, st1.valSym[id]? = some s → s < n1.length) ∧
      ∃ extraEffs, st1.effects = st.effects ++ extraEffs := by
    have hset : ∀ {n' : List Sym64} {dst sym : Nat},
        ArenaExtends nodes n' → sym < n'.length →
        ∀ (id : Nat), (st.valDef.set dst true)[id]? = some true → ∀ s, (st.valSym.set dst sym)[id]? = some s → s < n'.length := by
      intro n' dst sym he hsym id hd s hs
      have hset_self : ∀ {α : Type} (l : List α) (i : Nat) (x : α), i < l.length → (l.set i x)[i]? = some x := by
        intro α l; induction l with
        | nil => intro i _ h; cases h
        | cons a t ih => intro i x h; cases i with
                         | zero => rfl
                         | succ k => exact ih k x (Nat.lt_of_succ_lt_succ h)
      have hset_ne : ∀ {α : Type} (l : List α) (i j : Nat) (x : α), i ≠ j → (l.set i x)[j]? = l[j]? := by
        intro α l; induction l with
        | nil => intro i j _ _; rfl
        | cons a t ih => intro i j x hne; cases i with
                         | zero => cases j with
                                   | zero => exact absurd rfl hne
                                   | succ k => rfl
                         | succ k => cases j with
                                     | zero => rfl
                                     | succ j' => exact ih k j' x (fun h => hne (congrArg Nat.succ h))
      by_cases heq : id = dst
      · subst heq
        by_cases hlt : id < st.valSym.length
        · rw [hset_self st.valSym id sym hlt] at hs; cases Option.some.inj hs; exact hsym
        · rw [List.getElem?_eq_none (by rw [List.length_set]; omega)] at hs; cases hs
      · rw [hset_ne st.valDef dst id true (Ne.symm heq)] at hd
        rw [hset_ne st.valSym dst id sym (Ne.symm heq)] at hs
        exact Nat.lt_of_lt_of_le (hsyms id hd _ hs) he.1
    cases instr with
    | const dst ty val =>
        simp only [irLowerOneInstrA64] at ho
        split at ho; rotate_left; cases ho
        obtain ⟨rfl, rfl⟩ := Option.some.inj ho
        obtain ⟨he, hw', hlt, _⟩ := intern64_spec nodes (.const (maskVal ty val)) hw trivial
        exact ⟨he, hw', List.length_set, List.length_set, hset he hlt, [], by simp⟩
    | copy dst src =>
        simp only [irLowerOneInstrA64] at ho
        split at ho; rotate_left; cases ho
        cases hd : st.valDef[src]? with
        | none => simp [hd] at ho
        | some b => cases b
                    · simp [hd] at ho
                    · cases hs : st.valSym[src]? with
                      | none => simp [hd, hs] at ho
                      | some sv =>
                          simp [hd, hs] at ho; obtain ⟨rfl, rfl⟩ := ho
                          exact ⟨ArenaExtends.refl _, hw, List.length_set, List.length_set,
                            hset (ArenaExtends.refl _) (hsyms src hd sv hs), [], by simp⟩
    | binary dst op opTy lhs rhs =>
        simp only [irLowerOneInstrA64] at ho
        split at ho; rotate_left; cases ho
        cases hdl : st.valDef[lhs]? with
        | none => simp [hdl] at ho
        | some bl => cases bl with | false => simp [hdl] at ho | true =>
          cases hdr : st.valDef[rhs]? with
          | none => simp [hdl, hdr] at ho
          | some br => cases br with | false => simp [hdl, hdr] at ho | true =>
            cases hsl : st.valSym[lhs]? with
            | none => simp [hdl, hdr, hsl] at ho
            | some ls =>
              cases hsr : st.valSym[rhs]? with
              | none => simp [hdl, hdr, hsl, hsr] at ho
              | some rs =>
                simp [hdl, hdr, hsl, hsr] at ho; obtain ⟨rfl, rfl⟩ := ho
                obtain ⟨he, hw', hlt⟩ := lowerBinOpSymA64_wf hw op opTy ls rs
                  (hsyms lhs hdl ls hsl) (hsyms rhs hdr rs hsr)
                exact ⟨he, hw', List.length_set, List.length_set, hset he hlt, [], by simp⟩
    | cast dst op srcTy dstTy src =>
        simp only [irLowerOneInstrA64] at ho
        split at ho; rotate_left; cases ho
        cases hd : st.valDef[src]? with
        | none => simp [hd] at ho
        | some b => cases b with | false => simp [hd] at ho | true =>
          cases hs : st.valSym[src]? with
          | none => simp [hd, hs] at ho
          | some sv =>
            simp [hd, hs] at ho; obtain ⟨rfl, rfl⟩ := ho
            obtain ⟨he, hw', hlt⟩ := lowerCastSymA64_wf hw op srcTy dstTy sv (hsyms src hd sv hs)
            exact ⟨he, hw', List.length_set, List.length_set, hset he hlt, [], by simp⟩
    | load dst width signed dstTy addr =>
        simp only [irLowerOneInstrA64] at ho
        split at ho; rotate_left; cases ho
        cases hd : st.valDef[addr]? with
        | none => simp [hd] at ho
        | some b => cases b with | false => simp [hd] at ho | true =>
          cases hs : st.valSym[addr]? with
          | none => simp [hd, hs] at ho
          | some av =>
            simp [hd, hs] at ho; obtain ⟨rfl, rfl⟩ := ho
            obtain ⟨he, hw', hlt, ex, hex⟩ := irLowerLoadA64_wf hw width signed dstTy av st.effects
            exact ⟨he, hw', List.length_set, List.length_set, hset he hlt, [ex], hex⟩
    | store width addr val =>
        simp only [irLowerOneInstrA64] at ho
        split at ho; rotate_left; cases ho
        cases hda : st.valDef[addr]? with
        | none => simp [hda] at ho
        | some ba => cases ba with | false => simp [hda] at ho | true =>
          cases hdv : st.valDef[val]? with
          | none => simp [hda, hdv] at ho
          | some bv => cases bv with | false => simp [hda, hdv] at ho | true =>
            cases hsa : st.valSym[addr]? with
            | none => simp [hda, hdv, hsa] at ho
            | some av =>
              cases hsv : st.valSym[val]? with
              | none => simp [hda, hdv, hsa, hsv] at ho
              | some vv =>
                simp [hda, hdv, hsa, hsv] at ho; obtain ⟨rfl, rfl⟩ := ho
                exact ⟨ArenaExtends.refl _, hw, rfl, rfl, hsyms, [.store64 width av vv], rfl⟩
    | call dst callee args =>
        simp only [irLowerOneInstrA64] at ho
        split at ho; rotate_left; cases ho
        cases hg : gatherSyms st.valSym st.valDef args with
        | none => simp [hg] at ho
        | some ca =>
            simp [hg] at ho; obtain ⟨rfl, rfl⟩ := ho
            obtain ⟨he, hw', hlt, _⟩ := intern64_spec nodes (.eff st.effects.length) hw trivial
            exact ⟨he, hw', List.length_set, List.length_set, hset he hlt, [.call callee ca], rfl⟩

/-- End-to-end single-block IR lowering arena well-formedness. -/
theorem lowerIrBlockSymA64_wf {nodes nodesEnd : List Sym64} {m : ModuleV2} {f : FunctionV2}
    {block : BlockV2} {irSym : IrBlockSym}
    (hwf : Sym64Wf nodes)
    (hLower : lowerIrBlockSymA64 nodes m f block = some (nodesEnd, irSym)) :
    ArenaExtends nodes nodesEnd ∧ Sym64Wf nodesEnd := by
  have hbp_syms : ∀ {n : Nat} {ns ns1 : List Sym64} {ps : List Nat} {pi : Nat} {s s1 : IrLowerStateA64},
      Sym64Wf ns →
      (∀ (id : Nat), s.valDef[id]? = some true → ∀ sym, s.valSym[id]? = some sym → sym < ns.length) →
      bindIrBlockParamsA64 n ns ps pi s = some (ns1, s1) →
      ∀ (id : Nat), s1.valDef[id]? = some true → ∀ sym, s1.valSym[id]? = some sym → sym < ns1.length := by
    intro n ns ns1 ps pi s s1 hw hs hb
    induction ps generalizing ns pi s with
    | nil => simp [bindIrBlockParamsA64] at hb; obtain ⟨rfl, rfl⟩ := hb; exact hs
    | cons p rest ih =>
        simp only [bindIrBlockParamsA64] at hb
        by_cases hbd : (p < n && p < s.valSym.length && p < s.valDef.length) = true
        · simp only [hbd, ↓reduceIte] at hb
          have hpS : p < s.valSym.length :=
            decide_eq_true_eq.mp ((Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hbd).1).2)
          obtain ⟨he1, hw1, hlt1, _⟩ := intern64_spec ns (.param pi) hw trivial
          refine ih hw1 (fun id hd sym hsy => ?_) hb
          by_cases heq : id = p
          · subst heq
            rw [List.getElem?_set_self hpS] at hsy
            cases Option.some.inj hsy; exact hlt1
          · rw [List.getElem?_set_ne (Ne.symm heq)] at hd hsy
            exact Nat.lt_of_lt_of_le (hs id hd sym hsy) he1.1
        · simp only [hbd] at hb; cases hb
  unfold lowerIrBlockSymA64 at hLower; dsimp only at hLower
  cases hb : bindIrBlockParamsA64 f.valueTypes.length nodes block.params 0
      { valSym := List.replicate f.valueTypes.length 0
        valDef := List.replicate f.valueTypes.length false
        effects := [] } with
  | none => simp [hb] at hLower
  | some p1 =>
      simp only [hb] at hLower
      cases hi : irLowerInstrsA64 m f.valueTypes.length p1.1 block.instrs p1.2 with
      | none => simp [hi] at hLower
      | some p2 =>
          simp only [hi] at hLower
          obtain ⟨he1, hw1, _, _, _⟩ := bindIrBlockParamsA64_wf hwf hb
          obtain ⟨he2, hw2, _, _, _, _⟩ := irLowerInstrsA64_wf hw1 (hbp_syms hwf (by intro _ hd; simp [List.getElem?_replicate] at hd) hb) hi
          obtain ⟨he3, hw3, _⟩ := c64_spec ⟨[], [], 0⟩ p2.1 0 hw2
          have hfin : nodesEnd = (c64 p2.1 0).1 := by
            cases htm : block.term with
            | trap => simp [htm] at hLower; exact hLower.1.symm
            | ret val =>
                simp only [htm] at hLower
                split at hLower; rotate_left; cases hLower
                cases hd : p2.2.valDef[val]? with
                | none => simp [hd] at hLower
                | some b => cases b with | false => simp [hd] at hLower | true =>
                  cases hs : p2.2.valSym[val]? with
                  | none => simp [hd, hs] at hLower
                  | some _ => simp [hd, hs] at hLower; exact hLower.1.symm
            | jump _ args =>
                simp only [htm] at hLower
                cases hg : gatherSyms p2.2.valSym p2.2.valDef args with
                | none => simp [hg] at hLower
                | some _ => simp [hg] at hLower; exact hLower.1.symm
            | brIf cond _ ta _ ea =>
                simp only [htm] at hLower
                split at hLower; rotate_left; cases hLower
                cases hd : p2.2.valDef[cond]? with
                | none => simp [hd] at hLower
                | some b => cases b with | false => simp [hd] at hLower | true =>
                  cases hs : p2.2.valSym[cond]? with
                  | none => simp [hd, hs] at hLower
                  | some _ =>
                    cases hg1 : gatherSyms p2.2.valSym p2.2.valDef ta with
                    | none => simp [hd, hs, hg1] at hLower
                    | some _ =>
                      cases hg2 : gatherSyms p2.2.valSym p2.2.valDef ea with
                      | none => simp [hd, hs, hg1, hg2] at hLower
                      | some _ => simp [hd, hs, hg1, hg2] at hLower; exact hLower.1.symm
          rw [hfin]; exact ⟨he1.trans (he2.trans he3), hw3⟩

theorem gatherSyms_eval_masked {f cf : FunctionV2} {nodes : List Sym64} {params effs : List UInt64}
    {memBase : UInt64} {env : List UInt64} {st : IrLowerStateA64}
    (hrel : IrEnvRelA64 f nodes params effs memBase env st) :
    ∀ {ids syms ps : List Nat} {vals : List UInt64},
      gatherSyms st.valSym st.valDef ids = some syms →
      gatherArgs env ids = .ok vals →
      (∀ (j a p : Nat), ids[j]? = some a → ps[j]? = some p → ∃ ty, f.valueTypes[a]? = some ty ∧ cf.valueTypes[p]? = some ty) →
      ∀ (j p : Nat) (v : UInt64) (ty : IntTy), ps[j]? = some p → vals[j]? = some v → cf.valueTypes[p]? = some ty → maskVal ty v = v
  | [], _, _, _, _, ha, _, _, _, _, _, _, hv, _ => by simp [gatherArgs] at ha; subst ha; simp at hv
  | id :: rest, syms, ps, vals, hg, ha, hty, j, p, v, ty, hp, hv, htv => by
      cases ps with
      | nil => simp at hp
      | cons p0 pRest =>
          simp only [gatherSyms] at hg
          cases hs : st.valSym[id]? with
          | none => simp [hs] at hg
          | some s =>
              cases hd : st.valDef[id]? with
              | none => simp [hs, hd] at hg
              | some b => cases b with | false => simp [hs, hd] at hg | true =>
                simp only [hs, hd] at hg
                cases hgr : gatherSyms st.valSym st.valDef rest with
                | none => simp [hgr] at hg
                | some sr =>
                    simp only [hgr, Option.some.injEq] at hg
                    simp only [gatherArgs] at ha
                    cases hve : env[id]? with
                    | none => simp [hve] at ha
                    | some v0 =>
                        simp only [hve] at ha
                        cases har : gatherArgs env rest with
                        | error _ => simp [har] at ha
                        | ok vr =>
                            simp only [har, Except.ok.injEq] at ha; subst ha
                            cases j with
                            | zero =>
                                simp at hp hv; subst hp; subst hv
                                obtain ⟨ty', hta, htp⟩ := hty 0 id p0 rfl rfl
                                rw [htv] at htp; cases Option.some.inj htp
                                exact (irEnvRelA64_get hrel hd hs hve hta).2
                            | succ j' =>
                                exact gatherSyms_eval_masked hrel hgr har
                                  (fun k a q ha' hq' => hty (k + 1) a q ha' hq') j' p v ty hp hv htv

/-- Single-block instruction-list lowering simulation for terminating (`.ok`) runs. -/
theorem irLowerInstrsA64_sim {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2} {f : FunctionV2}
    {fi bi : Nat} {params : List UInt64} {memBase : UInt64} :
    ∀ {instrs : List InstrV2} {nodes nodesEnd : List Sym64} {st stEnd : IrLowerStateA64}
      {effs : List UInt64} {env : List UInt64} {mem0 finalMem : List UInt8}
      {fuel0 finalFuel : Nat} {retVal : UInt64},
      Sym64Wf nodes →
      (∀ ins ∈ instrs, InstrWfA64 f ins) →
      (∀ callee dst args, .call dst callee args ∈ instrs →
        ∀ cf, m.functions[callee]? = some cf → f.valueTypes[dst]? = some cf.retTy) →
      (∀ callee dst args, .call dst callee args ∈ instrs →
        ∀ cf cb0, m.functions[callee]? = some cf → cf.blocks[0]? = some cb0 →
        ∀ (j a p : Nat), args[j]? = some a → cb0.params[j]? = some p → ∃ ty, f.valueTypes[a]? = some ty ∧ cf.valueTypes[p]? = some ty) →
      IrEnvRelA64 f nodes params effs memBase env st →
      irLowerInstrsA64 m f.valueTypes.length nodes instrs st = some (nodesEnd, stEnd) →
      evalV2Core m fuel0 mem0 (.instrs fi bi instrs env) = .ok (retVal, finalMem, finalFuel) →
      evalV2CorePeak fw m fuel0 mem0 (.instrs fi bi instrs env) ≤ peakBound →
      ∃ extraEffs extraVals memMid fuelMid envMid,
        ArenaExtends nodes nodesEnd ∧ Sym64Wf nodesEnd ∧
        stEnd.effects = st.effects ++ extraEffs ∧
        extraVals.length = extraEffs.length ∧
        memMid.length = mem0.length ∧
        fuelMid ≤ fuel0 ∧
        ExecA64MachEffects fw peakBound m nodesEnd params memBase extraEffs effs mem0 fuel0 (effs ++ extraVals) memMid fuelMid ∧
        IrEnvRelA64 f nodesEnd params (effs ++ extraVals) memBase envMid stEnd ∧
        evalV2Core m fuelMid memMid (.instrs fi bi [] envMid) = .ok (retVal, finalMem, finalFuel) ∧
        evalV2CorePeak fw m fuelMid memMid (.instrs fi bi [] envMid) ≤ peakBound
  | [], nodes, _, st, _, effs, env, mem0, _, fuel0, _, _, hw, _, _, _, hr, hl, hev, hpk => by
      simp [irLowerInstrsA64] at hl; obtain ⟨rfl, rfl⟩ := hl
      exact ⟨[], [], mem0, fuel0, env, ArenaExtends.refl _, hw, by simp, rfl, rfl,
        Nat.le_refl _, by simpa using ExecA64MachEffects.nil (fw := fw) (peakBound := peakBound) (m := m) (nodes := nodes) (params := params) (memBase := memBase) effs mem0 fuel0, by simpa using hr, hev, hpk⟩
  | instr :: rest, nodes, nodesEnd, st, stEnd, effs, env, mem0, finalMem, fuel0, finalFuel, retVal,
      hw, hiwf, hcallTy, hcallArgTy, hr, hl, hev, hpk => by
      simp only [irLowerInstrsA64] at hl
      cases ho : irLowerOneInstrA64 m f.valueTypes.length nodes instr st with
      | none => simp [ho] at hl
      | some p =>
          simp only [ho] at hl
          have hwfHead := hiwf instr (List.mem_cons_self ..)
          have hwfTail : ∀ ins ∈ rest, InstrWfA64 f ins := fun ins hm => hiwf ins (List.mem_cons_of_mem _ hm)
          have hcallTail : ∀ callee dst args, .call dst callee args ∈ rest →
              ∀ cf, m.functions[callee]? = some cf → f.valueTypes[dst]? = some cf.retTy :=
            fun c d a hm => hcallTy c d a (List.mem_cons_of_mem _ hm)
          have hcallArgTail : ∀ callee dst args, .call dst callee args ∈ rest →
              ∀ cf cb0, m.functions[callee]? = some cf → cf.blocks[0]? = some cb0 →
              ∀ (j a p : Nat), args[j]? = some a → cb0.params[j]? = some p → ∃ ty, f.valueTypes[a]? = some ty ∧ cf.valueTypes[p]? = some ty :=
            fun c d a hm => hcallArgTy c d a (List.mem_cons_of_mem _ hm)
          -- Step helper: handle one instruction and recurse on `rest`
          rw [evalV2Core.eq_def] at hev; dsimp only at hev
          have hstep : ∃ (e1 : List A64MachEffect) (v1 : List UInt64) (mem1 : List UInt8) (fuel1 : Nat) (env1 : List UInt64),
              ArenaExtends nodes p.1 ∧ Sym64Wf p.1 ∧
              p.2.effects = st.effects ++ e1 ∧ v1.length = e1.length ∧
              mem1.length = mem0.length ∧ fuel1 ≤ fuel0 ∧
              ExecA64MachEffects fw peakBound m p.1 params memBase e1 effs mem0 fuel0 (effs ++ v1) mem1 fuel1 ∧
              IrEnvRelA64 f p.1 params (effs ++ v1) memBase env1 p.2 ∧
              evalV2Core m fuel1 mem1 (.instrs fi bi rest env1) = .ok (retVal, finalMem, finalFuel) ∧
              evalV2CorePeak fw m fuel1 mem1 (.instrs fi bi rest env1) ≤ peakBound := by
            cases instr with
            | const dst ty val =>
                simp only [irLowerOneInstrA64] at ho
                split at ho; rotate_left; cases ho
                obtain ⟨rfl, rfl⟩ := Option.some.inj ho
                have hty : f.valueTypes[dst]? = some ty := hwfHead
                dsimp only at hev; split at hev; rotate_left; cases hev
                obtain ⟨he1, hw1, hc1⟩ := c64_spec ⟨params, effs, memBase⟩ nodes (maskVal ty val) hw
                refine ⟨[], [], mem0, fuel0, env.set dst (maskVal ty val), he1, hw1, by simp, rfl, rfl,
                  Nat.le_refl _, by simpa using ExecA64MachEffects.nil effs mem0 fuel0, ?_, hev, ?_⟩
                · simpa using irEnvRelA64_set (extraEffs := []) he1 (by simpa using hr.2.2.2.1) ⟨[], by simp⟩
                    hr hty hc1 (maskVal_idemp ty val)
                · simp only [evalV2CorePeak] at hpk; split at hpk <;> first | exact hpk | cases hpk
            | copy dst src =>
                simp only [irLowerOneInstrA64] at ho
                split at ho; rotate_left; cases ho
                cases hd : st.valDef[src]? with
                | none => simp [hd] at ho
                | some b => cases b with | false => simp [hd] at ho | true =>
                  cases hs : st.valSym[src]? with
                  | none => simp [hd, hs] at ho
                  | some sv =>
                      simp [hd, hs] at ho; obtain ⟨rfl, rfl⟩ := ho
                      obtain ⟨ty, hdt, hst⟩ := hwfHead
                      dsimp only at hev
                      cases hv : env[src]? with
                      | none => simp [hv] at hev
                      | some v =>
                          simp only [hv] at hev; split at hev; rotate_left; cases hev
                          obtain ⟨hevS, hmS⟩ := irEnvRelA64_get hr hd hs hv hst
                          refine ⟨[], [], mem0, fuel0, env.set dst v, ArenaExtends.refl _, hw, by simp, rfl,
                            rfl, Nat.le_refl _, by simpa using ExecA64MachEffects.nil effs mem0 fuel0, ?_, hev, ?_⟩
                          · simpa using irEnvRelA64_set (extraEffs := []) (ArenaExtends.refl _)
                              (by simpa using hr.2.2.2.1) ⟨[], by simp⟩ hr hdt hevS hmS
                          · simp only [evalV2CorePeak, hv] at hpk; split at hpk <;> first | exact hpk | cases hpk
            | binary dst op opTy lhs rhs =>
                simp only [irLowerOneInstrA64] at ho
                split at ho; rotate_left; cases ho
                cases hdl : st.valDef[lhs]? with
                | none => simp [hdl] at ho
                | some bl => cases bl with | false => simp [hdl] at ho | true =>
                  cases hdr : st.valDef[rhs]? with
                  | none => simp [hdl, hdr] at ho
                  | some br => cases br with | false => simp [hdl, hdr] at ho | true =>
                    cases hsl : st.valSym[lhs]? with
                    | none => simp [hdl, hdr, hsl] at ho
                    | some ls =>
                      cases hsr : st.valSym[rhs]? with
                      | none => simp [hdl, hdr, hsl, hsr] at ho
                      | some rs =>
                        simp [hdl, hdr, hsl, hsr] at ho; obtain ⟨rfl, rfl⟩ := ho
                        obtain ⟨hlTy, hrTy, hdTy⟩ := hwfHead
                        dsimp only at hev
                        cases hlv : env[lhs]? with
                        | none => simp [hlv] at hev
                        | some lv =>
                          cases hrv : env[rhs]? with
                          | none => simp [hlv, hrv] at hev
                          | some rv =>
                            simp only [hlv, hrv] at hev; split at hev; rotate_left; cases hev
                            obtain ⟨hevl, hml⟩ := irEnvRelA64_get hr hdl hsl hlv hlTy
                            obtain ⟨hevr, hmr⟩ := irEnvRelA64_get hr hdr hsr hrv hrTy
                            obtain ⟨he1, hw1, ho1⟩ := lowerBinOpSymA64_spec ⟨params, effs, memBase⟩ nodes hw op opTy ls rs lv rv hevl hevr hml hmr
                            refine ⟨[], [], mem0, fuel0, env.set dst (evalBinOpV2 op opTy lv rv), he1, hw1, by simp, rfl,
                              rfl, Nat.le_refl _, by simpa using ExecA64MachEffects.nil effs mem0 fuel0, ?_, hev, ?_⟩
                            · simpa using irEnvRelA64_set (extraEffs := []) he1
                                (by simpa using hr.2.2.2.1) ⟨[], by simp⟩ hr hdTy ho1 (evalBinOpV2_canonical op opTy lv rv)
                            · simp only [evalV2CorePeak, hlv, hrv] at hpk; split at hpk <;> first | exact hpk | cases hpk
            | cast dst op srcTy dstTy src =>
                simp only [irLowerOneInstrA64] at ho
                split at ho; rotate_left; cases ho
                cases hd : st.valDef[src]? with
                | none => simp [hd] at ho
                | some b => cases b with | false => simp [hd] at ho | true =>
                  cases hs : st.valSym[src]? with
                  | none => simp [hd, hs] at ho
                  | some sv =>
                      simp [hd, hs] at ho; obtain ⟨rfl, rfl⟩ := ho
                      obtain ⟨hcv, hst, hdt⟩ := hwfHead
                      dsimp only at hev
                      cases hv : env[src]? with
                      | none => simp [hv] at hev
                      | some v =>
                          simp only [hv] at hev; split at hev; rotate_left; cases hev
                          obtain ⟨hevS, hmS⟩ := irEnvRelA64_get hr hd hs hv hst
                          obtain ⟨he1, hw1, ho1⟩ := lowerCastSymA64_spec ⟨params, effs, memBase⟩ nodes hw op srcTy dstTy sv v hcv hevS hmS
                          refine ⟨[], [], mem0, fuel0, env.set dst (evalCastV2 op srcTy dstTy v), he1, hw1, by simp, rfl,
                            rfl, Nat.le_refl _, by simpa using ExecA64MachEffects.nil effs mem0 fuel0, ?_, hev, ?_⟩
                          · simpa using irEnvRelA64_set (extraEffs := []) he1
                              (by simpa using hr.2.2.2.1) ⟨[], by simp⟩ hr hdt ho1 (evalCastV2_canonical op srcTy dstTy v)
                          · simp only [evalV2CorePeak, hv] at hpk; split at hpk <;> first | exact hpk | cases hpk
            | load dst width signed dstTy addr =>
                simp only [irLowerOneInstrA64] at ho
                split at ho; rotate_left; cases ho
                cases hd : st.valDef[addr]? with
                | none => simp [hd] at ho
                | some b => cases b with | false => simp [hd] at ho | true =>
                  cases hs : st.valSym[addr]? with
                  | none => simp [hd, hs] at ho
                  | some av =>
                      simp [hd, hs] at ho; obtain ⟨rfl, rfl⟩ := ho
                      obtain ⟨hat, hfit, hdt⟩ := hwfHead
                      dsimp only at hev
                      cases hav : env[addr]? with
                      | none => simp [hav] at hev
                      | some addrVal =>
                          simp only [hav] at hev; split at hev; rotate_left; cases hev
                          cases hld : memLoadLE mem0 addrVal.toUInt32 width with
                          | error _ => simp [hld] at hev
                          | ok raw =>
                              simp only [hld] at hev
                              obtain ⟨hevA, _⟩ := irEnvRelA64_get hr hd hs hav hat
                              have hraw := memLoadLE_raw_masked hld
                              obtain ⟨newEff, effVal, he1, hw1, heffEq, hmatch, hval1⟩ :=
                                irLowerLoadA64_spec ⟨params, effs, memBase⟩ nodes hw width signed dstTy av st.effects raw hfit hraw hr.2.2.2.1
                              cases newEff with
                              | load64 w s d a =>
                                  obtain ⟨rfl, rfl, rfl⟩ := hmatch
                                  let loaded := if signed then maskVal dstTy (sextToU64 w.asIntTy raw) else maskVal dstTy raw
                                  have hlm : maskVal dstTy loaded = loaded := by
                                    dsimp only [loaded]; cases signed <;> exact maskVal_idemp dstTy _
                                  refine ⟨[.load64 w s d a], [if s then maskSf d (sextToU64 w.asIntTy raw) else raw],
                                    mem0, fuel0, env.set dst loaded, he1, hw1, heffEq, rfl, rfl, Nat.le_refl _,
                                    .load64 (evalSym64_ext _ he1 hevA) hld (by simpa using ExecA64MachEffects.nil _ mem0 fuel0), ?_, hev, ?_⟩
                                  · have hrel_next := by
                                      let lres := irLowerLoadA64 nodes w signed dstTy a st.effects
                                      exact irEnvRelA64_set (extraEffs := [.load64 w s d a]) he1
                                        (by rw [List.length_append, List.length_append, hr.2.2.2.1]; rfl)
                                        ⟨[_], rfl⟩ hr hdt hval1 hlm
                                    have heffL : (irLowerLoadA64 nodes w signed dstTy a st.effects).2.1 = st.effects ++ [A64MachEffect.load64 w s d a] := heffEq
                                    change IrEnvRelA64 f (irLowerLoadA64 nodes w signed dstTy a st.effects).1 params _ memBase (env.set dst loaded)
                                      { valSym := st.valSym.set dst (irLowerLoadA64 nodes w signed dstTy a st.effects).2.2,
                                        valDef := st.valDef.set dst true,
                                        effects := (irLowerLoadA64 nodes w signed dstTy a st.effects).2.1 }
                                    rw [heffL]; exact hrel_next
                                  · simp only [evalV2CorePeak, hav, hld] at hpk; split at hpk <;> first | exact hpk | cases hpk
                              | _ => cases hmatch
            | store width addr val =>
                simp only [irLowerOneInstrA64] at ho
                split at ho; rotate_left; cases ho
                cases hda : st.valDef[addr]? with
                | none => simp [hda] at ho
                | some ba => cases ba with | false => simp [hda] at ho | true =>
                  cases hdv : st.valDef[val]? with
                  | none => simp [hda, hdv] at ho
                  | some bv => cases bv with | false => simp [hda, hdv] at ho | true =>
                    cases hsa : st.valSym[addr]? with
                    | none => simp [hda, hdv, hsa] at ho
                    | some av =>
                      cases hsv : st.valSym[val]? with
                      | none => simp [hda, hdv, hsa, hsv] at ho
                      | some vv =>
                        simp [hda, hdv, hsa, hsv] at ho; obtain ⟨rfl, rfl⟩ := ho
                        obtain ⟨hat, vty, hvt, _⟩ := hwfHead
                        dsimp only at hev
                        cases hav : env[addr]? with
                        | none => simp [hav] at hev
                        | some addrVal =>
                          cases hvv : env[val]? with
                          | none => simp [hav, hvv] at hev
                          | some storeVal =>
                            simp only [hav, hvv] at hev
                            cases hst : memStoreLE mem0 addrVal.toUInt32 width storeVal with
                            | error _ => simp [hst] at hev
                            | ok mem1 =>
                                simp only [hst] at hev
                                obtain ⟨hevA, _⟩ := irEnvRelA64_get hr hda hsa hav hat
                                obtain ⟨hevV, _⟩ := irEnvRelA64_get hr hdv hsv hvv hvt
                                refine ⟨[.store64 width av vv], [0], mem1, fuel0, env, ArenaExtends.refl _, hw, rfl, rfl,
                                  memStoreLE_length hst, Nat.le_refl _,
                                  .store64 hevA hevV hst (by simpa using ExecA64MachEffects.nil (effs ++ [0]) mem1 fuel0), ?_, hev, ?_⟩
                                · exact ⟨hr.1, hr.2.1, hr.2.2.1, by simp [hr.2.2.2.1],
                                    fun id hid => by
                                      have h := hr.2.2.2.2 id hid
                                      cases hdef : st.valDef[id]? <;> cases hsym : st.valSym[id]? <;>
                                        cases henv : env[id]? <;> cases hty' : f.valueTypes[id]? <;>
                                        simp only [hdef, hsym, henv, hty'] at h ⊢
                                      all_goals try trivial
                                      rename_i b _ _ _
                                      cases b
                                      · trivial
                                      · exact ⟨evalSym64_eff_append ⟨params, effs, memBase⟩ nodes [0] h.1, h.2⟩⟩
                                · simp only [evalV2CorePeak, hav, hvv, hst] at hpk; exact hpk
            | call dst callee args =>
                simp only [irLowerOneInstrA64] at ho
                split at ho; rotate_left; cases ho
                cases hg : gatherSyms st.valSym st.valDef args with
                | none => simp [hg] at ho
                | some callArgs =>
                    simp [hg] at ho; obtain ⟨rfl, rfl⟩ := ho
                    dsimp only at hev; split at hev; rotate_left; cases hev
                    cases hga : gatherArgs env args with
                    | error _ => simp [hga] at hev
                    | ok argVals =>
                        simp only [hga] at hev
                        cases fuel0 with
                        | zero => simp at hev
                        | succ fuel' =>
                            cases hcf : m.functions[callee]? with
                            | none => simp [hcf] at hev
                            | some cf =>
                                cases hcb : cf.blocks[0]? with
                                | none => simp [hcf, hcb] at hev
                                | some cb0 =>
                                    cases hbp : bindParams cf.valueTypes.length cf.valueTypes cb0.params argVals with
                                    | error _ => simp [hcf, hcb, hbp] at hev
                                    | ok cenv =>
                                        simp only [hcf, hcb, hbp] at hev
                                        cases hcall : evalV2Core m fuel' mem0 (.block callee 0 cenv) with
                                        | error _ => simp [hcall] at hev
                                        | ok res =>
                                            simp only [hcall] at hev
                                            obtain ⟨he1, hw1, _, hget1⟩ := intern64_spec nodes (.eff st.effects.length) hw trivial
                                            have ⟨hlen, hall⟩ := gatherSyms_eval hr hg hga
                                            have hretCanon : maskVal cf.retTy res.1 = res.1 :=
                                              evalV2Core_ret_canonical fuel' mem0 (.block callee 0 cenv) res.1 res.2.1 res.2.2 rfl hcf hcall
                                            have hdstTy : f.valueTypes[dst]? = some cf.retTy :=
                                              hcallTy callee dst args (List.mem_cons_self ..) cf hcf
                                            simp only [evalV2CorePeak, hga, hcf, hcb, hbp, hcall] at hpk
                                            split at hpk
                                            · have hpkCall : fw callee + evalV2CorePeak fw m fuel' mem0 (.block callee 0 cenv) ≤ peakBound := by
                                                simp only [evalV2CorePeak, hcf, hcb]
                                                exact Nat.le_trans (Nat.le_max_left _ _) hpk
                                              have hpkRest : evalV2CorePeak fw m (min res.2.2 fuel') res.2.1 (.instrs fi bi rest (env.set dst res.1)) ≤ peakBound := Nat.le_trans (Nat.le_max_right _ _) hpk
                                              have hval1 : evalSym64 ⟨params, effs ++ [res.1], memBase⟩ (intern64 nodes (.eff st.effects.length)).1
                                                  (intern64 nodes (.eff st.effects.length)).2 = some res.1 := by
                                                rw [evalSym64_eff_eq _ hget1, ← hr.2.2.2.1]; simp
                                              have hargs1 : ∀ i (hi : i < callArgs.length), ∃ v,
                                                  evalSym64 ⟨params, effs, memBase⟩ (intern64 nodes (.eff st.effects.length)).1 callArgs[i] = some v ∧ argVals[i]? = some v := by
                                                intro i hi
                                                obtain ⟨v, hv1, hv2⟩ := hall i hi
                                                exact ⟨v, evalSym64_ext _ he1 hv1, hv2⟩
                                              refine ⟨[.call callee callArgs], [res.1], res.2.1, min res.2.2 fuel', env.set dst res.1,
                                                he1, hw1, rfl, rfl,
                                                evalV2Core_mem_length fuel' mem0 (.block callee 0 cenv) res.1 res.2.1 res.2.2 hcall,
                                                Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ fuel'),
                                                .call hargs1 hlen.symm ⟨cf, cb0, cenv, hcf, hcb, hbp,
                                                  gatherSyms_eval_masked hr hg hga (hcallArgTy callee dst args (List.mem_cons_self ..) cf cb0 hcf hcb),
                                                  hcall, hpkCall⟩ (by simpa using ExecA64MachEffects.nil _ _ _),
                                                irEnvRelA64_set (extraEffs := [.call callee callArgs]) he1
                                                  (by rw [List.length_append, List.length_append, hr.2.2.2.1]; rfl)
                                                  ⟨[res.1], rfl⟩ hr hdstTy hval1 hretCanon,
                                                hev, hpkRest⟩
                                            · rename_i hne; exact absurd (by omega) hne
          obtain ⟨e1, v1, mem1, fuel1, env1, he1, hw1, heff1, hvlen1, hmlen1, hfle1, hex1, hr1, hev1, hpk1⟩ := hstep
          obtain ⟨e2, v2, memMid, fuelMid, envMid, he2, hw2, heff2, hvlen2, hmlen2, hfle2, hex2, hr2, hev2, hpk2⟩ :=
            irLowerInstrsA64_sim hw1 hwfTail hcallTail hcallArgTail hr1 hl hev1 hpk1
          -- Note: append hex1 (extended to nodesEnd) with hex2!
          have hex1' := execA64MachEffects_ext he2 hex1
          have happ : ExecA64MachEffects fw peakBound m nodesEnd params memBase (e1 ++ e2) effs mem0 fuel0 (effs ++ (v1 ++ v2)) memMid fuelMid := by
            rw [List.append_assoc] at hex2
            exact execA64MachEffects_append hex1' hex2
          refine ⟨e1 ++ e2, v1 ++ v2, memMid, fuelMid, envMid, he1.trans he2, hw2,
            by rw [heff2, heff1, List.append_assoc],
            by rw [List.length_append, List.length_append, hvlen1, hvlen2],
            hmlen2.trans hmlen1, Nat.le_trans hfle2 hfle1,
            happ, by rwa [List.append_assoc] at hr2, hev2, hpk2⟩

private theorem evalV2CorePeak_zero_fw {m : ModuleV2} :
    ∀ (fuel : Nat) (mem : List UInt8) (t : EvalTarget), evalV2CorePeak (fun _ => 0) m fuel mem t = 0 := by
  have go : ∀ (fuel : Nat) (ih : ∀ f', f' < fuel → ∀ mem t, evalV2CorePeak (fun _ => 0) m f' mem t = 0)
      (fi bi : Nat) (mem : List UInt8) (remI : List InstrV2) (env : List UInt64),
      evalV2CorePeak (fun _ => 0) m fuel mem (.instrs fi bi remI env) = 0 := by
    intro fuel ih fi bi mem remI
    induction remI generalizing mem with
    | nil =>
        intro env; rw [evalV2CorePeak.eq_def]; dsimp only
        cases m.functions[fi]? with
        | none => rfl
        | some f =>
            dsimp only
            cases f.blocks[bi]? with
            | none => rfl
            | some b =>
                dsimp only
                cases b.term with
                | ret _ | trap => rfl
                | jump target args =>
                    dsimp only
                    cases fuel with
                    | zero => rfl
                    | succ k =>
                        dsimp only
                        cases f.blocks[target]? with
                        | none => rfl
                        | some tb =>
                            dsimp only
                            cases gatherArgs env args with
                            | error _ => rfl
                            | ok na =>
                                dsimp only
                                cases bindParams f.valueTypes.length f.valueTypes tb.params na with
                                | error _ => rfl
                                | ok ne => exact ih k (Nat.lt_succ_self k) mem _
                | brIf cond tt ta et ea =>
                    dsimp only
                    cases fuel with
                    | zero => rfl
                    | succ k =>
                        dsimp only
                        cases env[cond]? with
                        | none => rfl
                        | some cv =>
                            dsimp only
                            cases f.blocks[(if (cv != 0) = true then (tt, ta) else (et, ea)).1]? with
                            | none => rfl
                            | some tb =>
                                dsimp only
                                cases gatherArgs env (if (cv != 0) = true then (tt, ta) else (et, ea)).2 with
                                | error _ => rfl
                                | ok na =>
                                    dsimp only
                                    cases bindParams f.valueTypes.length f.valueTypes tb.params na with
                                    | error _ => rfl
                                    | ok ne => exact ih k (Nat.lt_succ_self k) mem _
    | cons instr rest ihR =>
        intro env; rw [evalV2CorePeak.eq_def]; dsimp only
        cases instr with
        | const _ _ _ => dsimp only; split <;> first | exact ihR mem _ | rfl
        | copy _ src => dsimp only; cases env[src]? <;> first | rfl | (dsimp only; split <;> first | exact ihR mem _ | rfl)
        | binary _ _ _ lhs rhs => dsimp only; cases env[lhs]? <;> first | rfl | (cases env[rhs]? <;> first | rfl | (dsimp only; split <;> first | exact ihR mem _ | rfl))
        | cast _ _ _ _ src => dsimp only; cases env[src]? <;> first | rfl | (dsimp only; split <;> first | exact ihR mem _ | rfl)
        | load _ w _ _ addr =>
            dsimp only
            cases env[addr]? with
            | none => rfl
            | some av =>
                dsimp only; split
                · cases memLoadLE mem av.toUInt32 w with
                  | error _ => rfl
                  | ok _ => exact ihR mem _
                · rfl
        | store w addr val =>
            dsimp only
            cases env[addr]? with
            | none => rfl
            | some av =>
                cases env[val]? with
                | none => rfl
                | some vv =>
                    dsimp only
                    cases memStoreLE mem av.toUInt32 w vv with
                    | error _ => rfl
                    | ok m' => exact ihR m' _
        | call dst callee args =>
            dsimp only; split
            · cases gatherArgs env args with
              | error _ => rfl
              | ok ca =>
                  cases fuel with
                  | zero => rfl
                  | succ k =>
                      dsimp only
                      cases m.functions[callee]? with
                      | none => rfl
                      | some cf =>
                          dsimp only
                          cases cf.blocks[0]? with
                          | none => rfl
                          | some cb0 =>
                              dsimp only
                              cases bindParams cf.valueTypes.length cf.valueTypes cb0.params ca with
                              | error _ => rfl
                              | ok cenv =>
                                  dsimp only
                                  cases evalV2Core m k mem (.block callee 0 cenv) with
                                  | error e =>
                                      cases e <;> try rfl
                                      rw [ih k (Nat.lt_succ_self k) mem (.block callee 0 cenv)]
                                  | ok res =>
                                      dsimp only
                                      rcases res with ⟨rv, m2, rf⟩
                                      dsimp only
                                      rw [ih k (Nat.lt_succ_self k) mem (.block callee 0 cenv),
                                          ih (min rf k) (Nat.lt_succ_of_le (Nat.min_le_right _ _)) m2 _]
                                      rfl
            · rfl
  intro fuel
  refine Nat.strongRecOn fuel fun fuel ih mem t => ?_
  cases t with
  | block fi bi env =>
      rw [evalV2CorePeak.eq_def]; dsimp only
      cases m.functions[fi]? with
      | none => rfl
      | some f =>
          dsimp only
          cases f.blocks[bi]? with
          | none => rfl
          | some b => exact go fuel ih fi bi mem b.instrs env
  | instrs fi bi remI env => exact go fuel ih fi bi mem remI env

/-- Single-block instruction-list lowering simulation for `.trapped` runs while respecting `peakBound`. -/
theorem irLowerInstrsA64_sim_trapped {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2} {f : FunctionV2}
    {fi bi : Nat} {params : List UInt64} {memBase : UInt64} :
    ∀ {instrs : List InstrV2} {nodes nodesEnd : List Sym64} {st stEnd : IrLowerStateA64}
      {effs : List UInt64} {env : List UInt64} {mem0 : List UInt8}
      {fuel0 : Nat},
      Sym64Wf nodes →
      (∀ ins ∈ instrs, InstrWfA64 f ins) →
      (∀ callee dst args, .call dst callee args ∈ instrs →
        ∀ cf, m.functions[callee]? = some cf → f.valueTypes[dst]? = some cf.retTy) →
      (∀ callee dst args, .call dst callee args ∈ instrs →
        ∀ cf cb0, m.functions[callee]? = some cf → cf.blocks[0]? = some cb0 →
        ∀ (j a p : Nat), args[j]? = some a → cb0.params[j]? = some p → ∃ ty, f.valueTypes[a]? = some ty ∧ cf.valueTypes[p]? = some ty) →
      IrEnvRelA64 f nodes params effs memBase env st →
      irLowerInstrsA64 m f.valueTypes.length nodes instrs st = some (nodesEnd, stEnd) →
      evalV2Core m fuel0 mem0 (.instrs fi bi instrs env) = .error .trapped →
      evalV2CorePeak fw m fuel0 mem0 (.instrs fi bi instrs env) ≤ peakBound →
      (∃ extraEffs,
        ArenaExtends nodes nodesEnd ∧ Sym64Wf nodesEnd ∧
        stEnd.effects = st.effects ++ extraEffs ∧
        ExecA64MachEffectsTrap fw peakBound m nodesEnd params memBase extraEffs effs mem0 fuel0) ∨
      (∃ extraEffs extraVals memMid fuelMid envMid,
        ArenaExtends nodes nodesEnd ∧ Sym64Wf nodesEnd ∧
        stEnd.effects = st.effects ++ extraEffs ∧
        extraVals.length = extraEffs.length ∧
        memMid.length = mem0.length ∧
        fuelMid ≤ fuel0 ∧
        ExecA64MachEffects fw peakBound m nodesEnd params memBase extraEffs effs mem0 fuel0 (effs ++ extraVals) memMid fuelMid ∧
        IrEnvRelA64 f nodesEnd params (effs ++ extraVals) memBase envMid stEnd ∧
        evalV2Core m fuelMid memMid (.instrs fi bi [] envMid) = .error .trapped ∧
        evalV2CorePeak fw m fuelMid memMid (.instrs fi bi [] envMid) ≤ peakBound)
  | [], nodes, _, st, _, effs, env, mem0, fuel0, hw, _, _, _, hr, hl, hev, hpk => by
      simp [irLowerInstrsA64] at hl; obtain ⟨rfl, rfl⟩ := hl
      exact Or.inr ⟨[], [], mem0, fuel0, env, ArenaExtends.refl _, hw, by simp, rfl,
        rfl, Nat.le_refl _, by simpa using ExecA64MachEffects.nil (fw := fw) (peakBound := peakBound) (m := m) (nodes := nodes) (params := params) (memBase := memBase) effs mem0 fuel0, by simpa using hr, hev, hpk⟩
  | instr :: rest, nodes, nodesEnd, st, stEnd, effs, env, mem0, fuel0,
      hw, hiwf, hcallTy, hcallArgTy, hr, hl, hev, hpk => by
      simp only [irLowerInstrsA64] at hl
      cases ho : irLowerOneInstrA64 m f.valueTypes.length nodes instr st with
      | none => simp [ho] at hl
      | some p =>
          simp only [ho] at hl
          have hwfHead := hiwf instr (List.mem_cons_self ..)
          have hwfTail : ∀ ins ∈ rest, InstrWfA64 f ins := fun ins hm => hiwf ins (List.mem_cons_of_mem _ hm)
          have hcallTail : ∀ callee dst args, .call dst callee args ∈ rest →
              ∀ cf, m.functions[callee]? = some cf → f.valueTypes[dst]? = some cf.retTy :=
            fun c d a hm => hcallTy c d a (List.mem_cons_of_mem _ hm)
          have hcallArgTail : ∀ callee dst args, .call dst callee args ∈ rest →
              ∀ cf cb0, m.functions[callee]? = some cf → cf.blocks[0]? = some cb0 →
              ∀ (j a p : Nat), args[j]? = some a → cb0.params[j]? = some p → ∃ ty, f.valueTypes[a]? = some ty ∧ cf.valueTypes[p]? = some ty :=
            fun c d a hm => hcallArgTy c d a (List.mem_cons_of_mem _ hm)
          have hwfRest : ∀ {ns nsE : List Sym64} {s sE : IrLowerStateA64},
              Sym64Wf ns →
              (∀ (id : Nat), s.valDef[id]? = some true → ∀ sym, s.valSym[id]? = some sym → sym < ns.length) →
              irLowerInstrsA64 m f.valueTypes.length ns rest s = some (nsE, sE) →
              ArenaExtends ns nsE ∧ Sym64Wf nsE ∧ ∃ ex, sE.effects = s.effects ++ ex := fun hw' hs' h' => by
            have ⟨he, hwf', _, _, _, ex⟩ := irLowerInstrsA64_wf hw' hs' h'
            exact ⟨he, hwf', ex⟩
          have hrelSyms : ∀ {ns : List Sym64} {e : List UInt64} {es : List UInt64} {s : IrLowerStateA64},
              IrEnvRelA64 f ns params es memBase e s →
              ∀ (id : Nat), s.valDef[id]? = some true → ∀ sym, s.valSym[id]? = some sym → sym < ns.length := by
            intro ns e es s hrel id hd sym hsy
            have hlt : id < s.valSym.length := lt_length_of_getElem?_some hsy
            rw [hrel.2.1] at hlt
            have hrelId := hrel.2.2.2.2 id hlt
            have hltE : id < e.length := by rw [hrel.1]; exact hlt
            have ⟨v, hv⟩ : ∃ v, e[id]? = some v := ⟨e[id], List.getElem?_eq_getElem hltE⟩
            have ⟨ty, hty⟩ : ∃ ty, f.valueTypes[id]? = some ty := ⟨f.valueTypes[id], List.getElem?_eq_getElem hlt⟩
            simp only [hd, hsy, hv, hty] at hrelId
            exact evalSym64_lt _ hrelId.1
          have hstep :
              (∃ e1, ArenaExtends nodes p.1 ∧ Sym64Wf p.1 ∧
                (∀ (id : Nat), p.2.valDef[id]? = some true → ∀ sym, p.2.valSym[id]? = some sym → sym < p.1.length) ∧
                p.2.effects = st.effects ++ e1 ∧
                ExecA64MachEffectsTrap fw peakBound m p.1 params memBase e1 effs mem0 fuel0) ∨
              (∃ e1 v1 mem1 fuel1 env1,
                ArenaExtends nodes p.1 ∧ Sym64Wf p.1 ∧
                p.2.effects = st.effects ++ e1 ∧ v1.length = e1.length ∧
                mem1.length = mem0.length ∧ fuel1 ≤ fuel0 ∧
                ExecA64MachEffects fw peakBound m p.1 params memBase e1 effs mem0 fuel0 (effs ++ v1) mem1 fuel1 ∧
                IrEnvRelA64 f p.1 params (effs ++ v1) memBase env1 p.2 ∧
                evalV2Core m fuel1 mem1 (.instrs fi bi rest env1) = .error .trapped ∧
                evalV2CorePeak fw m fuel1 mem1 (.instrs fi bi rest env1) ≤ peakBound) := by
            rw [evalV2Core.eq_def] at hev; dsimp only at hev
            cases instr with
            | const dst ty val =>
                simp only [irLowerOneInstrA64] at ho
                split at ho; rotate_left; cases ho
                obtain ⟨rfl, rfl⟩ := Option.some.inj ho
                dsimp only at hev; split at hev; rotate_left; cases hev
                obtain ⟨he1, hw1, hc1⟩ := c64_spec ⟨params, effs, memBase⟩ nodes (maskVal ty val) hw
                exact Or.inr ⟨[], [], mem0, fuel0, env.set dst (maskVal ty val), he1, hw1, by simp, rfl,
                  rfl, Nat.le_refl _, by simpa using ExecA64MachEffects.nil effs mem0 fuel0,
                  by simpa using irEnvRelA64_set (extraEffs := []) he1 (by simpa using hr.2.2.2.1) ⟨[], by simp⟩
                       hr hwfHead hc1 (maskVal_idemp ty val), hev,
                  by simp only [evalV2CorePeak] at hpk; split at hpk <;> first | exact hpk | cases hpk⟩
            | copy dst src =>
                simp only [irLowerOneInstrA64] at ho
                split at ho; rotate_left; cases ho
                cases hd : st.valDef[src]? with
                | none => simp [hd] at ho
                | some b => cases b with | false => simp [hd] at ho | true =>
                  cases hs : st.valSym[src]? with
                  | none => simp [hd, hs] at ho
                  | some sv =>
                      simp [hd, hs] at ho; obtain ⟨rfl, rfl⟩ := ho
                      obtain ⟨ty, hdt, hst⟩ := hwfHead
                      dsimp only at hev
                      cases hv : env[src]? with
                      | none => simp [hv] at hev
                      | some v =>
                          simp only [hv] at hev; split at hev; rotate_left; cases hev
                          obtain ⟨hevS, hmS⟩ := irEnvRelA64_get hr hd hs hv hst
                          exact Or.inr ⟨[], [], mem0, fuel0, env.set dst v, ArenaExtends.refl _, hw, by simp, rfl,
                            rfl, Nat.le_refl _, by simpa using ExecA64MachEffects.nil effs mem0 fuel0,
                            by simpa using irEnvRelA64_set (extraEffs := []) (ArenaExtends.refl _)
                                 (by simpa using hr.2.2.2.1) ⟨[], by simp⟩ hr hdt hevS hmS, hev,
                            by simp only [evalV2CorePeak, hv] at hpk; split at hpk <;> first | exact hpk | cases hpk⟩
            | binary dst op opTy lhs rhs =>
                simp only [irLowerOneInstrA64] at ho
                split at ho; rotate_left; cases ho
                cases hdl : st.valDef[lhs]? with
                | none => simp [hdl] at ho
                | some bl => cases bl with | false => simp [hdl] at ho | true =>
                  cases hdr : st.valDef[rhs]? with
                  | none => simp [hdl, hdr] at ho
                  | some br => cases br with | false => simp [hdl, hdr] at ho | true =>
                    cases hsl : st.valSym[lhs]? with
                    | none => simp [hdl, hdr, hsl] at ho
                    | some ls =>
                      cases hsr : st.valSym[rhs]? with
                      | none => simp [hdl, hdr, hsl, hsr] at ho
                      | some rs =>
                        simp [hdl, hdr, hsl, hsr] at ho; obtain ⟨rfl, rfl⟩ := ho
                        obtain ⟨hlTy, hrTy, hdTy⟩ := hwfHead
                        dsimp only at hev
                        cases hlv : env[lhs]? with
                        | none => simp [hlv] at hev
                        | some lv =>
                          cases hrv : env[rhs]? with
                          | none => simp [hlv, hrv] at hev
                          | some rv =>
                            simp only [hlv, hrv] at hev; split at hev; rotate_left; cases hev
                            obtain ⟨hevl, hml⟩ := irEnvRelA64_get hr hdl hsl hlv hlTy
                            obtain ⟨hevr, hmr⟩ := irEnvRelA64_get hr hdr hsr hrv hrTy
                            obtain ⟨he1, hw1, ho1⟩ := lowerBinOpSymA64_spec ⟨params, effs, memBase⟩ nodes hw op opTy ls rs lv rv hevl hevr hml hmr
                            exact Or.inr ⟨[], [], mem0, fuel0, env.set dst (evalBinOpV2 op opTy lv rv), he1, hw1, by simp, rfl,
                              rfl, Nat.le_refl _, by simpa using ExecA64MachEffects.nil effs mem0 fuel0,
                              by simpa using irEnvRelA64_set (extraEffs := []) he1
                                   (by simpa using hr.2.2.2.1) ⟨[], by simp⟩ hr hdTy ho1 (evalBinOpV2_canonical op opTy lv rv), hev,
                              by simp only [evalV2CorePeak, hlv, hrv] at hpk; split at hpk <;> first | exact hpk | cases hpk⟩
            | cast dst op srcTy dstTy src =>
                simp only [irLowerOneInstrA64] at ho
                split at ho; rotate_left; cases ho
                cases hd : st.valDef[src]? with
                | none => simp [hd] at ho
                | some b => cases b with | false => simp [hd] at ho | true =>
                  cases hs : st.valSym[src]? with
                  | none => simp [hd, hs] at ho
                  | some sv =>
                      simp [hd, hs] at ho; obtain ⟨rfl, rfl⟩ := ho
                      obtain ⟨hcv, hst, hdt⟩ := hwfHead
                      dsimp only at hev
                      cases hv : env[src]? with
                      | none => simp [hv] at hev
                      | some v =>
                          simp only [hv] at hev; split at hev; rotate_left; cases hev
                          obtain ⟨hevS, hmS⟩ := irEnvRelA64_get hr hd hs hv hst
                          obtain ⟨he1, hw1, ho1⟩ := lowerCastSymA64_spec ⟨params, effs, memBase⟩ nodes hw op srcTy dstTy sv v hcv hevS hmS
                          exact Or.inr ⟨[], [], mem0, fuel0, env.set dst (evalCastV2 op srcTy dstTy v), he1, hw1, by simp, rfl,
                            rfl, Nat.le_refl _, by simpa using ExecA64MachEffects.nil effs mem0 fuel0,
                            by simpa using irEnvRelA64_set (extraEffs := []) he1
                                 (by simpa using hr.2.2.2.1) ⟨[], by simp⟩ hr hdt ho1 (evalCastV2_canonical op srcTy dstTy v), hev,
                            by simp only [evalV2CorePeak, hv] at hpk; split at hpk <;> first | exact hpk | cases hpk⟩
            | load dst width signed dstTy addr =>
                simp only [irLowerOneInstrA64] at ho
                split at ho; rotate_left; cases ho
                cases hd : st.valDef[addr]? with
                | none => simp [hd] at ho
                | some b => cases b with | false => simp [hd] at ho | true =>
                  cases hs : st.valSym[addr]? with
                  | none => simp [hd, hs] at ho
                  | some av =>
                      simp [hd, hs] at ho; obtain ⟨rfl, rfl⟩ := ho
                      obtain ⟨hat, hfit, hdt⟩ := hwfHead
                      dsimp only at hev
                      cases hav : env[addr]? with
                      | none => simp [hav] at hev
                      | some addrVal =>
                          simp only [hav] at hev; split at hev; rotate_left; cases hev
                          obtain ⟨hevA, _⟩ := irEnvRelA64_get hr hd hs hav hat
                          cases hld : memLoadLE mem0 addrVal.toUInt32 width with
                          | error e =>
                              simp [hld] at hev; subst hev
                              unfold memLoadLE at hld; dsimp only at hld
                              split at hld
                              · cases hld
                              · split at hld <;> cases hld
                          | ok raw =>
                              simp only [hld] at hev
                              have hraw := memLoadLE_raw_masked hld
                              obtain ⟨newEff, effVal, he1, hw1, heffEq, hmatch, hval1⟩ :=
                                irLowerLoadA64_spec ⟨params, effs, memBase⟩ nodes hw width signed dstTy av st.effects raw hfit hraw hr.2.2.2.1
                              cases newEff with
                              | load64 w s d a =>
                                  obtain ⟨rfl, rfl, rfl⟩ := hmatch
                                  let loaded := if signed then maskVal dstTy (sextToU64 w.asIntTy raw) else maskVal dstTy raw
                                  have hlm : maskVal dstTy loaded = loaded := by
                                    dsimp only [loaded]; cases signed <;> exact maskVal_idemp dstTy _
                                  exact Or.inr ⟨[.load64 w s d a], [if s then maskSf d (sextToU64 w.asIntTy raw) else raw],
                                    mem0, fuel0, env.set dst loaded, he1, hw1, heffEq, rfl, rfl, Nat.le_refl _,
                                    .load64 (evalSym64_ext _ he1 hevA) hld (by simpa using ExecA64MachEffects.nil _ mem0 fuel0),
                                    by have hrel_next := irEnvRelA64_set (extraEffs := [.load64 w s d a]) he1
                                         (by rw [List.length_append, List.length_append, hr.2.2.2.1]; rfl)
                                         ⟨[_], rfl⟩ hr hdt hval1 hlm
                                       have heffL : (irLowerLoadA64 nodes w signed dstTy a st.effects).2.1 = st.effects ++ [A64MachEffect.load64 w s d a] := heffEq
                                       change IrEnvRelA64 f (irLowerLoadA64 nodes w signed dstTy a st.effects).1 params _ memBase (env.set dst loaded)
                                         { valSym := st.valSym.set dst (irLowerLoadA64 nodes w signed dstTy a st.effects).2.2,
                                           valDef := st.valDef.set dst true,
                                           effects := (irLowerLoadA64 nodes w signed dstTy a st.effects).2.1 }
                                       rw [heffL]; exact hrel_next, hev,
                                    by simp only [evalV2CorePeak, hav, hld] at hpk; split at hpk <;> first | exact hpk | cases hpk⟩
                              | _ => cases hmatch
            | store width addr val =>
                simp only [irLowerOneInstrA64] at ho
                split at ho; rotate_left; cases ho
                cases hda : st.valDef[addr]? with
                | none => simp [hda] at ho
                | some ba => cases ba with | false => simp [hda] at ho | true =>
                  cases hdv : st.valDef[val]? with
                  | none => simp [hda, hdv] at ho
                  | some bv => cases bv with | false => simp [hda, hdv] at ho | true =>
                    cases hsa : st.valSym[addr]? with
                    | none => simp [hda, hdv, hsa] at ho
                    | some av =>
                      cases hsv : st.valSym[val]? with
                      | none => simp [hda, hdv, hsa, hsv] at ho
                      | some vv =>
                        simp [hda, hdv, hsa, hsv] at ho; obtain ⟨rfl, rfl⟩ := ho
                        obtain ⟨hat, vty, hvt, _⟩ := hwfHead
                        dsimp only at hev
                        cases hav : env[addr]? with
                        | none => simp [hav] at hev
                        | some addrVal =>
                          cases hvv : env[val]? with
                          | none => simp [hav, hvv] at hev
                          | some storeVal =>
                            simp only [hav, hvv] at hev
                            obtain ⟨hevA, _⟩ := irEnvRelA64_get hr hda hsa hav hat
                            obtain ⟨hevV, _⟩ := irEnvRelA64_get hr hdv hsv hvv hvt
                            cases hst : memStoreLE mem0 addrVal.toUInt32 width storeVal with
                            | error e =>
                                simp [hst] at hev; subst hev
                                unfold memStoreLE at hst; dsimp only at hst
                                split at hst
                                · cases hst
                                · split at hst <;> cases hst
                            | ok mem1 =>
                                simp only [hst] at hev
                                exact Or.inr ⟨[.store64 width av vv], [0], mem1, fuel0, env, ArenaExtends.refl _, hw, rfl, rfl,
                                  memStoreLE_length hst, Nat.le_refl _,
                                  .store64 hevA hevV hst (by simpa using ExecA64MachEffects.nil (effs ++ [0]) mem1 fuel0),
                                  ⟨hr.1, hr.2.1, hr.2.2.1, by simp [hr.2.2.2.1],
                                    fun id hid => by
                                      have h := hr.2.2.2.2 id hid
                                      cases hdef : st.valDef[id]? <;> cases hsym : st.valSym[id]? <;>
                                        cases henv : env[id]? <;> cases hty' : f.valueTypes[id]? <;>
                                        simp only [hdef, hsym, henv, hty'] at h ⊢
                                      all_goals try trivial
                                      rename_i b _ _ _
                                      cases b
                                      · trivial
                                      · exact ⟨evalSym64_eff_append ⟨params, effs, memBase⟩ nodes [0] h.1, h.2⟩⟩, hev,
                                  by simp only [evalV2CorePeak, hav, hvv, hst] at hpk; exact hpk⟩
            | call dst callee args =>
                simp only [irLowerOneInstrA64] at ho
                split at ho; rotate_left; cases ho
                cases hg : gatherSyms st.valSym st.valDef args with
                | none => simp [hg] at ho
                | some callArgs =>
                    simp [hg] at ho; obtain ⟨rfl, rfl⟩ := ho
                    dsimp only at hev; split at hev; rotate_left; cases hev
                    cases hga : gatherArgs env args with
                    | error er => simp [hga] at hev; exact absurd (hev ▸ gatherArgs_error_eq _ _ _ hga) (by decide)
                    | ok argVals =>
                        simp only [hga] at hev
                        cases fuel0 with
                        | zero => simp at hev
                        | succ fuel' =>
                            cases hcf : m.functions[callee]? with
                            | none => simp [hcf] at hev
                            | some cf =>
                                cases hcb : cf.blocks[0]? with
                                | none => simp [hcf, hcb] at hev
                                | some cb0 =>
                                    cases hbp : bindParams cf.valueTypes.length cf.valueTypes cb0.params argVals with
                                    | error er => simp [hcf, hcb, hbp] at hev; exact absurd (hev ▸ bindParams_error_eq _ _ _ _ _ hbp) (by decide)
                                    | ok cenv =>
                                        simp only [hcf, hcb, hbp] at hev
                                        obtain ⟨he1, hw1, _, hget1⟩ := intern64_spec nodes (.eff st.effects.length) hw trivial
                                        have ⟨hlen, hall⟩ := gatherSyms_eval hr hg hga
                                        have hargs1 : ∀ i (hi : i < callArgs.length), ∃ v,
                                            evalSym64 ⟨params, effs, memBase⟩ (intern64 nodes (.eff st.effects.length)).1 callArgs[i] = some v ∧ argVals[i]? = some v := by
                                          intro i hi; obtain ⟨v, hv1, hv2⟩ := hall i hi; exact ⟨v, evalSym64_ext _ he1 hv1, hv2⟩
                                        cases hcall : evalV2Core m fuel' mem0 (.block callee 0 cenv) with
                                        | error e =>
                                            simp [hcall] at hev; subst hev
                                            have hpkCall : fw callee + evalV2CorePeak fw m fuel' mem0 (.block callee 0 cenv) ≤ peakBound := by
                                              simp only [evalV2CorePeak, hga, hcf, hcb, hbp, hcall] at hpk
                                              split at hpk
                                              · simp only [evalV2CorePeak, hcf, hcb]; exact hpk
                                              · rename_i hne; exact absurd (by omega) hne
                                            have hsy1 : ∀ (id : Nat), (st.valDef.set dst true)[id]? = some true → ∀ sym,
                                                (st.valSym.set dst (intern64 nodes (.eff st.effects.length)).2)[id]? = some sym →
                                                sym < (intern64 nodes (.eff st.effects.length)).1.length := by
                                              intro id hd' sym hsy'
                                              by_cases heq : id = dst
                                              · subst heq
                                                by_cases hlt : id < st.valSym.length
                                                · rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hlt)] at hsy'
                                                  simp only [List.getElem_set_self] at hsy'; cases Option.some.inj hsy'; exact (intern64_spec nodes (.eff st.effects.length) hw trivial).2.2.1
                                                · rw [List.getElem?_eq_none (by rw [List.length_set]; omega)] at hsy'; cases hsy'
                                              · rw [List.getElem?_set_ne (Ne.symm heq)] at hd' hsy'
                                                exact Nat.lt_of_lt_of_le (hrelSyms hr id hd' sym hsy') he1.1
                                            exact Or.inl ⟨[.call callee callArgs], he1, hw1, hsy1, rfl,
                                              .callTrap hargs1 hlen.symm ⟨cf, cb0, cenv, hcf, hcb, hbp,
                                                gatherSyms_eval_masked hr hg hga (hcallArgTy callee dst args (List.mem_cons_self ..) cf cb0 hcf hcb),
                                                hcall, hpkCall⟩⟩
                                        | ok res =>
                                            simp only [hcall] at hev
                                            have hretCanon := evalV2Core_ret_canonical fuel' mem0 (.block callee 0 cenv) res.1 res.2.1 res.2.2 rfl hcf hcall
                                            have hdstTy := hcallTy callee dst args (List.mem_cons_self ..) cf hcf
                                            simp only [evalV2CorePeak, hga, hcf, hcb, hbp, hcall] at hpk
                                            split at hpk
                                            · have hpkCall : fw callee + evalV2CorePeak fw m fuel' mem0 (.block callee 0 cenv) ≤ peakBound := by
                                                simp only [evalV2CorePeak, hcf, hcb]
                                                exact Nat.le_trans (Nat.le_max_left _ _) hpk
                                              have hpkRest : evalV2CorePeak fw m (min res.2.2 fuel') res.2.1 (.instrs fi bi rest (env.set dst res.1)) ≤ peakBound :=
                                                Nat.le_trans (Nat.le_max_right _ _) hpk
                                              have hval1 : evalSym64 ⟨params, effs ++ [res.1], memBase⟩ (intern64 nodes (.eff st.effects.length)).1
                                                  (intern64 nodes (.eff st.effects.length)).2 = some res.1 := by
                                                rw [evalSym64_eff_eq _ hget1, ← hr.2.2.2.1]; simp
                                              exact Or.inr ⟨[.call callee callArgs], [res.1], res.2.1, min res.2.2 fuel', env.set dst res.1,
                                                he1, hw1, rfl, rfl,
                                                evalV2Core_mem_length fuel' mem0 (.block callee 0 cenv) res.1 res.2.1 res.2.2 hcall,
                                                Nat.le_trans (Nat.min_le_right _ _) (Nat.le_succ fuel'),
                                                .call hargs1 hlen.symm ⟨cf, cb0, cenv, hcf, hcb, hbp,
                                                  gatherSyms_eval_masked hr hg hga (hcallArgTy callee dst args (List.mem_cons_self ..) cf cb0 hcf hcb),
                                                  hcall, hpkCall⟩ (by simpa using ExecA64MachEffects.nil _ _ _),
                                                irEnvRelA64_set (extraEffs := [.call callee callArgs]) he1
                                                  (by rw [List.length_append, List.length_append, hr.2.2.2.1]; rfl)
                                                  ⟨[res.1], rfl⟩ hr hdstTy hval1 hretCanon, hev, hpkRest⟩
                                            · rename_i hne; exact absurd (by omega) hne
          rcases hstep with ⟨e1, he1, hw1, hsy1, heff1, htrap1⟩ | ⟨e1, v1, mem1, fuel1, env1, he1, hw1, heff1, hvlen1, hmlen1, hfle1, hex1, hr1, hev1, hpk1⟩
          · obtain ⟨he2, hw2, e2, heff2⟩ := hwfRest hw1 hsy1 hl
            have htrapExt := execA64MachEffectsTrap_ext he2 htrap1
            have htrapApp : ExecA64MachEffectsTrap fw peakBound m nodesEnd params memBase (e1 ++ e2) effs mem0 fuel0 :=
              execA64MachEffectsTrap_append_right e2 htrapExt
            exact Or.inl ⟨e1 ++ e2, he1.trans he2, hw2, by rw [heff2, heff1, List.append_assoc], htrapApp⟩
          · rcases irLowerInstrsA64_sim_trapped hw1 hwfTail hcallTail hcallArgTail hr1 hl hev1 hpk1 with
              ⟨e2, he2, hw2, heff2, htrap2⟩ | ⟨e2, v2, memMid, fuelMid, envMid, he2, hw2, heff2, hvlen2, hmlen2, hfle2, hex2, hr2, hev2, hpk2⟩
            · have hex1' := execA64MachEffects_ext he2 hex1
              have htrapApp : ExecA64MachEffectsTrap fw peakBound m nodesEnd params memBase (e1 ++ e2) effs mem0 fuel0 :=
                execA64MachEffects_append_trap hex1' htrap2
              exact Or.inl ⟨e1 ++ e2, he1.trans he2, hw2, by rw [heff2, heff1, List.append_assoc], htrapApp⟩
            · have hex1' := execA64MachEffects_ext he2 hex1
              have happ : ExecA64MachEffects fw peakBound m nodesEnd params memBase (e1 ++ e2) effs mem0 fuel0 (effs ++ (v1 ++ v2)) memMid fuelMid := by
                rw [List.append_assoc] at hex2
                exact execA64MachEffects_append hex1' hex2
              exact Or.inr ⟨e1 ++ e2, v1 ++ v2, memMid, fuelMid, envMid, he1.trans he2, hw2,
                by rw [heff2, heff1, List.append_assoc],
                by rw [List.length_append, List.length_append, hvlen1, hvlen2],
                hmlen2.trans hmlen1, Nat.le_trans hfle2 hfle1,
                happ, by rwa [List.append_assoc] at hr2, hev2, hpk2⟩

/-- End-to-end single-block IR lowering simulation for `.ok` executions (`lowerIrBlockSymA64` vs `evalV2Core`). -/
theorem lowerIrBlockSymA64_sim_ok {fw : Nat → Nat} {peakBound : Nat}
    {m : ModuleV2} {f : FunctionV2} {block : BlockV2} {fi bi : Nat}
    {paramVals env0 : List UInt64} {nodesEnd : List Sym64} {irSym : IrBlockSym}
    {memBase : UInt64} {mem0 finalMem : List UInt8} {fuel0 finalFuel : Nat} {retVal : UInt64}
    (hf : m.functions[fi]? = some f)
    (hb : f.blocks[bi]? = some block)
    (hMasked : ∀ (j p : Nat) (v : UInt64) (ty : IntTy), block.params[j]? = some p →
      paramVals[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v)
    (hInstrWf : ∀ ins ∈ block.instrs, InstrWfA64 f ins)
    (hCallTy : ∀ callee dst args, .call dst callee args ∈ block.instrs →
      ∀ cf, m.functions[callee]? = some cf → f.valueTypes[dst]? = some cf.retTy)
    (hCallArgTy : ∀ callee dst args, .call dst callee args ∈ block.instrs →
      ∀ cf cb0, m.functions[callee]? = some cf → cf.blocks[0]? = some cb0 →
      ∀ (j a p : Nat), args[j]? = some a → cb0.params[j]? = some p → ∃ ty, f.valueTypes[a]? = some ty ∧ cf.valueTypes[p]? = some ty)
    (hRetTy : ∀ val, block.term = .ret val → f.valueTypes[val]? = some f.retTy)
    (hBp : bindParams f.valueTypes.length f.valueTypes block.params paramVals = .ok env0)
    (hLower : lowerIrBlockSymA64 [] m f block = some (nodesEnd, irSym))
    (hEv : evalV2Core m fuel0 mem0 (.block fi bi env0) = .ok (retVal, finalMem, finalFuel))
    (hPeak : evalV2CorePeak fw m fuel0 mem0 (.block fi bi env0) ≤ peakBound) :
    ∃ allEffs memEnd fuelEnd,
      Sym64Wf nodesEnd ∧
      allEffs.length = irSym.effects.length ∧
      memEnd.length = mem0.length ∧
      fuelEnd ≤ fuel0 ∧
      ExecA64MachEffects fw peakBound m nodesEnd paramVals memBase irSym.effects [] mem0 fuel0 allEffs memEnd fuelEnd ∧
      match block.term with
      | .trap => False
      | .ret _ =>
          memEnd = finalMem ∧ fuelEnd = finalFuel ∧ maskVal f.retTy retVal = retVal ∧
          evalSym64 ⟨paramVals, allEffs, memBase⟩ nodesEnd irSym.retSym = some retVal
      | .jump target _ =>
          ∃ (tb : BlockV2) (nextArgs nextEnv : List UInt64) (fuelNext : Nat),
            fuelEnd = fuelNext + 1 ∧
            f.blocks[target]? = some tb ∧
            nextArgs.length = tb.params.length ∧
            irSym.edge1Syms.length = nextArgs.length ∧
            (∀ (j : Nat) (v : UInt64) (s : Nat), nextArgs[j]? = some v → irSym.edge1Syms[j]? = some s →
              evalSym64 ⟨paramVals, allEffs, memBase⟩ nodesEnd s = some v) ∧
            bindParams f.valueTypes.length f.valueTypes tb.params nextArgs = .ok nextEnv ∧
            evalV2Core m fuelNext memEnd (.block fi target nextEnv) = .ok (retVal, finalMem, finalFuel) ∧
            evalV2CorePeak fw m fuelNext memEnd (.block fi target nextEnv) ≤ peakBound
      | .brIf _ tt _ et _ =>
          ∃ (taken : Bool) (tb : BlockV2) (nextArgs nextEnv : List UInt64) (fuelNext : Nat) (cv : UInt64),
            fuelEnd = fuelNext + 1 ∧
            evalSym64 ⟨paramVals, allEffs, memBase⟩ nodesEnd irSym.condSym = some cv ∧
            taken = (cv != 0) ∧
            f.blocks[if taken then tt else et]? = some tb ∧
            nextArgs.length = tb.params.length ∧
            (if taken then irSym.edge1Syms else irSym.edge2Syms).length = nextArgs.length ∧
            (∀ (j : Nat) (v : UInt64) (s : Nat), nextArgs[j]? = some v →
              (if taken then irSym.edge1Syms else irSym.edge2Syms)[j]? = some s →
              evalSym64 ⟨paramVals, allEffs, memBase⟩ nodesEnd s = some v) ∧
            bindParams f.valueTypes.length f.valueTypes tb.params nextArgs = .ok nextEnv ∧
            evalV2Core m fuelNext memEnd (.block fi (if taken then tt else et) nextEnv) = .ok (retVal, finalMem, finalFuel) ∧
            evalV2CorePeak fw m fuelNext memEnd (.block fi (if taken then tt else et) nextEnv) ≤ peakBound := by
  rw [evalV2Core] at hEv; simp only [hf, hb] at hEv
  simp only [evalV2CorePeak, hf, hb] at hPeak
  unfold bindParams at hBp
  split at hBp; · cases hBp
  rename_i hplen
  have hplenEq : block.params.length = paramVals.length := by
    cases h : (block.params.length != paramVals.length) <;> simp [h] at hplen
    exact beq_iff_eq.mp (by simpa [bne] using h)
  unfold lowerIrBlockSymA64 at hLower; dsimp only at hLower
  let st0 : IrLowerStateA64 := { valSym := List.replicate f.valueTypes.length 0, valDef := List.replicate f.valueTypes.length false, effects := [] }
  have hwf0 : Sym64Wf ([] : List Sym64) := fun _ hi => by cases hi
  have hrel0 : IrEnvRelA64 f [] paramVals [] memBase (List.replicate f.valueTypes.length 0) st0 :=
    ⟨List.length_replicate .., List.length_replicate .., List.length_replicate .., rfl,
     fun id hid => by simp only [st0, List.getElem?_replicate, hid, ↓reduceIte]⟩
  dsimp only [st0] at hrel0
  cases hbpL : bindIrBlockParamsA64 f.valueTypes.length [] block.params 0
      { valSym := List.replicate f.valueTypes.length 0, valDef := List.replicate f.valueTypes.length false, effects := [] } with
  | none => simp [hbpL] at hLower
  | some p1 =>
      simp only [hbpL] at hLower
      cases hiL : irLowerInstrsA64 m f.valueTypes.length p1.1 block.instrs p1.2 with
      | none => simp [hiL] at hLower
      | some p2 =>
          simp only [hiL] at hLower
          obtain ⟨he1, hw1, hrel1⟩ := bindIrBlockParamsA64_sim hwf0 hrel0
            (fun i p ty v hp ht hv => hMasked i p v ty hp hv ht) hbpL env0 hplenEq hBp
          obtain ⟨allEffs, extraVals, memMid, fuelMid, envMid, he2, hw2, heff2, hvlen2, hmlen2, hfle2, hex2, hrel2, hevMid, hpkMid⟩ :=
            irLowerInstrsA64_sim hw1 hInstrWf hCallTy hCallArgTy hrel1 hiL hEv hPeak
          obtain ⟨_, _, _, _, heff1⟩ := bindIrBlockParamsA64_wf hwf0 hbpL
          rw [heff1, List.nil_append] at heff2
          obtain ⟨he3, hw3, _⟩ := c64_spec ⟨paramVals, extraVals, memBase⟩ p2.1 0 hw2
          have hrel3 : IrEnvRelA64 f (c64 p2.1 0).1 paramVals extraVals memBase envMid p2.2 := by
            have := irEnvRelA64_ext he3 (by simpa using hrel2); exact this
          have hex3 : ExecA64MachEffects fw peakBound m (c64 p2.1 0).1 paramVals memBase p2.2.effects [] mem0 fuel0 extraVals memMid fuelMid := by
            rw [heff2]; exact execA64MachEffects_ext he3 (by simpa using hex2)
          rw [evalV2Core.eq_def] at hevMid; dsimp only at hevMid; simp only [hf, hb] at hevMid
          simp only [evalV2CorePeak, hf, hb] at hpkMid
          cases ht : block.term with
          | trap => simp [ht] at hevMid
          | ret val =>
              simp only [ht] at hLower hevMid
              split at hLower; rotate_left; cases hLower
              cases hd : p2.2.valDef[val]? with
              | none => simp [hd] at hLower
              | some b => cases b with | false => simp [hd] at hLower | true =>
                cases hs : p2.2.valSym[val]? with
                | none => simp [hd, hs] at hLower
                | some rv =>
                    simp [hd, hs] at hLower; obtain ⟨rfl, rfl⟩ := hLower
                    cases hval : envMid[val]? with
                    | none => simp [hval] at hevMid
                    | some v =>
                        simp [hval] at hevMid; obtain ⟨rfl, rfl, rfl⟩ := hevMid
                        have hty : f.valueTypes[val]? = some f.retTy := hRetTy val ht
                        obtain ⟨hevR, hmR⟩ := irEnvRelA64_get hrel3 hd hs hval hty
                        refine ⟨extraVals, memMid, fuelMid, hw3, by rw [heff2, hvlen2], hmlen2, hfle2, hex3,
                          rfl, rfl, maskVal_idemp _ _, ?_⟩
                        rw [hmR]; exact hevR
          | jump target args =>
              simp only [ht] at hLower hevMid hpkMid
              cases hgS : gatherSyms p2.2.valSym p2.2.valDef args with
              | none => simp [hgS] at hLower
              | some e1 =>
                  simp [hgS] at hLower; obtain ⟨rfl, rfl⟩ := hLower
                  cases fuelMid with
                  | zero => simp at hevMid
                  | succ fuelNext =>
                      cases htb : f.blocks[target]? with
                      | none => simp [htb] at hevMid
                      | some tb =>
                          cases hgA : gatherArgs envMid args with
                          | error _ => simp [htb, hgA] at hevMid
                          | ok nextArgs =>
                              cases hbpN : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                              | error _ => simp [htb, hgA, hbpN] at hevMid
                              | ok nextEnv =>
                                  simp only [htb, hgA, hbpN] at hevMid hpkMid
                                  have ⟨hlenE, hallE⟩ := gatherSyms_eval hrel3 hgS hgA
                                  have hlenT : nextArgs.length = tb.params.length := by
                                    unfold bindParams at hbpN; split at hbpN; · cases hbpN
                                    rename_i hp; cases h : (tb.params.length != nextArgs.length) <;> simp [h] at hp
                                    exact (beq_iff_eq.mp (by simpa [bne] using h)).symm
                                  have hpkNext : evalV2CorePeak fw m fuelNext memMid (.block fi target nextEnv) ≤ peakBound := by
                                    simp only [evalV2CorePeak, hf, htb]; exact hpkMid
                                  refine ⟨extraVals, memMid, fuelNext + 1, hw3, by rw [heff2, hvlen2], hmlen2, hfle2, hex3,
                                    tb, nextArgs, nextEnv, fuelNext, rfl, htb, hlenT, hlenE, ?_, hbpN, hevMid, hpkNext⟩
                                  intro j v s hv hs
                                  have hj : j < e1.length := lt_length_of_getElem?_some hs
                                  obtain ⟨v', hev', hv'⟩ := hallE j hj
                                  rw [List.getElem?_eq_getElem hj] at hs; cases Option.some.inj hs
                                  rw [hv] at hv'; cases Option.some.inj hv'; exact hev'
          | brIf cond tt ta et ea =>
              simp only [ht] at hLower hevMid hpkMid
              split at hLower; rotate_left; cases hLower
              cases hdc : p2.2.valDef[cond]? with
              | none => simp [hdc] at hLower
              | some b => cases b with | false => simp [hdc] at hLower | true =>
                cases hsc : p2.2.valSym[cond]? with
                | none => simp [hdc, hsc] at hLower
                | some cs =>
                    cases hg1 : gatherSyms p2.2.valSym p2.2.valDef ta with
                    | none => simp [hdc, hsc, hg1] at hLower
                    | some e1 =>
                        cases hg2 : gatherSyms p2.2.valSym p2.2.valDef ea with
                        | none => simp [hdc, hsc, hg1, hg2] at hLower
                        | some e2 =>
                            simp [hdc, hsc, hg1, hg2] at hLower; obtain ⟨rfl, rfl⟩ := hLower
                            cases fuelMid with
                            | zero => simp at hevMid
                            | succ fuelNext =>
                                cases hcv : envMid[cond]? with
                                | none => simp [hcv] at hevMid
                                | some cv =>
                                    simp only [hcv] at hevMid hpkMid
                                    have hltC : cond < f.valueTypes.length := by rw [← hrel3.1]; exact lt_length_of_getElem?_some hcv
                                    have ⟨tyC, htyC⟩ : ∃ ty, f.valueTypes[cond]? = some ty := ⟨f.valueTypes[cond], List.getElem?_eq_getElem hltC⟩
                                    obtain ⟨hevC, _⟩ := irEnvRelA64_get hrel3 hdc hsc hcv htyC
                                    cases htak : (cv != 0) with
                                    | true =>
                                        simp only [htak, ↓reduceIte] at hevMid hpkMid ⊢
                                        cases htb : f.blocks[tt]? with
                                        | none => simp [htb] at hevMid
                                        | some tb =>
                                            cases hgA : gatherArgs envMid ta with
                                            | error _ => simp [htb, hgA] at hevMid
                                            | ok nextArgs =>
                                                cases hbpN : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                                | error _ => simp [htb, hgA, hbpN] at hevMid
                                                | ok nextEnv =>
                                                    simp only [htb, hgA, hbpN] at hevMid hpkMid
                                                    have ⟨hlenE, hallE⟩ := gatherSyms_eval hrel3 hg1 hgA
                                                    have hlenT : nextArgs.length = tb.params.length := by
                                                      unfold bindParams at hbpN; split at hbpN; · cases hbpN
                                                      rename_i hp; cases h : (tb.params.length != nextArgs.length) <;> simp [h] at hp
                                                      exact (beq_iff_eq.mp (by simpa [bne] using h)).symm
                                                    have hpkNext : evalV2CorePeak fw m fuelNext memMid (.block fi tt nextEnv) ≤ peakBound := by
                                                      simp only [evalV2CorePeak, hf, htb]; exact hpkMid
                                                    refine ⟨extraVals, memMid, fuelNext + 1, hw3, by rw [heff2, hvlen2], hmlen2, hfle2, hex3,
                                                      true, tb, nextArgs, nextEnv, fuelNext, cv, rfl, hevC, htak.symm, htb, hlenT, hlenE, ?_, hbpN, hevMid, hpkNext⟩
                                                    intro j v s hv hs
                                                    simp only [↓reduceIte] at hs
                                                    have hj : j < e1.length := lt_length_of_getElem?_some hs
                                                    obtain ⟨v', hev', hv'⟩ := hallE j hj
                                                    rw [List.getElem?_eq_getElem hj] at hs; cases Option.some.inj hs
                                                    rw [hv] at hv'; cases Option.some.inj hv'; exact hev'
                                    | false =>
                                        simp only [htak, Bool.false_eq_true, ↓reduceIte] at hevMid hpkMid ⊢
                                        cases htb : f.blocks[et]? with
                                        | none => simp [htb] at hevMid
                                        | some tb =>
                                            cases hgA : gatherArgs envMid ea with
                                            | error _ => simp [htb, hgA] at hevMid
                                            | ok nextArgs =>
                                                cases hbpN : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                                | error _ => simp [htb, hgA, hbpN] at hevMid
                                                | ok nextEnv =>
                                                    simp only [htb, hgA, hbpN] at hevMid hpkMid
                                                    have ⟨hlenE, hallE⟩ := gatherSyms_eval hrel3 hg2 hgA
                                                    have hlenT : nextArgs.length = tb.params.length := by
                                                      unfold bindParams at hbpN; split at hbpN; · cases hbpN
                                                      rename_i hp; cases h : (tb.params.length != nextArgs.length) <;> simp [h] at hp
                                                      exact (beq_iff_eq.mp (by simpa [bne] using h)).symm
                                                    have hpkNext : evalV2CorePeak fw m fuelNext memMid (.block fi et nextEnv) ≤ peakBound := by
                                                      simp only [evalV2CorePeak, hf, htb]; exact hpkMid
                                                    refine ⟨extraVals, memMid, fuelNext + 1, hw3, by rw [heff2, hvlen2], hmlen2, hfle2, hex3,
                                                      false, tb, nextArgs, nextEnv, fuelNext, cv, rfl, hevC, htak.symm, htb, hlenT, hlenE, ?_, hbpN, hevMid, hpkNext⟩
                                                    intro j v s hv hs
                                                    simp only [Bool.false_eq_true, ↓reduceIte] at hs
                                                    have hj : j < e2.length := lt_length_of_getElem?_some hs
                                                    obtain ⟨v', hev', hv'⟩ := hallE j hj
                                                    rw [List.getElem?_eq_getElem hj] at hs; cases Option.some.inj hs
                                                    rw [hv] at hv'; cases Option.some.inj hv'; exact hev'

/-- End-to-end single-block IR lowering simulation for `.trapped` executions while respecting `peakBound`. -/
theorem lowerIrBlockSymA64_sim_trapped {fw : Nat → Nat} {peakBound : Nat}
    {m : ModuleV2} {f : FunctionV2} {block : BlockV2} {fi bi : Nat}
    {paramVals env0 : List UInt64} {nodesEnd : List Sym64} {irSym : IrBlockSym}
    {memBase : UInt64} {mem0 : List UInt8} {fuel0 : Nat}
    (hf : m.functions[fi]? = some f)
    (hb : f.blocks[bi]? = some block)
    (hMasked : ∀ (j p : Nat) (v : UInt64) (ty : IntTy), block.params[j]? = some p →
      paramVals[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v)
    (hInstrWf : ∀ ins ∈ block.instrs, InstrWfA64 f ins)
    (hCallTy : ∀ callee dst args, .call dst callee args ∈ block.instrs →
      ∀ cf, m.functions[callee]? = some cf → f.valueTypes[dst]? = some cf.retTy)
    (hCallArgTy : ∀ callee dst args, .call dst callee args ∈ block.instrs →
      ∀ cf cb0, m.functions[callee]? = some cf → cf.blocks[0]? = some cb0 →
      ∀ (j a p : Nat), args[j]? = some a → cb0.params[j]? = some p → ∃ ty, f.valueTypes[a]? = some ty ∧ cf.valueTypes[p]? = some ty)
    (hBp : bindParams f.valueTypes.length f.valueTypes block.params paramVals = .ok env0)
    (hLower : lowerIrBlockSymA64 [] m f block = some (nodesEnd, irSym))
    (hEv : evalV2Core m fuel0 mem0 (.block fi bi env0) = .error .trapped)
    (hPeak : evalV2CorePeak fw m fuel0 mem0 (.block fi bi env0) ≤ peakBound) :
    Sym64Wf nodesEnd ∧
    (ExecA64MachEffectsTrap fw peakBound m nodesEnd paramVals memBase irSym.effects [] mem0 fuel0 ∨
     ∃ allEffs memEnd fuelEnd,
       allEffs.length = irSym.effects.length ∧
       memEnd.length = mem0.length ∧
       fuelEnd ≤ fuel0 ∧
       ExecA64MachEffects fw peakBound m nodesEnd paramVals memBase irSym.effects [] mem0 fuel0 allEffs memEnd fuelEnd ∧
       match block.term with
       | .trap => True
       | .ret _ => False
       | .jump target _ =>
           ∃ (tb : BlockV2) (nextArgs nextEnv : List UInt64) (fuelNext : Nat),
             fuelEnd = fuelNext + 1 ∧
             f.blocks[target]? = some tb ∧
             nextArgs.length = tb.params.length ∧
             irSym.edge1Syms.length = nextArgs.length ∧
             (∀ (j : Nat) (v : UInt64) (s : Nat), nextArgs[j]? = some v → irSym.edge1Syms[j]? = some s →
               evalSym64 ⟨paramVals, allEffs, memBase⟩ nodesEnd s = some v) ∧
             bindParams f.valueTypes.length f.valueTypes tb.params nextArgs = .ok nextEnv ∧
             evalV2Core m fuelNext memEnd (.block fi target nextEnv) = .error .trapped ∧
             evalV2CorePeak fw m fuelNext memEnd (.block fi target nextEnv) ≤ peakBound
       | .brIf _ tt _ et _ =>
           ∃ (taken : Bool) (tb : BlockV2) (nextArgs nextEnv : List UInt64) (fuelNext : Nat) (cv : UInt64),
             fuelEnd = fuelNext + 1 ∧
             evalSym64 ⟨paramVals, allEffs, memBase⟩ nodesEnd irSym.condSym = some cv ∧
             taken = (cv != 0) ∧
             f.blocks[if taken then tt else et]? = some tb ∧
             nextArgs.length = tb.params.length ∧
             (if taken then irSym.edge1Syms else irSym.edge2Syms).length = nextArgs.length ∧
             (∀ (j : Nat) (v : UInt64) (s : Nat), nextArgs[j]? = some v →
               (if taken then irSym.edge1Syms else irSym.edge2Syms)[j]? = some s →
               evalSym64 ⟨paramVals, allEffs, memBase⟩ nodesEnd s = some v) ∧
             bindParams f.valueTypes.length f.valueTypes tb.params nextArgs = .ok nextEnv ∧
             evalV2Core m fuelNext memEnd (.block fi (if taken then tt else et) nextEnv) = .error .trapped ∧
             evalV2CorePeak fw m fuelNext memEnd (.block fi (if taken then tt else et) nextEnv) ≤ peakBound) := by
  rw [evalV2Core] at hEv; simp only [hf, hb] at hEv
  simp only [evalV2CorePeak, hf, hb] at hPeak
  unfold bindParams at hBp; split at hBp; · cases hBp
  rename_i hplen
  have hplenEq : block.params.length = paramVals.length := by
    cases h : (block.params.length != paramVals.length) <;> simp [h] at hplen
    exact beq_iff_eq.mp (by simpa [bne] using h)
  unfold lowerIrBlockSymA64 at hLower; dsimp only at hLower
  let st0 : IrLowerStateA64 := { valSym := List.replicate f.valueTypes.length 0, valDef := List.replicate f.valueTypes.length false, effects := [] }
  have hwf0 : Sym64Wf ([] : List Sym64) := fun _ hi => by cases hi
  have hrel0 : IrEnvRelA64 f [] paramVals [] memBase (List.replicate f.valueTypes.length 0) st0 :=
    ⟨List.length_replicate .., List.length_replicate .., List.length_replicate .., rfl,
     fun id hid => by simp only [st0, List.getElem?_replicate, hid, ↓reduceIte]⟩
  dsimp only [st0] at hrel0
  cases hbpL : bindIrBlockParamsA64 f.valueTypes.length [] block.params 0
      { valSym := List.replicate f.valueTypes.length 0, valDef := List.replicate f.valueTypes.length false, effects := [] } with
  | none => simp [hbpL] at hLower
  | some p1 =>
      simp only [hbpL] at hLower
      cases hiL : irLowerInstrsA64 m f.valueTypes.length p1.1 block.instrs p1.2 with
      | none => simp [hiL] at hLower
      | some p2 =>
          simp only [hiL] at hLower
          obtain ⟨_, hw1, hrel1⟩ := bindIrBlockParamsA64_sim hwf0 hrel0
            (fun i p ty v hp ht hv => hMasked i p v ty hp hv ht) hbpL env0 hplenEq hBp
          obtain ⟨_, _, _, _, heff1⟩ := bindIrBlockParamsA64_wf hwf0 hbpL
          have hfin : nodesEnd = (c64 p2.1 0).1 := by
            cases htm : block.term with
            | trap => simp [htm] at hLower; exact hLower.1.symm
            | ret val =>
                simp only [htm] at hLower
                split at hLower; rotate_left; cases hLower
                cases hd : p2.2.valDef[val]? with
                | none => simp [hd] at hLower
                | some b => cases b with | false => simp [hd] at hLower | true =>
                  cases hs : p2.2.valSym[val]? with
                  | none => simp [hd, hs] at hLower
                  | some _ => simp [hd, hs] at hLower; exact hLower.1.symm
            | jump _ args =>
                simp only [htm] at hLower
                cases hg : gatherSyms p2.2.valSym p2.2.valDef args with
                | none => simp [hg] at hLower
                | some _ => simp [hg] at hLower; exact hLower.1.symm
            | brIf cond _ ta _ ea =>
                simp only [htm] at hLower
                split at hLower; rotate_left; cases hLower
                cases hd : p2.2.valDef[cond]? with
                | none => simp [hd] at hLower
                | some b => cases b with | false => simp [hd] at hLower | true =>
                  cases hs : p2.2.valSym[cond]? with
                  | none => simp [hd, hs] at hLower
                  | some _ =>
                    cases hg1 : gatherSyms p2.2.valSym p2.2.valDef ta with
                    | none => simp [hd, hs, hg1] at hLower
                    | some _ =>
                      cases hg2 : gatherSyms p2.2.valSym p2.2.valDef ea with
                      | none => simp [hd, hs, hg1, hg2] at hLower
                      | some _ => simp [hd, hs, hg1, hg2] at hLower; exact hLower.1.symm
          have hfinEff : irSym.effects = p2.2.effects := by
            cases htm : block.term with
            | trap => simp [htm] at hLower; exact hLower.2.symm ▸ rfl
            | ret val =>
                simp only [htm] at hLower
                split at hLower; rotate_left; cases hLower
                cases hd : p2.2.valDef[val]? with
                | none => simp [hd] at hLower
                | some b => cases b with | false => simp [hd] at hLower | true =>
                  cases hs : p2.2.valSym[val]? with
                  | none => simp [hd, hs] at hLower
                  | some _ => simp [hd, hs] at hLower; exact hLower.2.symm ▸ rfl
            | jump _ args =>
                simp only [htm] at hLower
                cases hg : gatherSyms p2.2.valSym p2.2.valDef args with
                | none => simp [hg] at hLower
                | some _ => simp [hg] at hLower; exact hLower.2.symm ▸ rfl
            | brIf cond _ ta _ ea =>
                simp only [htm] at hLower
                split at hLower; rotate_left; cases hLower
                cases hd : p2.2.valDef[cond]? with
                | none => simp [hd] at hLower
                | some b => cases b with | false => simp [hd] at hLower | true =>
                  cases hs : p2.2.valSym[cond]? with
                  | none => simp [hd, hs] at hLower
                  | some _ =>
                    cases hg1 : gatherSyms p2.2.valSym p2.2.valDef ta with
                    | none => simp [hd, hs, hg1] at hLower
                    | some _ =>
                      cases hg2 : gatherSyms p2.2.valSym p2.2.valDef ea with
                      | none => simp [hd, hs, hg1, hg2] at hLower
                      | some _ => simp [hd, hs, hg1, hg2] at hLower; exact hLower.2.symm ▸ rfl
          rcases irLowerInstrsA64_sim_trapped hw1 hInstrWf hCallTy hCallArgTy hrel1 hiL hEv hPeak with
            ⟨eT, _, hw2, heff2, htrap2⟩ |
            ⟨allEffs, extraVals, memMid, fuelMid, envMid, _, hw2, heff2, hvlen2, hmlen2, hfle2, hex2, hrel2, hevMid, hpkMid⟩
          · obtain ⟨he3, hw3, _⟩ := c64_spec ⟨paramVals, [], memBase⟩ p2.1 0 hw2
            rw [heff1, List.nil_append] at heff2
            refine ⟨by rw [hfin]; exact hw3, Or.inl ?_⟩
            rw [hfin, hfinEff, heff2]; exact execA64MachEffectsTrap_ext he3 htrap2
          · obtain ⟨he3, hw3, _⟩ := c64_spec ⟨paramVals, extraVals, memBase⟩ p2.1 0 hw2
            rw [heff1, List.nil_append] at heff2
            have hrel3 : IrEnvRelA64 f (c64 p2.1 0).1 paramVals extraVals memBase envMid p2.2 :=
              irEnvRelA64_ext he3 (by simpa using hrel2)
            have hex3 : ExecA64MachEffects fw peakBound m (c64 p2.1 0).1 paramVals memBase p2.2.effects [] mem0 fuel0 extraVals memMid fuelMid := by
              rw [heff2]; exact execA64MachEffects_ext he3 (by simpa using hex2)
            refine ⟨by rw [hfin]; exact hw3, Or.inr ⟨extraVals, memMid, fuelMid, by rw [hfinEff, heff2, hvlen2], hmlen2, hfle2,
              by rw [hfin, hfinEff]; exact hex3, ?_⟩⟩
            rw [evalV2Core.eq_def] at hevMid; dsimp only at hevMid; simp only [hf, hb] at hevMid
            simp only [evalV2CorePeak, hf, hb] at hpkMid
            cases ht : block.term with
            | trap => trivial
            | ret val =>
                simp only [ht] at hLower hevMid
                split at hLower; rotate_left; cases hLower
                rename_i hvl
                have hltE : val < envMid.length := by rw [hrel3.1]; exact hvl
                rw [List.getElem?_eq_getElem hltE] at hevMid
                cases hevMid
            | jump target args =>
                simp only [ht] at hLower hevMid hpkMid
                cases hgS : gatherSyms p2.2.valSym p2.2.valDef args with
                | none => simp [hgS] at hLower
                | some e1 =>
                    simp [hgS] at hLower; obtain ⟨rfl, rfl⟩ := hLower
                    cases fuelMid with
                    | zero => simp at hevMid
                    | succ fuelNext =>
                        cases htb : f.blocks[target]? with
                        | none => simp [htb] at hevMid
                        | some tb =>
                            cases hgA : gatherArgs envMid args with
                            | error er => simp [htb, hgA] at hevMid; exact absurd (hevMid ▸ gatherArgs_error_eq _ _ _ hgA) (by decide)
                            | ok nextArgs =>
                                cases hbpN : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                | error er => simp [htb, hgA, hbpN] at hevMid; exact absurd (hevMid ▸ bindParams_error_eq _ _ _ _ _ hbpN) (by decide)
                                | ok nextEnv =>
                                    simp only [htb, hgA, hbpN] at hevMid hpkMid
                                    have ⟨hlenE, hallE⟩ := gatherSyms_eval hrel3 hgS hgA
                                    have hlenT : nextArgs.length = tb.params.length := by
                                      unfold bindParams at hbpN; split at hbpN; · cases hbpN
                                      rename_i hp; cases h : (tb.params.length != nextArgs.length) <;> simp [h] at hp
                                      exact (beq_iff_eq.mp (by simpa [bne] using h)).symm
                                    refine ⟨tb, nextArgs, nextEnv, fuelNext, rfl, htb, hlenT, hlenE, ?_, hbpN, hevMid, by simpa only [evalV2CorePeak, hf, htb] using hpkMid⟩
                                    intro j v s hv hs
                                    have hj : j < e1.length := lt_length_of_getElem?_some hs
                                    obtain ⟨v', hev', hv'⟩ := hallE j hj
                                    rw [List.getElem?_eq_getElem hj] at hs; cases Option.some.inj hs
                                    rw [hv] at hv'; cases Option.some.inj hv'; exact hev'
            | brIf cond tt ta et ea =>
                simp only [ht] at hLower hevMid hpkMid
                split at hLower; rotate_left; cases hLower
                cases hdc : p2.2.valDef[cond]? with
                | none => simp [hdc] at hLower
                | some b => cases b with | false => simp [hdc] at hLower | true =>
                  cases hsc : p2.2.valSym[cond]? with
                  | none => simp [hdc, hsc] at hLower
                  | some cs =>
                      cases hg1 : gatherSyms p2.2.valSym p2.2.valDef ta with
                      | none => simp [hdc, hsc, hg1] at hLower
                      | some e1 =>
                          cases hg2 : gatherSyms p2.2.valSym p2.2.valDef ea with
                          | none => simp [hdc, hsc, hg1, hg2] at hLower
                          | some e2 =>
                              simp [hdc, hsc, hg1, hg2] at hLower; obtain ⟨rfl, rfl⟩ := hLower
                              cases fuelMid with
                              | zero => simp at hevMid
                              | succ fuelNext =>
                                  cases hcv : envMid[cond]? with
                                  | none => simp [hcv] at hevMid
                                  | some cv =>
                                      simp only [hcv] at hevMid hpkMid
                                      have hltC : cond < f.valueTypes.length := by rw [← hrel3.1]; exact lt_length_of_getElem?_some hcv
                                      have ⟨tyC, htyC⟩ : ∃ ty, f.valueTypes[cond]? = some ty := ⟨f.valueTypes[cond], List.getElem?_eq_getElem hltC⟩
                                      obtain ⟨hevC, _⟩ := irEnvRelA64_get hrel3 hdc hsc hcv htyC
                                      cases htak : (cv != 0) with
                                      | true =>
                                          simp only [htak, ↓reduceIte] at hevMid hpkMid ⊢
                                          cases htb : f.blocks[tt]? with
                                          | none => simp [htb] at hevMid
                                          | some tb =>
                                              cases hgA : gatherArgs envMid ta with
                                              | error er => simp [htb, hgA] at hevMid; exact absurd (hevMid ▸ gatherArgs_error_eq _ _ _ hgA) (by decide)
                                              | ok nextArgs =>
                                                  cases hbpN : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                                  | error er => simp [htb, hgA, hbpN] at hevMid; exact absurd (hevMid ▸ bindParams_error_eq _ _ _ _ _ hbpN) (by decide)
                                                  | ok nextEnv =>
                                                      simp only [htb, hgA, hbpN] at hevMid hpkMid
                                                      have ⟨hlenE, hallE⟩ := gatherSyms_eval hrel3 hg1 hgA
                                                      have hlenT : nextArgs.length = tb.params.length := by
                                                        unfold bindParams at hbpN; split at hbpN; · cases hbpN
                                                        rename_i hp; cases h : (tb.params.length != nextArgs.length) <;> simp [h] at hp
                                                        exact (beq_iff_eq.mp (by simpa [bne] using h)).symm
                                                      refine ⟨true, tb, nextArgs, nextEnv, fuelNext, cv, rfl, hevC, htak.symm, htb, hlenT, hlenE, ?_, hbpN, hevMid, by simp only [↓reduceIte, evalV2CorePeak, hf, htb]; exact hpkMid⟩
                                                      intro j v s hv hs
                                                      simp only [↓reduceIte] at hs
                                                      have hj : j < e1.length := lt_length_of_getElem?_some hs
                                                      obtain ⟨v', hev', hv'⟩ := hallE j hj
                                                      rw [List.getElem?_eq_getElem hj] at hs; cases Option.some.inj hs
                                                      rw [hv] at hv'; cases Option.some.inj hv'; exact hev'
                                      | false =>
                                          simp only [htak, Bool.false_eq_true, ↓reduceIte] at hevMid hpkMid ⊢
                                          cases htb : f.blocks[et]? with
                                          | none => simp [htb] at hevMid
                                          | some tb =>
                                              cases hgA : gatherArgs envMid ea with
                                              | error er => simp [htb, hgA] at hevMid; exact absurd (hevMid ▸ gatherArgs_error_eq _ _ _ hgA) (by decide)
                                              | ok nextArgs =>
                                                  cases hbpN : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                                  | error er => simp [htb, hgA, hbpN] at hevMid; exact absurd (hevMid ▸ bindParams_error_eq _ _ _ _ _ hbpN) (by decide)
                                                  | ok nextEnv =>
                                                      simp only [htb, hgA, hbpN] at hevMid hpkMid
                                                      have ⟨hlenE, hallE⟩ := gatherSyms_eval hrel3 hg2 hgA
                                                      have hlenT : nextArgs.length = tb.params.length := by
                                                        unfold bindParams at hbpN; split at hbpN; · cases hbpN
                                                        rename_i hp; cases h : (tb.params.length != nextArgs.length) <;> simp [h] at hp
                                                        exact (beq_iff_eq.mp (by simpa [bne] using h)).symm
                                                      refine ⟨false, tb, nextArgs, nextEnv, fuelNext, cv, rfl, hevC, htak.symm, htb, hlenT, hlenE, ?_, hbpN, hevMid, by simp only [Bool.false_eq_true, ↓reduceIte, evalV2CorePeak, hf, htb]; exact hpkMid⟩
                                                      intro j v s hv hs
                                                      simp only [Bool.false_eq_true, ↓reduceIte] at hs
                                                      have hj : j < e2.length := lt_length_of_getElem?_some hs
                                                      obtain ⟨v', hev', hv'⟩ := hallE j hj
                                                      rw [List.getElem?_eq_getElem hj] at hs; cases Option.some.inj hs
                                                      rw [hv] at hv'; cases Option.some.inj hv'; exact hev'

end Magnetite.Proofs.AArch64V2Lowering

