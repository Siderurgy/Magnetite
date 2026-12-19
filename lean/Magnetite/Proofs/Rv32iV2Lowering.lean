import Magnetite.Proofs.Rv32iV2SymAlg

/-!
# Gate 2 Lowering & IR-Block Simulation Soundness (`Rv32iV2Lowering`)

Proves:
1. Exact 32-bit and branchless 64-bit register-pair lowering soundness (`lowerBinOpSym_spec`,
   `lowerCastSym_spec`, `irLowerLoad_spec`) across all 18 `BinOpV2`, 4 `CastOp`, 4 `MemWidth`,
   and 8 `IntTy` types;
2. `ExecMachEffects` relation connecting `MiniIR v2` block evaluation (`evalV2Core`)
   directly to `lowerIrBlockSym`'s `MachEffect` sequence, return value, jump edge args,
   and branch condition (`lowerIrBlockSym_sim`).

Zero `sorry`, zero `bv_decide`, standard Lean axioms only.
-/

namespace Magnetite.Proofs.Rv32iV2Lowering

open Magnetite.MiniIRv2
open Magnetite.Rv32i
open Magnetite.Rv32i.Semantics
open Magnetite.Rv32i.V2ValidatorSpec
open Magnetite.Proofs.Rv32iV2SymAlg

/-! ## 1. Pure 32-bit & 64-bit Arithmetic / Bitwise / Shift / Comparison Lemmas -/

theorem lo32_add (a b : UInt64) : lo32 (a + b) = lo32 a + lo32 b := by
  apply u32_eq_of_toNat_eq
  rw [lo32_toNat, UInt64.toNat_add, UInt32.toNat_add, lo32_toNat, lo32_toNat]
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have h264 : (2 ^ 64 : Nat) = 4294967296 * 4294967296 := by decide
  rw [h232, h264]
  have hdvd : 4294967296 ∣ 4294967296 * 4294967296 := Nat.dvd_mul_right _ _
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]

theorem hi32_add (a b : UInt64) :
    hi32 (a + b) = hi32 a + hi32 b + (if lo32 a + lo32 b < lo32 a then 1 else 0) := by
  apply u32_eq_of_toNat_eq
  have ha := u64_toNat_decomp a
  have hb := u64_toNat_decomp b
  have haLo : (lo32 a).toNat < 4294967296 := (lo32 a).toBitVec.isLt
  have hbLo : (lo32 b).toNat < 4294967296 := (lo32 b).toBitVec.isLt
  have haHi : (hi32 a).toNat < 4294967296 := (hi32 a).toBitVec.isLt
  have hbHi : (hi32 b).toNat < 4294967296 := (hi32 b).toBitVec.isLt
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have h264 : (2 ^ 64 : Nat) = 4294967296 * 4294967296 := by decide
  have hsum : (lo32 a + lo32 b).toNat = ((lo32 a).toNat + (lo32 b).toNat) % 4294967296 := by
    rw [UInt32.toNat_add, h232]
  have hltIff : (lo32 a + lo32 b < lo32 a) ↔ 4294967296 ≤ (lo32 a).toNat + (lo32 b).toNat := by
    show (lo32 a + lo32 b).toNat < (lo32 a).toNat ↔ _
    rw [hsum]; omega
  rw [hi32_toNat, UInt64.toNat_add, ha, hb, h264]
  by_cases hcarry : 4294967296 ≤ (lo32 a).toNat + (lo32 b).toNat
  · have hlt : lo32 a + lo32 b < lo32 a := hltIff.mpr hcarry
    simp only [hlt, ↓reduceIte, UInt32.toNat_add, h232]
    have h1n : (1 : UInt32).toNat = 1 := rfl
    rw [h1n]; omega
  · have hnlt : ¬(lo32 a + lo32 b < lo32 a) := fun h => hcarry (hltIff.mp h)
    simp only [hnlt, ↓reduceIte, UInt32.add_zero, UInt32.toNat_add, h232]; omega

theorem lo32_sub (a b : UInt64) : lo32 (a - b) = lo32 a - lo32 b := by
  apply u32_eq_of_toNat_eq
  have ha := u64_toNat_decomp a
  have hb := u64_toNat_decomp b
  have haLo : (lo32 a).toNat < 4294967296 := (lo32 a).toBitVec.isLt
  have hbLo : (lo32 b).toNat < 4294967296 := (lo32 b).toBitVec.isLt
  have haHi : (hi32 a).toNat < 4294967296 := (hi32 a).toBitVec.isLt
  have hbHi : (hi32 b).toNat < 4294967296 := (hi32 b).toBitVec.isLt
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have h264 : (2 ^ 64 : Nat) = 4294967296 * 4294967296 := by decide
  rw [lo32_toNat, UInt64.toNat_sub, UInt32.toNat_sub, ha, hb, h232, h264]; omega

theorem hi32_sub (a b : UInt64) :
    hi32 (a - b) = hi32 a - hi32 b - (if lo32 a < lo32 b then 1 else 0) := by
  apply u32_eq_of_toNat_eq
  have ha := u64_toNat_decomp a
  have hb := u64_toNat_decomp b
  have haLo : (lo32 a).toNat < 4294967296 := (lo32 a).toBitVec.isLt
  have hbLo : (lo32 b).toNat < 4294967296 := (lo32 b).toBitVec.isLt
  have haHi : (hi32 a).toNat < 4294967296 := (hi32 a).toBitVec.isLt
  have hbHi : (hi32 b).toNat < 4294967296 := (hi32 b).toBitVec.isLt
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have h264 : (2 ^ 64 : Nat) = 4294967296 * 4294967296 := by decide
  rw [hi32_toNat, UInt64.toNat_sub, ha, hb, h264]
  by_cases hbor : lo32 a < lo32 b
  · have hborN : (lo32 a).toNat < (lo32 b).toNat := hbor
    simp only [hbor, ↓reduceIte, UInt32.toNat_sub, h232]
    have h1n : (1 : UInt32).toNat = 1 := rfl
    rw [h1n]; omega
  · have hgeN : (lo32 b).toNat ≤ (lo32 a).toNat := by
      have : ¬((lo32 a).toNat < (lo32 b).toNat) := hbor; omega
    simp only [hbor, ↓reduceIte, UInt32.sub_zero, UInt32.toNat_sub, h232]; omega

theorem lo32_and (a b : UInt64) : lo32 (a &&& b) = lo32 a &&& lo32 b := by
  apply u32_ext_lsb; intro i hi
  simp only [lo32_bit _ i hi, UInt64.toBitVec_and, UInt32.toBitVec_and, BitVec.getLsbD_and]

theorem hi32_and (a b : UInt64) : hi32 (a &&& b) = hi32 a &&& hi32 b := by
  apply u32_ext_lsb; intro i hi
  simp only [hi32_bit _ i hi, UInt64.toBitVec_and, UInt32.toBitVec_and, BitVec.getLsbD_and]

theorem lo32_or (a b : UInt64) : lo32 (a ||| b) = lo32 a ||| lo32 b := by
  apply u32_ext_lsb; intro i hi
  simp only [lo32_bit _ i hi, UInt64.toBitVec_or, UInt32.toBitVec_or, BitVec.getLsbD_or]

theorem hi32_or (a b : UInt64) : hi32 (a ||| b) = hi32 a ||| hi32 b := by
  apply u32_ext_lsb; intro i hi
  simp only [hi32_bit _ i hi, UInt64.toBitVec_or, UInt32.toBitVec_or, BitVec.getLsbD_or]

theorem lo32_xor (a b : UInt64) : lo32 (a ^^^ b) = lo32 a ^^^ lo32 b := by
  apply u32_ext_lsb; intro i hi
  simp only [lo32_bit _ i hi, UInt64.toBitVec_xor, UInt32.toBitVec_xor, BitVec.getLsbD_xor]

theorem hi32_xor (a b : UInt64) : hi32 (a ^^^ b) = hi32 a ^^^ hi32 b := by
  apply u32_ext_lsb; intro i hi
  simp only [hi32_bit _ i hi, UInt64.toBitVec_xor, UInt32.toBitVec_xor, BitVec.getLsbD_xor]

/-! ### 64-bit Branchless Shift Equivalences -/

private theorem big_mask_eq (bLo : UInt32) :
    sra32 (bLo <<< 26) 31 = if bLo.toNat % 64 < 32 then 0 else 0xFFFFFFFF := by
  have hb5 : (bLo <<< 26).toBitVec.getLsbD 31 = decide (¬(bLo.toNat % 64 < 32)) := by
    rw [u32_shiftLeft_bit bLo 26 31 (by omega)]
    have h26 : (26 : UInt32).toNat % 32 = 26 := rfl
    rw [h26]; simp only [show (26 : Nat) ≤ 31 by omega, ↓reduceIte, show (31 - 26 : Nat) = 5 by omega]
    have htb : bLo.toBitVec.getLsbD 5 = Nat.testBit bLo.toNat 5 := rfl
    rw [htb]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have h25 : (2 ^ 5 : Nat) = 32 := by decide
    rw [h25, Nat.and_comm 1, Nat.and_one_is_mod]
    have hdiv : (bLo.toNat / 32) % 2 = (bLo.toNat % 64) / 32 := by
      have : (64 : Nat) = 32 * 2 := by decide
      rw [this, Nat.mod_mul_right_div_self]
    rw [hdiv]
    by_cases hlt : bLo.toNat % 64 < 32
    · rw [decide_eq_false (by omega), show (bLo.toNat % 64) / 32 = 0 by omega]; rfl
    · rw [decide_eq_true hlt, show (bLo.toNat % 64) / 32 = 1 by omega]; rfl
  apply u32_ext_lsb; intro i hi
  rw [sra32_bit _ 31 i hi]
  have h31 : ((31 : UInt32) &&& 31).toNat = 31 := rfl
  rw [h31]
  have h1 : (if i + 31 < 32 then (bLo <<< 26).toBitVec.getLsbD (i + 31)
      else (bLo <<< 26).toBitVec.getLsbD 31) = (bLo <<< 26).toBitVec.getLsbD 31 := by
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp [show ¬(i + 31 < 32) by omega]
  rw [h1, hb5]
  by_cases hlt : bLo.toNat % 64 < 32
  · simp only [hlt, ↓reduceIte]; exact BitVec.getLsbD_zero.symm
  · simp only [hlt, ↓reduceIte]
    have hall : ∀ k < 32, (0xFFFFFFFF : UInt32).toBitVec.getLsbD k = true := by decide
    exact (hall i hi).symm

private theorem inv_s5_toNat (bLo : UInt32) :
    ((bLo &&& 31) ^^^ 31).toNat = 31 - bLo.toNat % 32 := by
  have hs5 : (bLo &&& 31).toNat = bLo.toNat % 32 := u32_and_31_toNat bLo
  have hlt : (bLo &&& 31).toNat < 32 := by omega
  have hSub : (bLo &&& 31) ^^^ 31 = 31 - (bLo &&& 31) := by
    have hle : (bLo &&& 31).toNat ≤ (31 : UInt32).toNat := by
      have : (31 : UInt32).toNat = 31 := rfl; omega
    have hdisj : (31 - (bLo &&& 31)) &&& (bLo &&& 31) = 0 := by
      have h31sub : ∀ n : Nat, n < 32 → ((31 - n) &&& n) = 0 := by decide
      apply u32_eq_of_toNat_eq
      change (31 - (bLo &&& 31)).toNat &&& (bLo &&& 31).toNat = 0
      rw [UInt32.toNat_sub_of_le _ _ hle]
      exact h31sub (bLo &&& 31).toNat hlt
    have hOr : (31 - (bLo &&& 31)) + (bLo &&& 31) = (31 - (bLo &&& 31)) ||| (bLo &&& 31) :=
      UInt32.eq_of_toBitVec_eq (BitVec.add_eq_or_of_and_eq_zero (x := (31 - (bLo &&& 31)).toBitVec)
        (y := (bLo &&& 31).toBitVec) (congrArg UInt32.toBitVec hdisj))
    have h31eq : (31 : UInt32) = (31 - (bLo &&& 31)) ||| (bLo &&& 31) := by
      rw [← hOr]; apply UInt32.eq_of_toBitVec_eq; simp
    apply u32_ext_lsb; intro i hi
    have hd := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) hdisj
    have h3 := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) h31eq
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and] at hd
    have h0 : (0 : UInt32).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
    rw [h0] at hd
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or] at h3
    rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor, h3]
    cases h1 : (31 - (bLo &&& 31)).toBitVec.getLsbD i <;> cases h2 : (bLo &&& 31).toBitVec.getLsbD i
    · rfl
    · rfl
    · rfl
    · rw [h1, h2] at hd; cases hd
  rw [hSub, UInt32.toNat_sub_of_le]
  · rw [hs5]; rfl
  · show (bLo &&& 31).toNat ≤ (31 : UInt32).toNat; have : (31 : UInt32).toNat = 31 := rfl; omega

private theorem sh64_toNat (b : UInt64) :
    ((b.toUInt32 &&& (63 : UInt32)).toUInt64).toNat = (lo32 b).toNat % 64 := by
  have h1 : (b.toUInt32 &&& 63).toNat = (lo32 b).toNat % 64 := by
    change ((lo32 b).toBitVec &&& (63 : BitVec 32)).toNat = (lo32 b).toBitVec.toNat % 64
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
  rw [UInt32.toNat_toUInt64, h1]

theorem shl64_lo_hi (a b : UInt64) :
    let aLo := lo32 a; let aHi := hi32 a; let bLo := lo32 b
    let big := sra32 (bLo <<< 26) 31
    let notBig := big ^^^ 0xFFFFFFFF
    let s5 := bLo &&& 31
    let invS5 := s5 ^^^ 31
    let loSmall := aLo <<< s5
    let hiSmall := (aHi <<< s5) ||| ((aLo >>> 1) >>> invS5)
    let resLo := loSmall &&& notBig
    let resHi := (loSmall &&& big) ||| (hiSmall &&& notBig)
    resLo = lo32 (a <<< (b.toUInt32 &&& 63).toUInt64) ∧
    resHi = hi32 (a <<< (b.toUInt32 &&& 63).toUInt64) := by
  dsimp only
  have hsh : ((b.toUInt32 &&& 63).toUInt64).toNat % 64 = (lo32 b).toNat % 64 := by
    rw [sh64_toNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have hs5 : (lo32 b &&& 31).toNat % 32 = (lo32 b).toNat % 32 := by
    rw [u32_and_31_toNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have hinv : ((lo32 b &&& 31) ^^^ 31).toNat % 32 = 31 - (lo32 b).toNat % 32 := by
    rw [inv_s5_toNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [big_mask_eq (lo32 b)]
  by_cases hlt : (lo32 b).toNat % 64 < 32
  · have hmodEq : (lo32 b).toNat % 32 = (lo32 b).toNat % 64 := by omega
    have hnot : ((0 : UInt32) ^^^ 0xFFFFFFFF) = 0xFFFFFFFF := rfl
    simp only [hlt, ↓reduceIte, hnot, u32_and_allOnes, UInt32.and_zero, UInt32.zero_or]
    constructor
    · apply u32_ext_lsb; intro i hi
      rw [u32_shiftLeft_bit _ _ i hi, hs5, hmodEq, lo32_bit _ i hi, u64_shiftLeft_bit _ _ i (by omega), hsh]
      by_cases hle : (lo32 b).toNat % 64 ≤ i
      · simp only [hle, ↓reduceIte]; exact lo32_bit a _ (by omega)
      · simp only [hle, ↓reduceIte]
    · apply u32_ext_lsb; intro i hi
      rw [UInt32.toBitVec_or, BitVec.getLsbD_or, u32_shiftLeft_bit _ _ i hi, u32_shiftRight_bit,
        u32_shiftRight_bit, hs5, hinv, hmodEq, hi32_bit _ i hi, u64_shiftLeft_bit _ _ (i + 32) (by omega), hsh]
      have h1m : (1 : UInt32).toNat % 32 = 1 := rfl
      rw [h1m]
      have hle64 : (lo32 b).toNat % 64 ≤ i + 32 := by omega
      simp only [hle64, ↓reduceIte]
      by_cases hle : (lo32 b).toNat % 64 ≤ i
      · simp only [hle, ↓reduceIte]
        rw [hi32_bit a _ (by omega)]
        have hge32 : 32 ≤ i + (31 - (lo32 b).toNat % 64) + 1 := by omega
        rw [getLsbD_ge_32 _ _ hge32, Bool.or_false]
        congr 1; omega
      · simp only [hle, ↓reduceIte, Bool.false_or]
        rw [lo32_bit a _ (by omega)]
        congr 1; omega
  · have hmodEq : (lo32 b).toNat % 32 = (lo32 b).toNat % 64 - 32 := by omega
    have hnot : ((0xFFFFFFFF : UInt32) ^^^ 0xFFFFFFFF) = 0 := rfl
    simp only [hlt, ↓reduceIte, hnot, UInt32.and_zero, u32_and_allOnes, UInt32.or_zero]
    constructor
    · apply u32_ext_lsb; intro i hi
      rw [lo32_bit _ i hi, u64_shiftLeft_bit _ _ i (by omega), hsh]
      have hnotle : ¬((lo32 b).toNat % 64 ≤ i) := by omega
      simp only [hnotle, ↓reduceIte]; exact BitVec.getLsbD_zero
    · apply u32_ext_lsb; intro i hi
      rw [u32_shiftLeft_bit _ _ i hi, hs5, hmodEq, hi32_bit _ i hi, u64_shiftLeft_bit _ _ (i + 32) (by omega), hsh]
      by_cases hle : (lo32 b).toNat % 64 - 32 ≤ i
      · have hle64 : (lo32 b).toNat % 64 ≤ i + 32 := by omega
        simp only [hle, hle64, ↓reduceIte]
        rw [lo32_bit a _ (by omega)]
        congr 1; omega
      · have hnle64 : ¬((lo32 b).toNat % 64 ≤ i + 32) := by omega
        simp only [hle, hnle64, ↓reduceIte]

theorem shrU64_lo_hi (a b : UInt64) :
    let aLo := lo32 a; let aHi := hi32 a; let bLo := lo32 b
    let big := sra32 (bLo <<< 26) 31
    let notBig := big ^^^ 0xFFFFFFFF
    let s5 := bLo &&& 31
    let invS5 := s5 ^^^ 31
    let hiSmall := aHi >>> s5
    let loSmall := (aLo >>> s5) ||| ((aHi <<< 1) <<< invS5)
    let resHi := hiSmall &&& notBig
    let resLo := (hiSmall &&& big) ||| (loSmall &&& notBig)
    resLo = lo32 (a >>> (b.toUInt32 &&& 63).toUInt64) ∧
    resHi = hi32 (a >>> (b.toUInt32 &&& 63).toUInt64) := by
  dsimp only
  have hsh : ((b.toUInt32 &&& 63).toUInt64).toNat % 64 = (lo32 b).toNat % 64 := by
    rw [sh64_toNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have hs5 : (lo32 b &&& 31).toNat % 32 = (lo32 b).toNat % 32 := by
    rw [u32_and_31_toNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have hinv : ((lo32 b &&& 31) ^^^ 31).toNat % 32 = 31 - (lo32 b).toNat % 32 := by
    rw [inv_s5_toNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [big_mask_eq (lo32 b)]
  by_cases hlt : (lo32 b).toNat % 64 < 32
  · have hmodEq : (lo32 b).toNat % 32 = (lo32 b).toNat % 64 := by omega
    have hnot : ((0 : UInt32) ^^^ 0xFFFFFFFF) = 0xFFFFFFFF := rfl
    simp only [hlt, ↓reduceIte, hnot, u32_and_allOnes, UInt32.and_zero, UInt32.zero_or]
    constructor
    · apply u32_ext_lsb; intro i hi
      rw [UInt32.toBitVec_or, BitVec.getLsbD_or, u32_shiftRight_bit, u32_shiftLeft_bit _ _ i hi,
        hs5, hinv, hmodEq, lo32_bit _ i hi, u64_shiftRight_bit, hsh]
      by_cases hle : 31 - (lo32 b).toNat % 64 ≤ i
      · simp only [hle, ↓reduceIte]
        rw [u32_shiftLeft_bit _ _ _ (by omega)]
        have h1m : (1 : UInt32).toNat % 32 = 1 := rfl
        rw [h1m]
        by_cases h1le : 1 ≤ i - (31 - (lo32 b).toNat % 64)
        · simp only [h1le, ↓reduceIte]
          rw [hi32_bit a _ (by omega)]
          have hge32 : 32 ≤ i + (lo32 b).toNat % 64 := by omega
          rw [getLsbD_ge_32 _ _ hge32, Bool.false_or]
          congr 1; omega
        · simp only [h1le, ↓reduceIte, Bool.or_false]
          exact lo32_bit a _ (by omega)
      · simp only [hle, ↓reduceIte, Bool.or_false]
        exact lo32_bit a _ (by omega)
    · apply u32_ext_lsb; intro i hi
      rw [u32_shiftRight_bit, hs5, hmodEq, hi32_bit _ i hi, u64_shiftRight_bit, hsh]
      by_cases h32 : i + (lo32 b).toNat % 64 < 32
      · rw [hi32_bit a _ h32]; congr 1; omega
      · rw [getLsbD_ge_32 _ _ (by omega), getLsbD_ge_64 _ _ (by omega)]
  · have hmodEq : (lo32 b).toNat % 32 = (lo32 b).toNat % 64 - 32 := by omega
    have hnot : ((0xFFFFFFFF : UInt32) ^^^ 0xFFFFFFFF) = 0 := rfl
    simp only [hlt, ↓reduceIte, hnot, UInt32.and_zero, u32_and_allOnes, UInt32.or_zero]
    constructor
    · apply u32_ext_lsb; intro i hi
      rw [u32_shiftRight_bit, hs5, hmodEq, lo32_bit _ i hi, u64_shiftRight_bit, hsh]
      by_cases h32 : i + ((lo32 b).toNat % 64 - 32) < 32
      · rw [hi32_bit a _ h32]; congr 1; omega
      · rw [getLsbD_ge_32 _ _ (by omega), getLsbD_ge_64 _ _ (by omega)]
    · apply u32_ext_lsb; intro i hi
      rw [hi32_bit _ i hi, u64_shiftRight_bit, hsh, getLsbD_ge_64 _ _ (by omega)]
      exact BitVec.getLsbD_zero

private theorem u64_bit63_bne_zero (x : UInt64) :
    ((x &&& 0x8000000000000000) != 0) = x.toBitVec.getLsbD 63 := by
  cases hs : x.toBitVec.getLsbD 63 with
  | true =>
      have hne : x &&& 0x8000000000000000 ≠ 0 := by
        intro he
        have hb := congrArg (fun u : UInt64 => u.toBitVec.getLsbD 63) he
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and, hs] at hb
        have h1 : (0x8000000000000000 : UInt64).toBitVec.getLsbD 63 = true := by decide
        have h0 : (0 : UInt64).toBitVec.getLsbD 63 = false := BitVec.getLsbD_zero
        rw [h1, h0] at hb; cases hb
      simp [bne, beq_false_of_ne hne]
  | false =>
      have heq : x &&& 0x8000000000000000 = 0 := by
        apply u64_ext_lsb; intro j hj
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
        have h0 : (0 : UInt64).toBitVec.getLsbD j = false := BitVec.getLsbD_zero
        rw [h0]
        by_cases hj63 : j = 63
        · subst hj63; rw [hs]; rfl
        · have hb : ∀ k < 64, k ≠ 63 → (0x8000000000000000 : UInt64).toBitVec.getLsbD k = false := by decide
          rw [hb j hj hj63]; simp
      simp [heq]

private theorem u32_bit_0xFFFFFF00 (k : Nat) (hk : k < 32) :
    (0xFFFFFF00 : UInt32).toBitVec.getLsbD k = decide (¬(k < 8)) := by
  have h : ∀ j < 32, (0xFFFFFF00 : UInt32).toBitVec.getLsbD j = decide (¬(j < 8)) := by decide
  exact h k hk

private theorem u32_bit_0xFFFF0000 (k : Nat) (hk : k < 32) :
    (0xFFFF0000 : UInt32).toBitVec.getLsbD k = decide (¬(k < 16)) := by
  have h : ∀ j < 32, (0xFFFF0000 : UInt32).toBitVec.getLsbD j = decide (¬(j < 16)) := by decide
  exact h k hk

private theorem u64_bit_0xFF (k : Nat) (hk : k < 64) :
    (0xFF : UInt64).toBitVec.getLsbD k = decide (k < 8) := by
  have h : ∀ j < 64, (0xFF : UInt64).toBitVec.getLsbD j = decide (j < 8) := by decide
  exact h k hk

private theorem u64_bit_0xFFFF (k : Nat) (hk : k < 64) :
    (0xFFFF : UInt64).toBitVec.getLsbD k = decide (k < 16) := by
  have h : ∀ j < 64, (0xFFFF : UInt64).toBitVec.getLsbD j = decide (j < 16) := by decide
  exact h k hk

private theorem sextSym32_eval_lo32 {nodes : List Sym32} (hWF : Sym32ArenaWF nodes)
    (ty : IntTy) (h32 : ty.is64 = false) {x : Nat} (hx : x < nodes.length)
    {mb : UInt32} {ps : List UInt64} {es : List (UInt32 × UInt32)} {v : UInt64}
    (hev : evalSym32 nodes mb ps es x = lo32 v) :
    evalSym32 (sextSym32 nodes ty x).1 mb ps es (sextSym32 nodes ty x).2 = lo32 (sextToU64 ty v) := by
  rw [(sextSym32_spec hWF ty hx).2.2.2, hev]
  have h := sra_sll_sext32 ty v h32
  cases ty <;> simp [IntTy.is64] at h32 <;> exact h

private theorem maskSym32_eval_lo32 {nodes : List Sym32} (hWF : Sym32ArenaWF nodes)
    (ty : IntTy) (h32 : ty.is64 = false) {x : Nat} (hx : x < nodes.length)
    {mb : UInt32} {ps : List UInt64} {es : List (UInt32 × UInt32)} {v : UInt64}
    (hev : evalSym32 nodes mb ps es x = lo32 v) :
    evalSym32 (maskSym32 nodes ty x).1 mb ps es (maskSym32 nodes ty x).2 = lo32 (maskVal ty v) := by
  rw [(maskSym32_spec hWF ty hx).2.2.2, hev]
  have h := lo32_maskVal_non64 ty v h32
  cases ty <;> simp [IntTy.is64] at h32 <;> exact h.symm

private theorem shiftMask_lt_32 (opTy : IntTy) (h32 : opTy.is64 = false) (x : UInt32) :
    (x &&& opTy.shiftMask).toNat < 32 := by
  cases opTy <;> simp [IntTy.is64] at h32
  all_goals
    simp only [IntTy.shiftMask]
    change (x.toBitVec &&& _).toNat < 32
    rw [BitVec.toNat_and]
    first
      | (have h7 : (UInt32.toBitVec 7).toNat = 2 ^ 3 - 1 := rfl
         rw [h7, Nat.and_two_pow_sub_one_eq_mod]; omega)
      | (have h15 : (UInt32.toBitVec 15).toNat = 2 ^ 4 - 1 := rfl
         rw [h15, Nat.and_two_pow_sub_one_eq_mod]; omega)
      | (have h31 : (UInt32.toBitVec 31).toNat = 2 ^ 5 - 1 := rfl
         rw [h31, Nat.and_two_pow_sub_one_eq_mod]; omega)

private theorem shrSVal64_bit (a b : UInt64) (i : Nat) (hi : i < 64) :
    (shrSVal .u64 a b).toBitVec.getLsbD i =
      if i + (lo32 b).toNat % 64 < 64 then a.toBitVec.getLsbD (i + (lo32 b).toNat % 64)
      else a.toBitVec.getLsbD 63 := by
  have hsh : ((b.toUInt32 &&& 63).toUInt64).toNat = (lo32 b).toNat % 64 := sh64_toNat b
  have hshLt : (lo32 b).toNat % 64 < 64 := Nat.mod_lt _ (by omega)
  have hMask64 : ∀ x : UInt64, x &&& 0xFFFFFFFFFFFFFFFF = x := by
    intro x; apply u64_ext_lsb; intro k hk
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
    have h1 : ∀ j < 64, (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD j = true := by decide
    rw [h1 k hk, Bool.and_true]
  have hSext64 : sextToU64 .u64 a = a := by
    unfold sextToU64; simp only [IntTy.mask, hMask64]
    have hnot : ~~~(0xFFFFFFFFFFFFFFFF : UInt64) = 0 := rfl
    rw [hnot, UInt64.or_zero]; split <;> rfl
  have hSign64 : ((a &&& 0x8000000000000000) != 0) = a.toBitVec.getLsbD 63 := u64_bit63_bne_zero a
  unfold shrSVal; simp only [IntTy.shiftMask, IntTy.mask, hSext64, hMask64]
  by_cases h0 : (lo32 b).toNat % 64 = 0
  · have hsh0 : (b.toUInt32 &&& 63).toUInt64 = 0 := u64_eq_of_toNat_eq (hsh.trans h0)
    simp [hsh0, h0, hi]
  · have hshNe : (b.toUInt32 &&& 63).toUInt64 ≠ 0 := by
      intro he; apply h0; rw [← hsh, he]; rfl
    have hshF : ((b.toUInt32 &&& 63).toUInt64 == 0) = false := beq_false_of_ne hshNe
    simp only [hshF, Bool.false_eq_true, ↓reduceIte, hSign64]
    have hsub : (64 - (b.toUInt32 &&& 63).toUInt64).toNat = 64 - (lo32 b).toNat % 64 := by
      rw [UInt64.toNat_sub_of_le]
      · rw [hsh]; rfl
      · show ((b.toUInt32 &&& 63).toUInt64).toNat ≤ (64 : UInt64).toNat
        have : (64 : UInt64).toNat = 64 := rfl; rw [hsh]; omega
    cases hs : a.toBitVec.getLsbD 63 with
    | true =>
        simp only [↓reduceIte, UInt64.toBitVec_or, BitVec.getLsbD_or,
          u64_shiftRight_bit, u64_shiftLeft_bit _ _ i hi, hsh, hsub,
          Nat.mod_eq_of_lt hshLt, Nat.mod_eq_of_lt (show 64 - (lo32 b).toNat % 64 < 64 by omega)]
        by_cases hlt : i + (lo32 b).toNat % 64 < 64
        · simp [hlt, show ¬(64 - (lo32 b).toNat % 64 ≤ i) by omega]
        · have h1 : ∀ j < 64, (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD j = true := by decide
          simp only [hlt, show 64 - (lo32 b).toNat % 64 ≤ i by omega, ↓reduceIte]
          rw [h1 _ (by omega)]; simp
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, u64_shiftRight_bit, hsh, Nat.mod_eq_of_lt hshLt]
        by_cases hlt : i + (lo32 b).toNat % 64 < 64
        · simp [hlt]
        · simp only [hlt, ↓reduceIte]; exact getLsbD_ge_64 a.toBitVec _ (by omega)

theorem shrS64_lo_hi (a b : UInt64) :
    let aLo := lo32 a; let aHi := hi32 a; let bLo := lo32 b
    let big := sra32 (bLo <<< 26) 31
    let notBig := big ^^^ 0xFFFFFFFF
    let s5 := bLo &&& 31
    let invS5 := s5 ^^^ 31
    let sign := sra32 aHi 31
    let hiSmall := sra32 aHi s5
    let loSmall := (aLo >>> s5) ||| ((aHi <<< 1) <<< invS5)
    let resHi := (sign &&& big) ||| (hiSmall &&& notBig)
    let resLo := (hiSmall &&& big) ||| (loSmall &&& notBig)
    resLo = lo32 (shrSVal .u64 a b) ∧
    resHi = hi32 (shrSVal .u64 a b) := by
  dsimp only
  have hs5 : (lo32 b &&& 31).toNat = (lo32 b).toNat % 32 := u32_and_31_toNat (lo32 b)
  have hs5m : (lo32 b &&& 31).toNat % 32 = (lo32 b).toNat % 32 := by
    rw [hs5]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have hs5and : ((lo32 b &&& 31) &&& 31).toNat = (lo32 b).toNat % 32 := by
    rw [u32_and_31_toNat, hs5]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have hinv : ((lo32 b &&& 31) ^^^ 31).toNat % 32 = 31 - (lo32 b).toNat % 32 := by
    rw [inv_s5_toNat]; exact Nat.mod_eq_of_lt (by omega)
  have h31 : ((31 : UInt32) &&& 31).toNat = 31 := rfl
  have ha63 : (hi32 a).toBitVec.getLsbD 31 = a.toBitVec.getLsbD 63 := hi32_bit a 31 (by omega)
  rw [big_mask_eq (lo32 b)]
  by_cases hlt : (lo32 b).toNat % 64 < 32
  · have hmodEq : (lo32 b).toNat % 32 = (lo32 b).toNat % 64 := by omega
    have hnot : ((0 : UInt32) ^^^ 0xFFFFFFFF) = 0xFFFFFFFF := rfl
    simp only [hlt, ↓reduceIte, hnot, u32_and_allOnes, UInt32.and_zero, UInt32.zero_or]
    constructor
    · apply u32_ext_lsb; intro i hi
      rw [UInt32.toBitVec_or, BitVec.getLsbD_or, u32_shiftRight_bit, u32_shiftLeft_bit _ _ i hi,
        hs5m, hinv, hmodEq, lo32_bit _ i hi, shrSVal64_bit a b i (by omega)]
      simp only [show i + (lo32 b).toNat % 64 < 64 by omega, ↓reduceIte]
      by_cases hle : 31 - (lo32 b).toNat % 64 ≤ i
      · simp only [hle, ↓reduceIte]
        rw [u32_shiftLeft_bit _ _ _ (by omega)]
        have h1m : (1 : UInt32).toNat % 32 = 1 := rfl
        rw [h1m]
        by_cases h1le : 1 ≤ i - (31 - (lo32 b).toNat % 64)
        · simp only [h1le, ↓reduceIte]
          rw [hi32_bit a _ (by omega), getLsbD_ge_32 _ _ (by omega), Bool.false_or]; congr 1; omega
        · simp only [h1le, ↓reduceIte, Bool.or_false]; exact lo32_bit a _ (by omega)
      · simp only [hle, ↓reduceIte, Bool.or_false]; exact lo32_bit a _ (by omega)
    · apply u32_ext_lsb; intro i hi
      rw [sra32_bit _ _ i hi, hs5and, hmodEq, hi32_bit _ i hi, shrSVal64_bit a b (i + 32) (by omega), ha63]
      by_cases h32 : i + (lo32 b).toNat % 64 < 32
      · simp only [h32, show i + 32 + (lo32 b).toNat % 64 < 64 by omega, ↓reduceIte]
        rw [hi32_bit a _ h32]; congr 1; omega
      · simp only [h32, show ¬(i + 32 + (lo32 b).toNat % 64 < 64) by omega, ↓reduceIte]
  · have hmodEq : (lo32 b).toNat % 32 = (lo32 b).toNat % 64 - 32 := by omega
    have hnot : ((0xFFFFFFFF : UInt32) ^^^ 0xFFFFFFFF) = 0 := rfl
    simp only [hlt, ↓reduceIte, hnot, UInt32.and_zero, u32_and_allOnes, UInt32.or_zero]
    constructor
    · apply u32_ext_lsb; intro i hi
      rw [sra32_bit _ _ i hi, hs5and, hmodEq, lo32_bit _ i hi, shrSVal64_bit a b i (by omega), ha63]
      by_cases h32 : i + ((lo32 b).toNat % 64 - 32) < 32
      · simp only [h32, show i + (lo32 b).toNat % 64 < 64 by omega, ↓reduceIte]
        rw [hi32_bit a _ h32]; congr 1; omega
      · simp only [h32, show ¬(i + (lo32 b).toNat % 64 < 64) by omega, ↓reduceIte]
    · apply u32_ext_lsb; intro i hi
      rw [sra32_bit _ 31 i hi, h31, hi32_bit _ i hi, shrSVal64_bit a b (i + 32) (by omega)]
      simp only [show ¬(i + 32 + (lo32 b).toNat % 64 < 64) by omega, ↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0; simp only [Nat.zero_add, show 31 < 32 by omega, ↓reduceIte, ha63]
      · simp only [show ¬(i + 31 < 32) by omega, ↓reduceIte, ha63]

/-! ### 64-bit Comparison Equivalences -/

theorem u32_xor_eq_zero_iff (x y : UInt32) : (x ^^^ y = 0) ↔ x = y := by
  constructor
  · intro h; apply u32_ext_lsb; intro i hi
    have hb := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) h
    rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor] at hb
    have h0 : (0 : UInt32).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
    rw [h0] at hb
    cases hx : x.toBitVec.getLsbD i <;> cases hy : y.toBitVec.getLsbD i <;> simp_all
  · intro h; subst h; simp

theorem sltu_one_eq (x : UInt32) : (if x < (1 : UInt32) then (1 : UInt32) else 0) = if x = 0 then 1 else 0 := by
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have h0 : (0 : UInt32).toNat = 0 := rfl
  by_cases hx : x = 0
  · subst hx; simp
  · have hne : x.toNat ≠ 0 := fun h => hx (u32_eq_of_toNat_eq h)
    have hnlt : ¬(x < 1) := by show ¬(x.toNat < (1 : UInt32).toNat); rw [h1]; omega
    simp [hx, hnlt]

theorem sltu_zero_eq (x : UInt32) : (if (0 : UInt32) < x then (1 : UInt32) else 0) = if x ≠ 0 then 1 else 0 := by
  have h0 : (0 : UInt32).toNat = 0 := rfl
  by_cases hx : x = 0
  · subst hx; simp
  · have hne : x.toNat ≠ 0 := fun h => hx (u32_eq_of_toNat_eq h)
    have hlt : (0 : UInt32) < x := by show (0 : UInt32).toNat < x.toNat; rw [h0]; omega
    simp [hx, hlt]

theorem ltU64_iff (a b : UInt64) :
    (a < b) ↔ (hi32 a < hi32 b ∨ (hi32 a = hi32 b ∧ lo32 a < lo32 b)) := by
  show a.toNat < b.toNat ↔ (hi32 a).toNat < (hi32 b).toNat ∨ (hi32 a = hi32 b ∧ (lo32 a).toNat < (lo32 b).toNat)
  have ha := u64_toNat_decomp a; have hb := u64_toNat_decomp b
  have haLo : (lo32 a).toNat < 4294967296 := (lo32 a).toBitVec.isLt
  have hbLo : (lo32 b).toNat < 4294967296 := (lo32 b).toBitVec.isLt
  constructor
  · intro h
    by_cases hhi : (hi32 a).toNat < (hi32 b).toNat
    · exact Or.inl hhi
    · right
      have heq : (hi32 a).toNat = (hi32 b).toNat := by omega
      exact ⟨u32_eq_of_toNat_eq heq, by omega⟩
  · rintro (h | ⟨heq, hlo⟩)
    · omega
    · rw [heq] at ha; omega

theorem ltS64_iff (a b : UInt64) :
    (signedLt .u64 a b = true) ↔ (slt32 (hi32 a) (hi32 b) = true ∨ (hi32 a = hi32 b ∧ lo32 a < lo32 b)) := by
  have hMask64 : ∀ x : UInt64, x &&& 0xFFFFFFFFFFFFFFFF = x := by
    intro x; apply u64_ext_lsb; intro k hk
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
    have h1 : ∀ j < 64, (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD j = true := by decide
    rw [h1 k hk, Bool.and_true]
  have hLoFlip : ∀ x : UInt64, lo32 (x ^^^ 0x8000000000000000) = lo32 x := by
    intro x; apply u32_ext_lsb; intro i hi
    rw [lo32_bit _ i hi, lo32_bit _ i hi, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
    have h0 : ∀ k < 32, (0x8000000000000000 : UInt64).toBitVec.getLsbD k = false := by decide
    rw [h0 i hi, Bool.xor_false]
  have hHiFlip : ∀ x : UInt64, hi32 (x ^^^ 0x8000000000000000) = hi32 x ^^^ 0x80000000 := by
    intro x; apply u32_ext_lsb; intro i hi
    rw [hi32_bit _ i hi, UInt32.toBitVec_xor, BitVec.getLsbD_xor, hi32_bit _ i hi,
      UInt64.toBitVec_xor, BitVec.getLsbD_xor]
    have h1 : ∀ k < 32, (0x8000000000000000 : UInt64).toBitVec.getLsbD (k + 32) =
        (0x80000000 : UInt32).toBitVec.getLsbD k := by decide
    rw [h1 i hi]
  unfold signedLt slt32
  simp only [IntTy.mask, IntTy.signBit, hMask64, decide_eq_true_eq]
  rw [ltU64_iff, hHiFlip, hHiFlip, hLoFlip, hLoFlip]
  constructor
  · rintro (h | ⟨heq, hlo⟩)
    · exact Or.inl h
    · right; refine ⟨?_, hlo⟩
      apply u32_ext_lsb; intro i hi
      have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) heq
      simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor] at this
      cases ha1 : (hi32 a).toBitVec.getLsbD i <;> cases hb1 : (hi32 b).toBitVec.getLsbD i <;>
        cases hc1 : (0x80000000 : UInt32).toBitVec.getLsbD i <;> simp_all
  · rintro (h | ⟨heq, hlo⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by rw [heq], hlo⟩

theorem lowerLt64Aux_spec {nodes : List Sym32} (hWF : Sym32ArenaWF nodes)
    (hiOp : RvAluOp) {one aLo aHi bLo bHi : Nat}
    (h1 : one < nodes.length) (hAL : aLo < nodes.length) (hAH : aHi < nodes.length)
    (hBL : bLo < nodes.length) (hBH : bHi < nodes.length)
    (hOne : ∀ mb ps es, evalSym32 nodes mb ps es one = 1) :
    let res := lowerLt64Aux nodes hiOp one aLo aHi bLo bHi
    Sym32ArenaExt nodes res.1 ∧ Sym32ArenaWF res.1 ∧ res.2 < res.1.length ∧
    (∀ mb ps es,
      let vaL := evalSym32 nodes mb ps es aLo
      let vaH := evalSym32 nodes mb ps es aHi
      let vbL := evalSym32 nodes mb ps es bLo
      let vbH := evalSym32 nodes mb ps es bHi
      evalSym32 res.1 mb ps es res.2 =
        evalRvAlu hiOp vaH vbH |||
        ((if vaH = vbH then 1 else 0) &&& (if vaL < vbL then 1 else 0))) := by
  dsimp only [lowerLt64Aux]
  have s1 := mkOp32_spec hWF hAH hBH (op := hiOp)
  have s2 := mkOp32_spec s1.2.1 (Nat.lt_of_lt_of_le hAH s1.1.1) (Nat.lt_of_lt_of_le hBH s1.1.1) (op := .xor)
  have e12 := sym32ArenaExt_trans s1.1 s2.1
  have s3 := mkOp32_spec s2.2.1 s2.2.2.1 (Nat.lt_of_lt_of_le h1 e12.1) (op := .sltu)
  have e13 := sym32ArenaExt_trans e12 s3.1
  have s4 := mkOp32_spec s3.2.1 (Nat.lt_of_lt_of_le hAL e13.1) (Nat.lt_of_lt_of_le hBL e13.1) (op := .sltu)
  have e14 := sym32ArenaExt_trans e13 s4.1
  have s5 := mkOp32_spec s4.2.1 (Nat.lt_of_lt_of_le s3.2.2.1 s4.1.1) s4.2.2.1 (op := .and)
  have e15 := sym32ArenaExt_trans e14 s5.1
  have s6 := mkOp32_spec s5.2.1 (Nat.lt_of_lt_of_le s1.2.2.1 (sym32ArenaExt_trans s2.1 (sym32ArenaExt_trans s3.1 (sym32ArenaExt_trans s4.1 s5.1))).1) s5.2.2.1 (op := .or)
  refine ⟨sym32ArenaExt_trans e15 s6.1, s6.2.1, s6.2.2.1, fun mb ps es => ?_⟩
  rw [s6.2.2.2, evalRvAlu, evalSym32_ext (sym32ArenaExt_trans s2.1 (sym32ArenaExt_trans s3.1 (sym32ArenaExt_trans s4.1 s5.1))) mb ps es _ s1.2.2.1,
    s1.2.2.2, s5.2.2.2, evalRvAlu, evalSym32_ext s4.1 mb ps es _ s3.2.2.1,
    s3.2.2.2, evalRvAlu, s2.2.2.2, evalRvAlu,
    evalSym32_ext s1.1 mb ps es _ hAH, evalSym32_ext s1.1 mb ps es _ hBH,
    evalSym32_ext e12 mb ps es _ h1, hOne,
    s4.2.2.2, evalRvAlu, evalSym32_ext e13 mb ps es _ hAL, evalSym32_ext e13 mb ps es _ hBL,
    sltu_one_eq]
  simp only [u32_xor_eq_zero_iff]

/-! ## 2. `lowerBinOpSym_spec` and `lowerCastSym_spec` -/

private theorem pair_exists {α β : Type} (p : α × β) : ∃ a b, p = (a, b) := ⟨p.1, p.2, rfl⟩

private theorem c32_step {nodes : List Sym32} (hWF : Sym32ArenaWF nodes) (v : UInt32)
    {n' : List Sym32} {id : Nat} (hEq : c32 nodes v = (n', id)) :
    Sym32ArenaExt nodes n' ∧ Sym32ArenaWF n' ∧ id < n'.length ∧ n'[id]? = some (.const v) ∧
    (∀ mb ps es, evalSym32 n' mb ps es id = v) := by
  have h := c32_spec hWF v; rw [hEq] at h; exact h

private theorem mkOp32_step {nodes : List Sym32} (hWF : Sym32ArenaWF nodes)
    (op : RvAluOp) {a b : Nat} (ha : a < nodes.length) (hb : b < nodes.length)
    {n' : List Sym32} {id : Nat} (hEq : mkOp32 nodes op a b = (n', id)) :
    Sym32ArenaExt nodes n' ∧ Sym32ArenaWF n' ∧ id < n'.length ∧
    (∀ mb ps es, evalSym32 n' mb ps es id = evalRvAlu op (evalSym32 nodes mb ps es a) (evalSym32 nodes mb ps es b)) := by
  have h := mkOp32_spec hWF ha hb (op := op); rw [hEq] at h; exact h

private theorem lowerBinOpSym64_shl {nodes : List Sym32} (hWF : Sym32ArenaWF nodes)
    {aLo aHi bLo : Nat}
    (hAL : aLo < nodes.length) (hAH : aHi < nodes.length) (hBL : bLo < nodes.length)
    {mb : UInt32} {ps : List UInt64} {es : List (UInt32 × UInt32)} {a b : UInt64}
    (evAL : evalSym32 nodes mb ps es aLo = lo32 a)
    (evAH : evalSym32 nodes mb ps es aHi = hi32 a)
    (evBL : evalSym32 nodes mb ps es bLo = lo32 b) :
    let res := lowerBinOpSym64 nodes .shl aLo aHi bLo bLo
    Sym32ArenaExt nodes res.1 ∧ Sym32ArenaWF res.1 ∧ res.2.1 < res.1.length ∧ res.2.2 < res.1.length ∧
    evalSym32 res.1 mb ps es res.2.1 = lo32 (a <<< (b.toUInt32 &&& 63).toUInt64) ∧
    evalSym32 res.1 mb ps es res.2.2 = hi32 (a <<< (b.toUInt32 &&& 63).toUInt64) := by
  dsimp only [lowerBinOpSym64]
  have ⟨n0, z0, hpz⟩ := pair_exists (c32 nodes 0); rw [hpz]; dsimp only
  have hz := c32_step hWF 0 hpz
  have ⟨n1, o1, hpo⟩ := pair_exists (c32 n0 1); rw [hpo]; dsimp only
  have ho := c32_step hz.2.1 1 hpo
  have e01 := sym32ArenaExt_trans hz.1 ho.1
  have hAL1 := Nat.lt_of_lt_of_le hAL e01.1; have hAH1 := Nat.lt_of_lt_of_le hAH e01.1
  have hBL1 := Nat.lt_of_lt_of_le hBL e01.1
  have evAL1 : evalSym32 n1 mb ps es aLo = lo32 a := by rw [evalSym32_ext e01 mb ps es _ hAL, evAL]
  have evAH1 : evalSym32 n1 mb ps es aHi = hi32 a := by rw [evalSym32_ext e01 mb ps es _ hAH, evAH]
  have evBL1 : evalSym32 n1 mb ps es bLo = lo32 b := by rw [evalSym32_ext e01 mb ps es _ hBL, evBL]
  have evO1 : evalSym32 n1 mb ps es o1 = 1 := ho.2.2.2.2 mb ps es
  have ⟨n2, c26, hp2⟩ := pair_exists (c32 n1 26); rw [hp2]; dsimp only; have s2 := c32_step ho.2.1 26 hp2
  have ⟨n3, c31, hp3⟩ := pair_exists (c32 n2 31); rw [hp3]; dsimp only; have s3 := c32_step s2.2.1 31 hp3
  have e23 := sym32ArenaExt_trans s2.1 s3.1
  have ⟨n4, cAll, hp4⟩ := pair_exists (c32 n3 0xFFFFFFFF); rw [hp4]; dsimp only; have s4 := c32_step s3.2.1 0xFFFFFFFF hp4
  have e24 := sym32ArenaExt_trans e23 s4.1
  have ⟨n5, sh5, hp5⟩ := pair_exists (mkOp32 n4 .sll bLo c26); rw [hp5]; dsimp only
  have s5 := mkOp32_step s4.2.1 .sll (Nat.lt_of_lt_of_le hBL1 e24.1) (Nat.lt_of_lt_of_le s2.2.2.1 (sym32ArenaExt_trans s3.1 s4.1).1) hp5
  have e25 := sym32ArenaExt_trans e24 s5.1
  have ⟨n6, big, hp6⟩ := pair_exists (mkOp32 n5 .sra sh5 c31); rw [hp6]; dsimp only
  have s6 := mkOp32_step s5.2.1 .sra s5.2.2.1 (Nat.lt_of_lt_of_le s3.2.2.1 (sym32ArenaExt_trans s4.1 s5.1).1) hp6
  have e26 := sym32ArenaExt_trans e25 s6.1
  have ⟨n7, notBig, hp7⟩ := pair_exists (mkOp32 n6 .xor big cAll); rw [hp7]; dsimp only
  have s7 := mkOp32_step s6.2.1 .xor s6.2.2.1 (Nat.lt_of_lt_of_le s4.2.2.1 (sym32ArenaExt_trans s5.1 s6.1).1) hp7
  have e27 := sym32ArenaExt_trans e26 s7.1
  have ⟨n8, s5id, hp8⟩ := pair_exists (mkOp32 n7 .and bLo c31); rw [hp8]; dsimp only
  have s8 := mkOp32_step s7.2.1 .and (Nat.lt_of_lt_of_le hBL1 e27.1) (Nat.lt_of_lt_of_le s3.2.2.1 (sym32ArenaExt_trans s4.1 (sym32ArenaExt_trans s5.1 (sym32ArenaExt_trans s6.1 s7.1))).1) hp8
  have e28 := sym32ArenaExt_trans e27 s8.1
  have ⟨n9, invS5, hp9⟩ := pair_exists (mkOp32 n8 .xor s5id c31); rw [hp9]; dsimp only
  have s9 := mkOp32_step s8.2.1 .xor s8.2.2.1 (Nat.lt_of_lt_of_le s3.2.2.1 (sym32ArenaExt_trans s4.1 (sym32ArenaExt_trans s5.1 (sym32ArenaExt_trans s6.1 (sym32ArenaExt_trans s7.1 s8.1)))).1) hp9
  have e29 := sym32ArenaExt_trans e28 s9.1
  have ⟨n10, loSmall, hp10⟩ := pair_exists (mkOp32 n9 .sll aLo s5id); rw [hp10]; dsimp only
  have s10 := mkOp32_step s9.2.1 .sll (Nat.lt_of_lt_of_le hAL1 e29.1) (Nat.lt_of_lt_of_le s8.2.2.1 s9.1.1) hp10
  have e210 := sym32ArenaExt_trans e29 s10.1
  have ⟨n11, hiSh, hp11⟩ := pair_exists (mkOp32 n10 .sll aHi s5id); rw [hp11]; dsimp only
  have s11 := mkOp32_step s10.2.1 .sll (Nat.lt_of_lt_of_le hAH1 e210.1) (Nat.lt_of_lt_of_le s8.2.2.1 (sym32ArenaExt_trans s9.1 s10.1).1) hp11
  have e211 := sym32ArenaExt_trans e210 s11.1
  have ⟨n12, loSh1, hp12⟩ := pair_exists (mkOp32 n11 .srl aLo o1); rw [hp12]; dsimp only
  have s12 := mkOp32_step s11.2.1 .srl (Nat.lt_of_lt_of_le hAL1 e211.1) (Nat.lt_of_lt_of_le ho.2.2.1 e211.1) hp12
  have e212 := sym32ArenaExt_trans e211 s12.1
  have ⟨n13, carry, hp13⟩ := pair_exists (mkOp32 n12 .srl loSh1 invS5); rw [hp13]; dsimp only
  have s13 := mkOp32_step s12.2.1 .srl s12.2.2.1 (Nat.lt_of_lt_of_le s9.2.2.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 s12.1)).1) hp13
  have e213 := sym32ArenaExt_trans e212 s13.1
  have ⟨n14, hiSmall, hp14⟩ := pair_exists (mkOp32 n13 .or hiSh carry); rw [hp14]; dsimp only
  have s14 := mkOp32_step s13.2.1 .or (Nat.lt_of_lt_of_le s11.2.2.1 (sym32ArenaExt_trans s12.1 s13.1).1) s13.2.2.1 hp14
  have e214 := sym32ArenaExt_trans e213 s14.1
  have ⟨n15, resLo, hp15⟩ := pair_exists (mkOp32 n14 .and loSmall notBig); rw [hp15]; dsimp only
  have s15 := mkOp32_step s14.2.1 .and (Nat.lt_of_lt_of_le s10.2.2.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 s14.1))).1)
    (Nat.lt_of_lt_of_le s7.2.2.1 (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 s14.1)))))).1) hp15
  have e215 := sym32ArenaExt_trans e214 s15.1
  have ⟨n16, hiA, hp16⟩ := pair_exists (mkOp32 n15 .and loSmall big); rw [hp16]; dsimp only
  have s16 := mkOp32_step s15.2.1 .and (Nat.lt_of_lt_of_le s10.2.2.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 s15.1)))).1)
    (Nat.lt_of_lt_of_le s6.2.2.1 (sym32ArenaExt_trans s7.1 (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 s15.1)))))))).1) hp16
  have e216 := sym32ArenaExt_trans e215 s16.1
  have ⟨n17, hiB, hp17⟩ := pair_exists (mkOp32 n16 .and hiSmall notBig); rw [hp17]; dsimp only
  have s17 := mkOp32_step s16.2.1 .and (Nat.lt_of_lt_of_le s14.2.2.1 (sym32ArenaExt_trans s15.1 s16.1).1)
    (Nat.lt_of_lt_of_le s7.2.2.1 (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 (sym32ArenaExt_trans s15.1 s16.1)))))))).1) hp17
  have e217 := sym32ArenaExt_trans e216 s17.1
  have ⟨n18, resHi, hp18⟩ := pair_exists (mkOp32 n17 .or hiA hiB); rw [hp18]; dsimp only
  have s18 := mkOp32_step s17.2.1 .or (Nat.lt_of_lt_of_le s16.2.2.1 s17.1.1) s17.2.2.1 hp18
  have e218 := sym32ArenaExt_trans e217 s18.1
  have hE5 : evalSym32 n5 mb ps es sh5 = lo32 b <<< 26 := by
    rw [s5.2.2.2, evalRvAlu, evalSym32_ext e24 mb ps es _ hBL1, evBL1,
      evalSym32_ext (sym32ArenaExt_trans s3.1 s4.1) mb ps es _ s2.2.2.1, s2.2.2.2.2]; rfl
  have hE6 : evalSym32 n6 mb ps es big = sra32 (lo32 b <<< 26) 31 := by
    rw [s6.2.2.2, evalRvAlu, hE5, evalSym32_ext (sym32ArenaExt_trans s4.1 s5.1) mb ps es _ s3.2.2.1, s3.2.2.2.2]
  have hE7 : evalSym32 n7 mb ps es notBig = sra32 (lo32 b <<< 26) 31 ^^^ 0xFFFFFFFF := by
    rw [s7.2.2.2, evalRvAlu, hE6, evalSym32_ext (sym32ArenaExt_trans s5.1 s6.1) mb ps es _ s4.2.2.1, s4.2.2.2.2]
  have hE8 : evalSym32 n8 mb ps es s5id = lo32 b &&& 31 := by
    rw [s8.2.2.2, evalRvAlu, evalSym32_ext e27 mb ps es _ hBL1, evBL1,
      evalSym32_ext (sym32ArenaExt_trans s4.1 (sym32ArenaExt_trans s5.1 (sym32ArenaExt_trans s6.1 s7.1))) mb ps es _ s3.2.2.1, s3.2.2.2.2]
  have hE9 : evalSym32 n9 mb ps es invS5 = (lo32 b &&& 31) ^^^ 31 := by
    rw [s9.2.2.2, evalRvAlu, hE8,
      evalSym32_ext (sym32ArenaExt_trans s4.1 (sym32ArenaExt_trans s5.1 (sym32ArenaExt_trans s6.1 (sym32ArenaExt_trans s7.1 s8.1)))) mb ps es _ s3.2.2.1, s3.2.2.2.2]
  have hE10 : evalSym32 n10 mb ps es loSmall = lo32 a <<< (lo32 b &&& 31) := by
    rw [s10.2.2.2, evalRvAlu, evalSym32_ext e29 mb ps es _ hAL1, evAL1, evalSym32_ext s9.1 mb ps es _ s8.2.2.1, hE8]
    apply u32_ext_lsb; intro i hi; rw [u32_shiftLeft_bit _ _ i hi, u32_shiftLeft_bit _ _ i hi, u32_and_31_toNat, u32_and_31_toNat]
    simp [Nat.mod_eq_of_lt (Nat.mod_lt (lo32 b).toNat (by omega : 0 < 32))]
  have hE11 : evalSym32 n11 mb ps es hiSh = hi32 a <<< (lo32 b &&& 31) := by
    rw [s11.2.2.2, evalRvAlu, evalSym32_ext e210 mb ps es _ hAH1, evAH1, evalSym32_ext (sym32ArenaExt_trans s9.1 s10.1) mb ps es _ s8.2.2.1, hE8]
    apply u32_ext_lsb; intro i hi; rw [u32_shiftLeft_bit _ _ i hi, u32_shiftLeft_bit _ _ i hi, u32_and_31_toNat, u32_and_31_toNat]
    simp [Nat.mod_eq_of_lt (Nat.mod_lt (lo32 b).toNat (by omega : 0 < 32))]
  have hE12 : evalSym32 n12 mb ps es loSh1 = lo32 a >>> 1 := by
    rw [s12.2.2.2, evalRvAlu, evalSym32_ext e211 mb ps es _ hAL1, evAL1, evalSym32_ext e211 mb ps es _ ho.2.2.1, evO1]; rfl
  have hE13 : evalSym32 n13 mb ps es carry = (lo32 a >>> 1) >>> ((lo32 b &&& 31) ^^^ 31) := by
    rw [s13.2.2.2, evalRvAlu, hE12, evalSym32_ext (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 s12.1)) mb ps es _ s9.2.2.1, hE9]
    have h31 : ((lo32 b &&& 31) ^^^ 31) &&& 31 = (lo32 b &&& 31) ^^^ 31 :=
      u32_eq_of_toNat_eq (by rw [u32_and_31_toNat, inv_s5_toNat]; exact Nat.mod_eq_of_lt (by omega))
    rw [h31]
  have hE14 : evalSym32 n14 mb ps es hiSmall = (hi32 a <<< (lo32 b &&& 31)) ||| ((lo32 a >>> 1) >>> ((lo32 b &&& 31) ^^^ 31)) := by
    rw [s14.2.2.2, evalRvAlu, evalSym32_ext (sym32ArenaExt_trans s12.1 s13.1) mb ps es _ s11.2.2.1, hE11, hE13]
  have hShl := shl64_lo_hi a b
  refine ⟨sym32ArenaExt_trans e01 e218, s18.2.1, Nat.lt_of_lt_of_le s15.2.2.1 (sym32ArenaExt_trans s16.1 (sym32ArenaExt_trans s17.1 s18.1)).1, s18.2.2.1, ?_, ?_⟩
  · rw [evalSym32_ext (sym32ArenaExt_trans s16.1 (sym32ArenaExt_trans s17.1 s18.1)) mb ps es _ s15.2.2.1,
      s15.2.2.2, evalRvAlu,
      evalSym32_ext (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 s14.1))) mb ps es _ s10.2.2.1, hE10,
      evalSym32_ext (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 s14.1)))))) mb ps es _ s7.2.2.1, hE7]
    exact hShl.1
  · rw [s18.2.2.2, evalRvAlu, evalSym32_ext s17.1 mb ps es _ s16.2.2.1, s16.2.2.2, evalRvAlu,
      evalSym32_ext (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 s15.1)))) mb ps es _ s10.2.2.1, hE10,
      evalSym32_ext (sym32ArenaExt_trans s7.1 (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 s15.1)))))))) mb ps es _ s6.2.2.1, hE6,
      s17.2.2.2, evalRvAlu, evalSym32_ext (sym32ArenaExt_trans s15.1 s16.1) mb ps es _ s14.2.2.1, hE14,
      evalSym32_ext (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 (sym32ArenaExt_trans s15.1 s16.1)))))))) mb ps es _ s7.2.2.1, hE7]
    exact hShl.2

private theorem lowerBinOpSym64_shrU {nodes : List Sym32} (hWF : Sym32ArenaWF nodes)
    {aLo aHi bLo bHi : Nat}
    (hAL : aLo < nodes.length) (hAH : aHi < nodes.length) (hBL : bLo < nodes.length)
    {mb : UInt32} {ps : List UInt64} {es : List (UInt32 × UInt32)} {a b : UInt64}
    (evAL : evalSym32 nodes mb ps es aLo = lo32 a)
    (evAH : evalSym32 nodes mb ps es aHi = hi32 a)
    (evBL : evalSym32 nodes mb ps es bLo = lo32 b) :
    let res := lowerBinOpSym64 nodes .shrU aLo aHi bLo bHi
    Sym32ArenaExt nodes res.1 ∧ Sym32ArenaWF res.1 ∧ res.2.1 < res.1.length ∧ res.2.2 < res.1.length ∧
    evalSym32 res.1 mb ps es res.2.1 = lo32 (a >>> (b.toUInt32 &&& 63).toUInt64) ∧
    evalSym32 res.1 mb ps es res.2.2 = hi32 (a >>> (b.toUInt32 &&& 63).toUInt64) := by
  dsimp only [lowerBinOpSym64]
  have ⟨n0, z0, hpz⟩ := pair_exists (c32 nodes 0); rw [hpz]; dsimp only
  have hz := c32_step hWF 0 hpz
  have ⟨n1, o1, hpo⟩ := pair_exists (c32 n0 1); rw [hpo]; dsimp only
  have ho := c32_step hz.2.1 1 hpo
  have e01 := sym32ArenaExt_trans hz.1 ho.1
  have hAL1 := Nat.lt_of_lt_of_le hAL e01.1; have hAH1 := Nat.lt_of_lt_of_le hAH e01.1
  have hBL1 := Nat.lt_of_lt_of_le hBL e01.1
  have evAL1 : evalSym32 n1 mb ps es aLo = lo32 a := by rw [evalSym32_ext e01 mb ps es _ hAL, evAL]
  have evAH1 : evalSym32 n1 mb ps es aHi = hi32 a := by rw [evalSym32_ext e01 mb ps es _ hAH, evAH]
  have evBL1 : evalSym32 n1 mb ps es bLo = lo32 b := by rw [evalSym32_ext e01 mb ps es _ hBL, evBL]
  have evO1 : evalSym32 n1 mb ps es o1 = 1 := ho.2.2.2.2 mb ps es
  have ⟨n2, c26, hp2⟩ := pair_exists (c32 n1 26); rw [hp2]; dsimp only; have s2 := c32_step ho.2.1 26 hp2
  have ⟨n3, c31, hp3⟩ := pair_exists (c32 n2 31); rw [hp3]; dsimp only; have s3 := c32_step s2.2.1 31 hp3
  have e23 := sym32ArenaExt_trans s2.1 s3.1
  have ⟨n4, cAll, hp4⟩ := pair_exists (c32 n3 0xFFFFFFFF); rw [hp4]; dsimp only; have s4 := c32_step s3.2.1 0xFFFFFFFF hp4
  have e24 := sym32ArenaExt_trans e23 s4.1
  have ⟨n5, sh5, hp5⟩ := pair_exists (mkOp32 n4 .sll bLo c26); rw [hp5]; dsimp only
  have s5 := mkOp32_step s4.2.1 .sll (Nat.lt_of_lt_of_le hBL1 e24.1) (Nat.lt_of_lt_of_le s2.2.2.1 (sym32ArenaExt_trans s3.1 s4.1).1) hp5
  have e25 := sym32ArenaExt_trans e24 s5.1
  have ⟨n6, big, hp6⟩ := pair_exists (mkOp32 n5 .sra sh5 c31); rw [hp6]; dsimp only
  have s6 := mkOp32_step s5.2.1 .sra s5.2.2.1 (Nat.lt_of_lt_of_le s3.2.2.1 (sym32ArenaExt_trans s4.1 s5.1).1) hp6
  have e26 := sym32ArenaExt_trans e25 s6.1
  have ⟨n7, notBig, hp7⟩ := pair_exists (mkOp32 n6 .xor big cAll); rw [hp7]; dsimp only
  have s7 := mkOp32_step s6.2.1 .xor s6.2.2.1 (Nat.lt_of_lt_of_le s4.2.2.1 (sym32ArenaExt_trans s5.1 s6.1).1) hp7
  have e27 := sym32ArenaExt_trans e26 s7.1
  have ⟨n8, s5id, hp8⟩ := pair_exists (mkOp32 n7 .and bLo c31); rw [hp8]; dsimp only
  have s8 := mkOp32_step s7.2.1 .and (Nat.lt_of_lt_of_le hBL1 e27.1) (Nat.lt_of_lt_of_le s3.2.2.1 (sym32ArenaExt_trans s4.1 (sym32ArenaExt_trans s5.1 (sym32ArenaExt_trans s6.1 s7.1))).1) hp8
  have e28 := sym32ArenaExt_trans e27 s8.1
  have ⟨n9, invS5, hp9⟩ := pair_exists (mkOp32 n8 .xor s5id c31); rw [hp9]; dsimp only
  have s9 := mkOp32_step s8.2.1 .xor s8.2.2.1 (Nat.lt_of_lt_of_le s3.2.2.1 (sym32ArenaExt_trans s4.1 (sym32ArenaExt_trans s5.1 (sym32ArenaExt_trans s6.1 (sym32ArenaExt_trans s7.1 s8.1)))).1) hp9
  have e29 := sym32ArenaExt_trans e28 s9.1
  have ⟨n10, hiSmall, hp10⟩ := pair_exists (mkOp32 n9 .srl aHi s5id); rw [hp10]; dsimp only
  have s10 := mkOp32_step s9.2.1 .srl (Nat.lt_of_lt_of_le hAH1 e29.1) (Nat.lt_of_lt_of_le s8.2.2.1 s9.1.1) hp10
  have e210 := sym32ArenaExt_trans e29 s10.1
  have ⟨n11, loSh, hp11⟩ := pair_exists (mkOp32 n10 .srl aLo s5id); rw [hp11]; dsimp only
  have s11 := mkOp32_step s10.2.1 .srl (Nat.lt_of_lt_of_le hAL1 e210.1) (Nat.lt_of_lt_of_le s8.2.2.1 (sym32ArenaExt_trans s9.1 s10.1).1) hp11
  have e211 := sym32ArenaExt_trans e210 s11.1
  have ⟨n12, hiSh1, hp12⟩ := pair_exists (mkOp32 n11 .sll aHi o1); rw [hp12]; dsimp only
  have s12 := mkOp32_step s11.2.1 .sll (Nat.lt_of_lt_of_le hAH1 e211.1) (Nat.lt_of_lt_of_le ho.2.2.1 e211.1) hp12
  have e212 := sym32ArenaExt_trans e211 s12.1
  have ⟨n13, carry, hp13⟩ := pair_exists (mkOp32 n12 .sll hiSh1 invS5); rw [hp13]; dsimp only
  have s13 := mkOp32_step s12.2.1 .sll s12.2.2.1 (Nat.lt_of_lt_of_le s9.2.2.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 s12.1)).1) hp13
  have e213 := sym32ArenaExt_trans e212 s13.1
  have ⟨n14, loSmall, hp14⟩ := pair_exists (mkOp32 n13 .or loSh carry); rw [hp14]; dsimp only
  have s14 := mkOp32_step s13.2.1 .or (Nat.lt_of_lt_of_le s11.2.2.1 (sym32ArenaExt_trans s12.1 s13.1).1) s13.2.2.1 hp14
  have e214 := sym32ArenaExt_trans e213 s14.1
  have ⟨n15, resHi, hp15⟩ := pair_exists (mkOp32 n14 .and hiSmall notBig); rw [hp15]; dsimp only
  have s15 := mkOp32_step s14.2.1 .and (Nat.lt_of_lt_of_le s10.2.2.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 s14.1))).1)
    (Nat.lt_of_lt_of_le s7.2.2.1 (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 s14.1)))))).1) hp15
  have e215 := sym32ArenaExt_trans e214 s15.1
  have ⟨n16, loA, hp16⟩ := pair_exists (mkOp32 n15 .and hiSmall big); rw [hp16]; dsimp only
  have s16 := mkOp32_step s15.2.1 .and (Nat.lt_of_lt_of_le s10.2.2.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 s15.1)))).1)
    (Nat.lt_of_lt_of_le s6.2.2.1 (sym32ArenaExt_trans s7.1 (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 s15.1)))))))).1) hp16
  have e216 := sym32ArenaExt_trans e215 s16.1
  have ⟨n17, loB, hp17⟩ := pair_exists (mkOp32 n16 .and loSmall notBig); rw [hp17]; dsimp only
  have s17 := mkOp32_step s16.2.1 .and (Nat.lt_of_lt_of_le s14.2.2.1 (sym32ArenaExt_trans s15.1 s16.1).1)
    (Nat.lt_of_lt_of_le s7.2.2.1 (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 (sym32ArenaExt_trans s15.1 s16.1)))))))).1) hp17
  have e217 := sym32ArenaExt_trans e216 s17.1
  have ⟨n18, resLo, hp18⟩ := pair_exists (mkOp32 n17 .or loA loB); rw [hp18]; dsimp only
  have s18 := mkOp32_step s17.2.1 .or (Nat.lt_of_lt_of_le s16.2.2.1 s17.1.1) s17.2.2.1 hp18
  have e218 := sym32ArenaExt_trans e217 s18.1
  have hE5 : evalSym32 n5 mb ps es sh5 = lo32 b <<< 26 := by
    rw [s5.2.2.2, evalRvAlu, evalSym32_ext e24 mb ps es _ hBL1, evBL1,
      evalSym32_ext (sym32ArenaExt_trans s3.1 s4.1) mb ps es _ s2.2.2.1, s2.2.2.2.2]; rfl
  have hE6 : evalSym32 n6 mb ps es big = sra32 (lo32 b <<< 26) 31 := by
    rw [s6.2.2.2, evalRvAlu, hE5, evalSym32_ext (sym32ArenaExt_trans s4.1 s5.1) mb ps es _ s3.2.2.1, s3.2.2.2.2]
  have hE7 : evalSym32 n7 mb ps es notBig = sra32 (lo32 b <<< 26) 31 ^^^ 0xFFFFFFFF := by
    rw [s7.2.2.2, evalRvAlu, hE6, evalSym32_ext (sym32ArenaExt_trans s5.1 s6.1) mb ps es _ s4.2.2.1, s4.2.2.2.2]
  have hE8 : evalSym32 n8 mb ps es s5id = lo32 b &&& 31 := by
    rw [s8.2.2.2, evalRvAlu, evalSym32_ext e27 mb ps es _ hBL1, evBL1,
      evalSym32_ext (sym32ArenaExt_trans s4.1 (sym32ArenaExt_trans s5.1 (sym32ArenaExt_trans s6.1 s7.1))) mb ps es _ s3.2.2.1, s3.2.2.2.2]
  have hE9 : evalSym32 n9 mb ps es invS5 = (lo32 b &&& 31) ^^^ 31 := by
    rw [s9.2.2.2, evalRvAlu, hE8,
      evalSym32_ext (sym32ArenaExt_trans s4.1 (sym32ArenaExt_trans s5.1 (sym32ArenaExt_trans s6.1 (sym32ArenaExt_trans s7.1 s8.1)))) mb ps es _ s3.2.2.1, s3.2.2.2.2]
  have hE10 : evalSym32 n10 mb ps es hiSmall = hi32 a >>> (lo32 b &&& 31) := by
    rw [s10.2.2.2, evalRvAlu, evalSym32_ext e29 mb ps es _ hAH1, evAH1, evalSym32_ext s9.1 mb ps es _ s8.2.2.1, hE8]
    apply u32_ext_lsb; intro i hi; rw [u32_shiftRight_bit, u32_shiftRight_bit, u32_and_31_toNat, u32_and_31_toNat]
    simp [Nat.mod_eq_of_lt (Nat.mod_lt (lo32 b).toNat (by omega : 0 < 32))]
  have hE11 : evalSym32 n11 mb ps es loSh = lo32 a >>> (lo32 b &&& 31) := by
    rw [s11.2.2.2, evalRvAlu, evalSym32_ext e210 mb ps es _ hAL1, evAL1, evalSym32_ext (sym32ArenaExt_trans s9.1 s10.1) mb ps es _ s8.2.2.1, hE8]
    apply u32_ext_lsb; intro i hi; rw [u32_shiftRight_bit, u32_shiftRight_bit, u32_and_31_toNat, u32_and_31_toNat]
    simp [Nat.mod_eq_of_lt (Nat.mod_lt (lo32 b).toNat (by omega : 0 < 32))]
  have hE12 : evalSym32 n12 mb ps es hiSh1 = hi32 a <<< 1 := by
    rw [s12.2.2.2, evalRvAlu, evalSym32_ext e211 mb ps es _ hAH1, evAH1, evalSym32_ext e211 mb ps es _ ho.2.2.1, evO1]; rfl
  have hE13 : evalSym32 n13 mb ps es carry = (hi32 a <<< 1) <<< ((lo32 b &&& 31) ^^^ 31) := by
    rw [s13.2.2.2, evalRvAlu, hE12, evalSym32_ext (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 s12.1)) mb ps es _ s9.2.2.1, hE9]
    apply u32_ext_lsb; intro i hi; rw [u32_shiftLeft_bit _ _ i hi, u32_shiftLeft_bit _ _ i hi, u32_and_31_toNat, inv_s5_toNat]
    simp [Nat.mod_eq_of_lt (show 31 - (lo32 b).toNat % 32 < 32 by omega)]
  have hE14 : evalSym32 n14 mb ps es loSmall = (lo32 a >>> (lo32 b &&& 31)) ||| ((hi32 a <<< 1) <<< ((lo32 b &&& 31) ^^^ 31)) := by
    rw [s14.2.2.2, evalRvAlu, evalSym32_ext (sym32ArenaExt_trans s12.1 s13.1) mb ps es _ s11.2.2.1, hE11, hE13]
  have hShrU := shrU64_lo_hi a b
  refine ⟨sym32ArenaExt_trans e01 e218, s18.2.1, s18.2.2.1, Nat.lt_of_lt_of_le s15.2.2.1 (sym32ArenaExt_trans s16.1 (sym32ArenaExt_trans s17.1 s18.1)).1, ?_, ?_⟩
  · rw [s18.2.2.2, evalRvAlu, evalSym32_ext s17.1 mb ps es _ s16.2.2.1, s16.2.2.2, evalRvAlu,
      evalSym32_ext (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 s15.1)))) mb ps es _ s10.2.2.1, hE10,
      evalSym32_ext (sym32ArenaExt_trans s7.1 (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 s15.1)))))))) mb ps es _ s6.2.2.1, hE6,
      s17.2.2.2, evalRvAlu, evalSym32_ext (sym32ArenaExt_trans s15.1 s16.1) mb ps es _ s14.2.2.1, hE14,
      evalSym32_ext (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 (sym32ArenaExt_trans s15.1 s16.1)))))))) mb ps es _ s7.2.2.1, hE7]
    exact hShrU.1
  · rw [evalSym32_ext (sym32ArenaExt_trans s16.1 (sym32ArenaExt_trans s17.1 s18.1)) mb ps es _ s15.2.2.1,
      s15.2.2.2, evalRvAlu,
      evalSym32_ext (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 s14.1))) mb ps es _ s10.2.2.1, hE10,
      evalSym32_ext (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 s14.1)))))) mb ps es _ s7.2.2.1, hE7]
    exact hShrU.2

private theorem lowerBinOpSym64_shrS {nodes : List Sym32} (hWF : Sym32ArenaWF nodes)
    {aLo aHi bLo bHi : Nat}
    (hAL : aLo < nodes.length) (hAH : aHi < nodes.length) (hBL : bLo < nodes.length)
    {mb : UInt32} {ps : List UInt64} {es : List (UInt32 × UInt32)} {a b : UInt64}
    (evAL : evalSym32 nodes mb ps es aLo = lo32 a)
    (evAH : evalSym32 nodes mb ps es aHi = hi32 a)
    (evBL : evalSym32 nodes mb ps es bLo = lo32 b) :
    let res := lowerBinOpSym64 nodes .shrS aLo aHi bLo bHi
    Sym32ArenaExt nodes res.1 ∧ Sym32ArenaWF res.1 ∧ res.2.1 < res.1.length ∧ res.2.2 < res.1.length ∧
    evalSym32 res.1 mb ps es res.2.1 = lo32 (shrSVal .u64 a b) ∧
    evalSym32 res.1 mb ps es res.2.2 = hi32 (shrSVal .u64 a b) := by
  dsimp only [lowerBinOpSym64]
  have ⟨n0, z0, hpz⟩ := pair_exists (c32 nodes 0); rw [hpz]; dsimp only
  have hz := c32_step hWF 0 hpz
  have ⟨n1, o1, hpo⟩ := pair_exists (c32 n0 1); rw [hpo]; dsimp only
  have ho := c32_step hz.2.1 1 hpo
  have e01 := sym32ArenaExt_trans hz.1 ho.1
  have hAL1 := Nat.lt_of_lt_of_le hAL e01.1; have hAH1 := Nat.lt_of_lt_of_le hAH e01.1
  have hBL1 := Nat.lt_of_lt_of_le hBL e01.1
  have evAL1 : evalSym32 n1 mb ps es aLo = lo32 a := by rw [evalSym32_ext e01 mb ps es _ hAL, evAL]
  have evAH1 : evalSym32 n1 mb ps es aHi = hi32 a := by rw [evalSym32_ext e01 mb ps es _ hAH, evAH]
  have evBL1 : evalSym32 n1 mb ps es bLo = lo32 b := by rw [evalSym32_ext e01 mb ps es _ hBL, evBL]
  have evO1 : evalSym32 n1 mb ps es o1 = 1 := ho.2.2.2.2 mb ps es
  have ⟨n2, c26, hp2⟩ := pair_exists (c32 n1 26); rw [hp2]; dsimp only; have s2 := c32_step ho.2.1 26 hp2
  have ⟨n3, c31, hp3⟩ := pair_exists (c32 n2 31); rw [hp3]; dsimp only; have s3 := c32_step s2.2.1 31 hp3
  have e23 := sym32ArenaExt_trans s2.1 s3.1
  have ⟨n4, cAll, hp4⟩ := pair_exists (c32 n3 0xFFFFFFFF); rw [hp4]; dsimp only; have s4 := c32_step s3.2.1 0xFFFFFFFF hp4
  have e24 := sym32ArenaExt_trans e23 s4.1
  have ⟨n5, sh5, hp5⟩ := pair_exists (mkOp32 n4 .sll bLo c26); rw [hp5]; dsimp only
  have s5 := mkOp32_step s4.2.1 .sll (Nat.lt_of_lt_of_le hBL1 e24.1) (Nat.lt_of_lt_of_le s2.2.2.1 (sym32ArenaExt_trans s3.1 s4.1).1) hp5
  have e25 := sym32ArenaExt_trans e24 s5.1
  have ⟨n6, big, hp6⟩ := pair_exists (mkOp32 n5 .sra sh5 c31); rw [hp6]; dsimp only
  have s6 := mkOp32_step s5.2.1 .sra s5.2.2.1 (Nat.lt_of_lt_of_le s3.2.2.1 (sym32ArenaExt_trans s4.1 s5.1).1) hp6
  have e26 := sym32ArenaExt_trans e25 s6.1
  have ⟨n7, notBig, hp7⟩ := pair_exists (mkOp32 n6 .xor big cAll); rw [hp7]; dsimp only
  have s7 := mkOp32_step s6.2.1 .xor s6.2.2.1 (Nat.lt_of_lt_of_le s4.2.2.1 (sym32ArenaExt_trans s5.1 s6.1).1) hp7
  have e27 := sym32ArenaExt_trans e26 s7.1
  have ⟨n8, s5id, hp8⟩ := pair_exists (mkOp32 n7 .and bLo c31); rw [hp8]; dsimp only
  have s8 := mkOp32_step s7.2.1 .and (Nat.lt_of_lt_of_le hBL1 e27.1) (Nat.lt_of_lt_of_le s3.2.2.1 (sym32ArenaExt_trans s4.1 (sym32ArenaExt_trans s5.1 (sym32ArenaExt_trans s6.1 s7.1))).1) hp8
  have e28 := sym32ArenaExt_trans e27 s8.1
  have ⟨n9, invS5, hp9⟩ := pair_exists (mkOp32 n8 .xor s5id c31); rw [hp9]; dsimp only
  have s9 := mkOp32_step s8.2.1 .xor s8.2.2.1 (Nat.lt_of_lt_of_le s3.2.2.1 (sym32ArenaExt_trans s4.1 (sym32ArenaExt_trans s5.1 (sym32ArenaExt_trans s6.1 (sym32ArenaExt_trans s7.1 s8.1)))).1) hp9
  have e29 := sym32ArenaExt_trans e28 s9.1
  have ⟨n10, signId, hp10⟩ := pair_exists (mkOp32 n9 .sra aHi c31); rw [hp10]; dsimp only
  have s10 := mkOp32_step s9.2.1 .sra (Nat.lt_of_lt_of_le hAH1 e29.1) (Nat.lt_of_lt_of_le s3.2.2.1 (sym32ArenaExt_trans s4.1 (sym32ArenaExt_trans s5.1 (sym32ArenaExt_trans s6.1 (sym32ArenaExt_trans s7.1 (sym32ArenaExt_trans s8.1 s9.1))))).1) hp10
  have e210 := sym32ArenaExt_trans e29 s10.1
  have ⟨n11, hiSmall, hp11⟩ := pair_exists (mkOp32 n10 .sra aHi s5id); rw [hp11]; dsimp only
  have s11 := mkOp32_step s10.2.1 .sra (Nat.lt_of_lt_of_le hAH1 e210.1) (Nat.lt_of_lt_of_le s8.2.2.1 (sym32ArenaExt_trans s9.1 s10.1).1) hp11
  have e211 := sym32ArenaExt_trans e210 s11.1
  have ⟨n12, loSh, hp12⟩ := pair_exists (mkOp32 n11 .srl aLo s5id); rw [hp12]; dsimp only
  have s12 := mkOp32_step s11.2.1 .srl (Nat.lt_of_lt_of_le hAL1 e211.1) (Nat.lt_of_lt_of_le s8.2.2.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 s11.1)).1) hp12
  have e212 := sym32ArenaExt_trans e211 s12.1
  have ⟨n13, hiSh1, hp13⟩ := pair_exists (mkOp32 n12 .sll aHi o1); rw [hp13]; dsimp only
  have s13 := mkOp32_step s12.2.1 .sll (Nat.lt_of_lt_of_le hAH1 e212.1) (Nat.lt_of_lt_of_le ho.2.2.1 e212.1) hp13
  have e213 := sym32ArenaExt_trans e212 s13.1
  have ⟨n14, carry, hp14⟩ := pair_exists (mkOp32 n13 .sll hiSh1 invS5); rw [hp14]; dsimp only
  have s14 := mkOp32_step s13.2.1 .sll s13.2.2.1 (Nat.lt_of_lt_of_le s9.2.2.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 s13.1))).1) hp14
  have e214 := sym32ArenaExt_trans e213 s14.1
  have ⟨n15, loSmall, hp15⟩ := pair_exists (mkOp32 n14 .or loSh carry); rw [hp15]; dsimp only
  have s15 := mkOp32_step s14.2.1 .or (Nat.lt_of_lt_of_le s12.2.2.1 (sym32ArenaExt_trans s13.1 s14.1).1) s14.2.2.1 hp15
  have e215 := sym32ArenaExt_trans e214 s15.1
  have ⟨n16, hiA, hp16⟩ := pair_exists (mkOp32 n15 .and signId big); rw [hp16]; dsimp only
  have s16 := mkOp32_step s15.2.1 .and (Nat.lt_of_lt_of_le s10.2.2.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 s15.1)))).1)
    (Nat.lt_of_lt_of_le s6.2.2.1 (sym32ArenaExt_trans s7.1 (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 s15.1)))))))).1) hp16
  have e216 := sym32ArenaExt_trans e215 s16.1
  have ⟨n17, hiB, hp17⟩ := pair_exists (mkOp32 n16 .and hiSmall notBig); rw [hp17]; dsimp only
  have s17 := mkOp32_step s16.2.1 .and (Nat.lt_of_lt_of_le s11.2.2.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 (sym32ArenaExt_trans s15.1 s16.1)))).1)
    (Nat.lt_of_lt_of_le s7.2.2.1 (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 (sym32ArenaExt_trans s15.1 s16.1)))))))).1) hp17
  have e217 := sym32ArenaExt_trans e216 s17.1
  have ⟨n18, resHi, hp18⟩ := pair_exists (mkOp32 n17 .or hiA hiB); rw [hp18]; dsimp only
  have s18 := mkOp32_step s17.2.1 .or (Nat.lt_of_lt_of_le s16.2.2.1 s17.1.1) s17.2.2.1 hp18
  have e218 := sym32ArenaExt_trans e217 s18.1
  have ⟨n19, loA, hp19⟩ := pair_exists (mkOp32 n18 .and hiSmall big); rw [hp19]; dsimp only
  have s19 := mkOp32_step s18.2.1 .and (Nat.lt_of_lt_of_le s11.2.2.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 (sym32ArenaExt_trans s15.1 (sym32ArenaExt_trans s16.1 (sym32ArenaExt_trans s17.1 s18.1)))))).1)
    (Nat.lt_of_lt_of_le s6.2.2.1 (sym32ArenaExt_trans s7.1 (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 (sym32ArenaExt_trans s15.1 (sym32ArenaExt_trans s16.1 (sym32ArenaExt_trans s17.1 s18.1))))))))))).1) hp19
  have e219 := sym32ArenaExt_trans e218 s19.1
  have ⟨n20, loB, hp20⟩ := pair_exists (mkOp32 n19 .and loSmall notBig); rw [hp20]; dsimp only
  have s20 := mkOp32_step s19.2.1 .and (Nat.lt_of_lt_of_le s15.2.2.1 (sym32ArenaExt_trans s16.1 (sym32ArenaExt_trans s17.1 (sym32ArenaExt_trans s18.1 s19.1))).1)
    (Nat.lt_of_lt_of_le s7.2.2.1 (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 (sym32ArenaExt_trans s15.1 (sym32ArenaExt_trans s16.1 (sym32ArenaExt_trans s17.1 (sym32ArenaExt_trans s18.1 s19.1))))))))))).1) hp20
  have e220 := sym32ArenaExt_trans e219 s20.1
  have ⟨n21, resLo, hp21⟩ := pair_exists (mkOp32 n20 .or loA loB); rw [hp21]; dsimp only
  have s21 := mkOp32_step s20.2.1 .or (Nat.lt_of_lt_of_le s19.2.2.1 s20.1.1) s20.2.2.1 hp21
  have e221 := sym32ArenaExt_trans e220 s21.1
  have hE5 : evalSym32 n5 mb ps es sh5 = lo32 b <<< 26 := by
    rw [s5.2.2.2, evalRvAlu, evalSym32_ext e24 mb ps es _ hBL1, evBL1,
      evalSym32_ext (sym32ArenaExt_trans s3.1 s4.1) mb ps es _ s2.2.2.1, s2.2.2.2.2]; rfl
  have hE6 : evalSym32 n6 mb ps es big = sra32 (lo32 b <<< 26) 31 := by
    rw [s6.2.2.2, evalRvAlu, hE5, evalSym32_ext (sym32ArenaExt_trans s4.1 s5.1) mb ps es _ s3.2.2.1, s3.2.2.2.2]
  have hE7 : evalSym32 n7 mb ps es notBig = sra32 (lo32 b <<< 26) 31 ^^^ 0xFFFFFFFF := by
    rw [s7.2.2.2, evalRvAlu, hE6, evalSym32_ext (sym32ArenaExt_trans s5.1 s6.1) mb ps es _ s4.2.2.1, s4.2.2.2.2]
  have hE8 : evalSym32 n8 mb ps es s5id = lo32 b &&& 31 := by
    rw [s8.2.2.2, evalRvAlu, evalSym32_ext e27 mb ps es _ hBL1, evBL1,
      evalSym32_ext (sym32ArenaExt_trans s4.1 (sym32ArenaExt_trans s5.1 (sym32ArenaExt_trans s6.1 s7.1))) mb ps es _ s3.2.2.1, s3.2.2.2.2]
  have hE9 : evalSym32 n9 mb ps es invS5 = (lo32 b &&& 31) ^^^ 31 := by
    rw [s9.2.2.2, evalRvAlu, hE8,
      evalSym32_ext (sym32ArenaExt_trans s4.1 (sym32ArenaExt_trans s5.1 (sym32ArenaExt_trans s6.1 (sym32ArenaExt_trans s7.1 s8.1)))) mb ps es _ s3.2.2.1, s3.2.2.2.2]
  have hE10 : evalSym32 n10 mb ps es signId = sra32 (hi32 a) 31 := by
    rw [s10.2.2.2, evalRvAlu, evalSym32_ext e29 mb ps es _ hAH1, evAH1,
      evalSym32_ext (sym32ArenaExt_trans s4.1 (sym32ArenaExt_trans s5.1 (sym32ArenaExt_trans s6.1 (sym32ArenaExt_trans s7.1 (sym32ArenaExt_trans s8.1 s9.1))))) mb ps es _ s3.2.2.1, s3.2.2.2.2]
  have hE11 : evalSym32 n11 mb ps es hiSmall = sra32 (hi32 a) (lo32 b &&& 31) := by
    rw [s11.2.2.2, evalRvAlu, evalSym32_ext e210 mb ps es _ hAH1, evAH1,
      evalSym32_ext (sym32ArenaExt_trans s9.1 s10.1) mb ps es _ s8.2.2.1, hE8]
  have hE12 : evalSym32 n12 mb ps es loSh = lo32 a >>> (lo32 b &&& 31) := by
    rw [s12.2.2.2, evalRvAlu, evalSym32_ext e211 mb ps es _ hAL1, evAL1,
      evalSym32_ext (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 s11.1)) mb ps es _ s8.2.2.1, hE8]
    apply u32_ext_lsb; intro i hi; rw [u32_shiftRight_bit, u32_shiftRight_bit, u32_and_31_toNat, u32_and_31_toNat]
    simp [Nat.mod_eq_of_lt (Nat.mod_lt (lo32 b).toNat (by omega : 0 < 32))]
  have hE13 : evalSym32 n13 mb ps es hiSh1 = hi32 a <<< 1 := by
    rw [s13.2.2.2, evalRvAlu, evalSym32_ext e212 mb ps es _ hAH1, evAH1, evalSym32_ext e212 mb ps es _ ho.2.2.1, evO1]; rfl
  have hE14 : evalSym32 n14 mb ps es carry = (hi32 a <<< 1) <<< ((lo32 b &&& 31) ^^^ 31) := by
    rw [s14.2.2.2, evalRvAlu, hE13, evalSym32_ext (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 s13.1))) mb ps es _ s9.2.2.1, hE9]
    apply u32_ext_lsb; intro i hi; rw [u32_shiftLeft_bit _ _ i hi, u32_shiftLeft_bit _ _ i hi, u32_and_31_toNat, inv_s5_toNat]
    simp [Nat.mod_eq_of_lt (show 31 - (lo32 b).toNat % 32 < 32 by omega)]
  have hE15 : evalSym32 n15 mb ps es loSmall = (lo32 a >>> (lo32 b &&& 31)) ||| ((hi32 a <<< 1) <<< ((lo32 b &&& 31) ^^^ 31)) := by
    rw [s15.2.2.2, evalRvAlu, evalSym32_ext (sym32ArenaExt_trans s13.1 s14.1) mb ps es _ s12.2.2.1, hE12, hE14]
  have hShrS := shrS64_lo_hi a b
  refine ⟨sym32ArenaExt_trans e01 e221, s21.2.1, s21.2.2.1, Nat.lt_of_lt_of_le s18.2.2.1 (sym32ArenaExt_trans s19.1 (sym32ArenaExt_trans s20.1 s21.1)).1, ?_, ?_⟩
  · rw [s21.2.2.2, evalRvAlu, evalSym32_ext s20.1 mb ps es _ s19.2.2.1, s19.2.2.2, evalRvAlu,
      evalSym32_ext (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 (sym32ArenaExt_trans s15.1 (sym32ArenaExt_trans s16.1 (sym32ArenaExt_trans s17.1 s18.1)))))) mb ps es _ s11.2.2.1, hE11,
      evalSym32_ext (sym32ArenaExt_trans s7.1 (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 (sym32ArenaExt_trans s15.1 (sym32ArenaExt_trans s16.1 (sym32ArenaExt_trans s17.1 s18.1))))))))))) mb ps es _ s6.2.2.1, hE6,
      s20.2.2.2, evalRvAlu, evalSym32_ext (sym32ArenaExt_trans s16.1 (sym32ArenaExt_trans s17.1 (sym32ArenaExt_trans s18.1 s19.1))) mb ps es _ s15.2.2.1, hE15,
      evalSym32_ext (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 (sym32ArenaExt_trans s15.1 (sym32ArenaExt_trans s16.1 (sym32ArenaExt_trans s17.1 (sym32ArenaExt_trans s18.1 s19.1))))))))))) mb ps es _ s7.2.2.1, hE7]
    exact hShrS.1
  · rw [evalSym32_ext (sym32ArenaExt_trans s19.1 (sym32ArenaExt_trans s20.1 s21.1)) mb ps es _ s18.2.2.1,
      s18.2.2.2, evalRvAlu, evalSym32_ext s17.1 mb ps es _ s16.2.2.1, s16.2.2.2, evalRvAlu,
      evalSym32_ext (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 s15.1)))) mb ps es _ s10.2.2.1, hE10,
      evalSym32_ext (sym32ArenaExt_trans s7.1 (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 s15.1)))))))) mb ps es _ s6.2.2.1, hE6,
      s17.2.2.2, evalRvAlu, evalSym32_ext (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 (sym32ArenaExt_trans s15.1 s16.1)))) mb ps es _ s11.2.2.1, hE11,
      evalSym32_ext (sym32ArenaExt_trans s8.1 (sym32ArenaExt_trans s9.1 (sym32ArenaExt_trans s10.1 (sym32ArenaExt_trans s11.1 (sym32ArenaExt_trans s12.1 (sym32ArenaExt_trans s13.1 (sym32ArenaExt_trans s14.1 (sym32ArenaExt_trans s15.1 s16.1)))))))) mb ps es _ s7.2.2.1, hE7]
    exact hShrS.2

theorem lowerBinOpSym64_spec {nodes : List Sym32} (hWF : Sym32ArenaWF nodes)
    (op : BinOpV2) (opTy : IntTy) (h64 : opTy.is64 = true)
    {aLo aHi bLo bHi : Nat}
    (hAL : aLo < nodes.length) (hAH : aHi < nodes.length)
    (hBL : bLo < nodes.length) (hBH : bHi < nodes.length)
    {mb : UInt32} {ps : List UInt64} {es : List (UInt32 × UInt32)} {a b : UInt64}
    (evAL : evalSym32 nodes mb ps es aLo = lo32 a)
    (evAH : evalSym32 nodes mb ps es aHi = hi32 a)
    (evBL : evalSym32 nodes mb ps es bLo = lo32 b)
    (evBH : evalSym32 nodes mb ps es bHi = hi32 b) :
    let res := lowerBinOpSym64 nodes op aLo aHi bLo bHi
    Sym32ArenaExt nodes res.1 ∧ Sym32ArenaWF res.1 ∧ res.2.1 < res.1.length ∧ res.2.2 < res.1.length ∧
    evalSym32 res.1 mb ps es res.2.1 = lo32 (evalBinOpV2 op opTy a b) ∧
    evalSym32 res.1 mb ps es res.2.2 = hi32 (evalBinOpV2 op opTy a b) := by
  have hMask64 : ∀ x : UInt64, maskVal opTy x = x := by
    intro x; cases opTy <;> simp [IntTy.is64] at h64
    all_goals
      apply u64_ext_lsb; intro k hk
      simp only [maskVal, IntTy.mask, UInt64.toBitVec_and, BitVec.getLsbD_and]
      have h1 : ∀ j < 64, (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD j = true := by decide
      rw [h1 k hk, Bool.and_true]
  have hShMask64 : opTy.shiftMask = 63 := by cases opTy <;> simp [IntTy.is64] at h64 <;> rfl
  have hSlt64Eq : signedLt opTy a b = signedLt .u64 a b := by
    cases opTy <;> simp [IntTy.is64] at h64 <;> rfl
  have hSlt64EqR : signedLt opTy b a = signedLt .u64 b a := by
    cases opTy <;> simp [IntTy.is64] at h64 <;> rfl
  have hShrS64Eq : shrSVal opTy a b = shrSVal .u64 a b := by
    cases opTy <;> simp [IntTy.is64] at h64 <;> rfl
  have hBoolCmp : ∀ (P : Prop) [Decidable P],
      lo32 (if P then (1 : UInt64) else 0) = (if P then (1 : UInt32) else 0) ∧
      hi32 (if P then (1 : UInt64) else 0) = 0 := by
    intro P _; split <;> exact ⟨rfl, rfl⟩
  cases op
  · -- add
    dsimp only [lowerBinOpSym64]
    have hz := c32_spec hWF 0; have ho := c32_spec hz.2.1 1; have e01 := sym32ArenaExt_trans hz.1 ho.1
    have hAL1 := Nat.lt_of_lt_of_le hAL e01.1; have hAH1 := Nat.lt_of_lt_of_le hAH e01.1
    have hBL1 := Nat.lt_of_lt_of_le hBL e01.1; have hBH1 := Nat.lt_of_lt_of_le hBH e01.1
    have evAL1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es aLo = lo32 a := by rw [evalSym32_ext e01 mb ps es _ hAL, evAL]
    have evAH1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es aHi = hi32 a := by rw [evalSym32_ext e01 mb ps es _ hAH, evAH]
    have evBL1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es bLo = lo32 b := by rw [evalSym32_ext e01 mb ps es _ hBL, evBL]
    have evBH1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es bHi = hi32 b := by rw [evalSym32_ext e01 mb ps es _ hBH, evBH]
    have s2 := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .add)
    have s3 := mkOp32_spec s2.2.1 s2.2.2.1 (Nat.lt_of_lt_of_le hAL1 s2.1.1) (op := .sltu)
    have e23 := sym32ArenaExt_trans s2.1 s3.1
    have s4 := mkOp32_spec s3.2.1 (Nat.lt_of_lt_of_le hAH1 e23.1) (Nat.lt_of_lt_of_le hBH1 e23.1) (op := .add)
    have e24 := sym32ArenaExt_trans e23 s4.1
    have s5 := mkOp32_spec s4.2.1 s4.2.2.1 (Nat.lt_of_lt_of_le s3.2.2.1 s4.1.1) (op := .add)
    have e25 := sym32ArenaExt_trans e24 s5.1
    refine ⟨sym32ArenaExt_trans e01 e25, s5.2.1, Nat.lt_of_lt_of_le s2.2.2.1 (sym32ArenaExt_trans s3.1 (sym32ArenaExt_trans s4.1 s5.1)).1, s5.2.2.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64]
      rw [evalSym32_ext (sym32ArenaExt_trans s3.1 (sym32ArenaExt_trans s4.1 s5.1)) mb ps es _ s2.2.2.1,
        s2.2.2.2, evalRvAlu, evAL1, evBL1, lo32_add]
    · simp only [evalBinOpV2, hMask64]
      rw [s5.2.2.2, evalRvAlu, s4.2.2.2, evalRvAlu, evalSym32_ext e23 mb ps es _ hAH1,
        evalSym32_ext e23 mb ps es _ hBH1, evAH1, evBH1,
        evalSym32_ext s4.1 mb ps es _ s3.2.2.1, s3.2.2.2, evalRvAlu, s2.2.2.2, evalRvAlu,
        evalSym32_ext s2.1 mb ps es _ hAL1, evAL1, evBL1, hi32_add]
  · -- sub
    dsimp only [lowerBinOpSym64]
    have hz := c32_spec hWF 0; have ho := c32_spec hz.2.1 1; have e01 := sym32ArenaExt_trans hz.1 ho.1
    have hAL1 := Nat.lt_of_lt_of_le hAL e01.1; have hAH1 := Nat.lt_of_lt_of_le hAH e01.1
    have hBL1 := Nat.lt_of_lt_of_le hBL e01.1; have hBH1 := Nat.lt_of_lt_of_le hBH e01.1
    have evAL1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es aLo = lo32 a := by rw [evalSym32_ext e01 mb ps es _ hAL, evAL]
    have evAH1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es aHi = hi32 a := by rw [evalSym32_ext e01 mb ps es _ hAH, evAH]
    have evBL1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es bLo = lo32 b := by rw [evalSym32_ext e01 mb ps es _ hBL, evBL]
    have evBH1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es bHi = hi32 b := by rw [evalSym32_ext e01 mb ps es _ hBH, evBH]
    have s2 := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .sltu)
    have s3 := mkOp32_spec s2.2.1 (Nat.lt_of_lt_of_le hAL1 s2.1.1) (Nat.lt_of_lt_of_le hBL1 s2.1.1) (op := .sub)
    have e23 := sym32ArenaExt_trans s2.1 s3.1
    have s4 := mkOp32_spec s3.2.1 (Nat.lt_of_lt_of_le hAH1 e23.1) (Nat.lt_of_lt_of_le hBH1 e23.1) (op := .sub)
    have e24 := sym32ArenaExt_trans e23 s4.1
    have s5 := mkOp32_spec s4.2.1 s4.2.2.1 (Nat.lt_of_lt_of_le s2.2.2.1 (sym32ArenaExt_trans s3.1 s4.1).1) (op := .sub)
    have e25 := sym32ArenaExt_trans e24 s5.1
    refine ⟨sym32ArenaExt_trans e01 e25, s5.2.1, Nat.lt_of_lt_of_le s3.2.2.1 (sym32ArenaExt_trans s4.1 s5.1).1, s5.2.2.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64]
      rw [evalSym32_ext (sym32ArenaExt_trans s4.1 s5.1) mb ps es _ s3.2.2.1,
        s3.2.2.2, evalRvAlu, evalSym32_ext s2.1 mb ps es _ hAL1, evalSym32_ext s2.1 mb ps es _ hBL1,
        evAL1, evBL1, lo32_sub]
    · simp only [evalBinOpV2, hMask64]
      rw [s5.2.2.2, evalRvAlu, s4.2.2.2, evalRvAlu, evalSym32_ext e23 mb ps es _ hAH1,
        evalSym32_ext e23 mb ps es _ hBH1, evAH1, evBH1,
        evalSym32_ext (sym32ArenaExt_trans s3.1 s4.1) mb ps es _ s2.2.2.1, s2.2.2.2, evalRvAlu,
        evAL1, evBL1, hi32_sub]
  · -- and
    dsimp only [lowerBinOpSym64]
    have hz := c32_spec hWF 0; have ho := c32_spec hz.2.1 1; have e01 := sym32ArenaExt_trans hz.1 ho.1
    have hAL1 := Nat.lt_of_lt_of_le hAL e01.1; have hAH1 := Nat.lt_of_lt_of_le hAH e01.1
    have hBL1 := Nat.lt_of_lt_of_le hBL e01.1; have hBH1 := Nat.lt_of_lt_of_le hBH e01.1
    have evAL1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es aLo = lo32 a := by rw [evalSym32_ext e01 mb ps es _ hAL, evAL]
    have evAH1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es aHi = hi32 a := by rw [evalSym32_ext e01 mb ps es _ hAH, evAH]
    have evBL1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es bLo = lo32 b := by rw [evalSym32_ext e01 mb ps es _ hBL, evBL]
    have evBH1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es bHi = hi32 b := by rw [evalSym32_ext e01 mb ps es _ hBH, evBH]
    have s2 := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .and)
    have s3 := mkOp32_spec s2.2.1 (Nat.lt_of_lt_of_le hAH1 s2.1.1) (Nat.lt_of_lt_of_le hBH1 s2.1.1) (op := .and)
    refine ⟨sym32ArenaExt_trans e01 (sym32ArenaExt_trans s2.1 s3.1), s3.2.1,
      Nat.lt_of_lt_of_le s2.2.2.1 s3.1.1, s3.2.2.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64]
      rw [evalSym32_ext s3.1 mb ps es _ s2.2.2.1, s2.2.2.2, evalRvAlu, evAL1, evBL1, lo32_and]
    · simp only [evalBinOpV2, hMask64]
      rw [s3.2.2.2, evalRvAlu, evalSym32_ext s2.1 mb ps es _ hAH1, evalSym32_ext s2.1 mb ps es _ hBH1,
        evAH1, evBH1, hi32_and]
  · -- or
    dsimp only [lowerBinOpSym64]
    have hz := c32_spec hWF 0; have ho := c32_spec hz.2.1 1; have e01 := sym32ArenaExt_trans hz.1 ho.1
    have hAL1 := Nat.lt_of_lt_of_le hAL e01.1; have hAH1 := Nat.lt_of_lt_of_le hAH e01.1
    have hBL1 := Nat.lt_of_lt_of_le hBL e01.1; have hBH1 := Nat.lt_of_lt_of_le hBH e01.1
    have evAL1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es aLo = lo32 a := by rw [evalSym32_ext e01 mb ps es _ hAL, evAL]
    have evAH1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es aHi = hi32 a := by rw [evalSym32_ext e01 mb ps es _ hAH, evAH]
    have evBL1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es bLo = lo32 b := by rw [evalSym32_ext e01 mb ps es _ hBL, evBL]
    have evBH1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es bHi = hi32 b := by rw [evalSym32_ext e01 mb ps es _ hBH, evBH]
    have s2 := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .or)
    have s3 := mkOp32_spec s2.2.1 (Nat.lt_of_lt_of_le hAH1 s2.1.1) (Nat.lt_of_lt_of_le hBH1 s2.1.1) (op := .or)
    refine ⟨sym32ArenaExt_trans e01 (sym32ArenaExt_trans s2.1 s3.1), s3.2.1,
      Nat.lt_of_lt_of_le s2.2.2.1 s3.1.1, s3.2.2.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64]
      rw [evalSym32_ext s3.1 mb ps es _ s2.2.2.1, s2.2.2.2, evalRvAlu, evAL1, evBL1, lo32_or]
    · simp only [evalBinOpV2, hMask64]
      rw [s3.2.2.2, evalRvAlu, evalSym32_ext s2.1 mb ps es _ hAH1, evalSym32_ext s2.1 mb ps es _ hBH1,
        evAH1, evBH1, hi32_or]
  · -- xor
    dsimp only [lowerBinOpSym64]
    have hz := c32_spec hWF 0; have ho := c32_spec hz.2.1 1; have e01 := sym32ArenaExt_trans hz.1 ho.1
    have hAL1 := Nat.lt_of_lt_of_le hAL e01.1; have hAH1 := Nat.lt_of_lt_of_le hAH e01.1
    have hBL1 := Nat.lt_of_lt_of_le hBL e01.1; have hBH1 := Nat.lt_of_lt_of_le hBH e01.1
    have evAL1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es aLo = lo32 a := by rw [evalSym32_ext e01 mb ps es _ hAL, evAL]
    have evAH1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es aHi = hi32 a := by rw [evalSym32_ext e01 mb ps es _ hAH, evAH]
    have evBL1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es bLo = lo32 b := by rw [evalSym32_ext e01 mb ps es _ hBL, evBL]
    have evBH1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es bHi = hi32 b := by rw [evalSym32_ext e01 mb ps es _ hBH, evBH]
    have s2 := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .xor)
    have s3 := mkOp32_spec s2.2.1 (Nat.lt_of_lt_of_le hAH1 s2.1.1) (Nat.lt_of_lt_of_le hBH1 s2.1.1) (op := .xor)
    refine ⟨sym32ArenaExt_trans e01 (sym32ArenaExt_trans s2.1 s3.1), s3.2.1,
      Nat.lt_of_lt_of_le s2.2.2.1 s3.1.1, s3.2.2.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64]
      rw [evalSym32_ext s3.1 mb ps es _ s2.2.2.1, s2.2.2.2, evalRvAlu, evAL1, evBL1, lo32_xor]
    · simp only [evalBinOpV2, hMask64]
      rw [s3.2.2.2, evalRvAlu, evalSym32_ext s2.1 mb ps es _ hAH1, evalSym32_ext s2.1 mb ps es _ hBH1,
        evAH1, evBH1, hi32_xor]
  · -- shl
    have h := lowerBinOpSym64_shl hWF hAL hAH hBL evAL evAH evBL
    have hEq : lowerBinOpSym64 nodes .shl aLo aHi bLo bHi = lowerBinOpSym64 nodes .shl aLo aHi bLo bLo := rfl
    rw [hEq]; refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64, hShMask64]; exact h.2.2.2.2.1
    · simp only [evalBinOpV2, hMask64, hShMask64]; exact h.2.2.2.2.2
  · -- shrU
    have h := lowerBinOpSym64_shrU hWF (bHi := bHi) hAL hAH hBL evAL evAH evBL
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64, hShMask64]; exact h.2.2.2.2.1
    · simp only [evalBinOpV2, hMask64, hShMask64]; exact h.2.2.2.2.2
  · -- shrS
    have h := lowerBinOpSym64_shrS hWF (bHi := bHi) hAL hAH hBL evAL evAH evBL
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64, hShrS64Eq]; exact h.2.2.2.2.1
    · simp only [evalBinOpV2, hMask64, hShrS64Eq]; exact h.2.2.2.2.2
  all_goals
    dsimp only [lowerBinOpSym64]
    have hz := c32_spec hWF 0; have ho := c32_spec hz.2.1 1; have e01 := sym32ArenaExt_trans hz.1 ho.1
    have hAL1 := Nat.lt_of_lt_of_le hAL e01.1; have hAH1 := Nat.lt_of_lt_of_le hAH e01.1
    have hBL1 := Nat.lt_of_lt_of_le hBL e01.1; have hBH1 := Nat.lt_of_lt_of_le hBH e01.1
    have hz1 := Nat.lt_of_lt_of_le hz.2.2.1 ho.1.1
    have evZ1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es (c32 nodes 0).2 = 0 := by
      rw [evalSym32_ext ho.1 mb ps es _ hz.2.2.1, hz.2.2.2.2]
    have evO1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es (c32 (c32 nodes 0).1 1).2 = 1 := ho.2.2.2.2 mb ps es
    have evAL1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es aLo = lo32 a := by rw [evalSym32_ext e01 mb ps es _ hAL, evAL]
    have evAH1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es aHi = hi32 a := by rw [evalSym32_ext e01 mb ps es _ hAH, evAH]
    have evBL1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es bLo = lo32 b := by rw [evalSym32_ext e01 mb ps es _ hBL, evBL]
    have evBH1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es bHi = hi32 b := by rw [evalSym32_ext e01 mb ps es _ hBH, evBH]
  · -- eq
    have s2 := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .xor)
    have s3 := mkOp32_spec s2.2.1 (Nat.lt_of_lt_of_le hAH1 s2.1.1) (Nat.lt_of_lt_of_le hBH1 s2.1.1) (op := .xor)
    have e23 := sym32ArenaExt_trans s2.1 s3.1
    have s4 := mkOp32_spec s3.2.1 (Nat.lt_of_lt_of_le s2.2.2.1 s3.1.1) s3.2.2.1 (op := .or)
    have e24 := sym32ArenaExt_trans e23 s4.1
    have s5 := mkOp32_spec s4.2.1 s4.2.2.1 (Nat.lt_of_lt_of_le ho.2.2.1 e24.1) (op := .sltu)
    have e25 := sym32ArenaExt_trans e24 s5.1
    refine ⟨sym32ArenaExt_trans e01 e25, s5.2.1, s5.2.2.1, Nat.lt_of_lt_of_le hz1 e25.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).1]
      rw [s5.2.2.2, evalRvAlu, s4.2.2.2, evalRvAlu, evalSym32_ext s3.1 mb ps es _ s2.2.2.1,
        s2.2.2.2, evalRvAlu, evAL1, evBL1, s3.2.2.2, evalRvAlu,
        evalSym32_ext s2.1 mb ps es _ hAH1, evalSym32_ext s2.1 mb ps es _ hBH1, evAH1, evBH1,
        evalSym32_ext e24 mb ps es _ ho.2.2.1, evO1, sltu_one_eq]
      have hOrEq : ((lo32 a ^^^ lo32 b) ||| (hi32 a ^^^ hi32 b) = 0) ↔ a = b := by
        rw [← lo32_xor, ← hi32_xor]
        have := or_lo_hi_eq_zero_iff (a ^^^ b)
        have hxor0 : (a ^^^ b = 0) ↔ a = b := by
          constructor
          · intro h; apply u64_ext_lsb; intro i hi
            have hb := congrArg (fun u : UInt64 => u.toBitVec.getLsbD i) h
            rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor] at hb
            have h0 : (0 : UInt64).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
            rw [h0] at hb
            cases ha1 : a.toBitVec.getLsbD i <;> cases hb1 : b.toBitVec.getLsbD i <;> simp_all
          · intro h; subst h; simp
        by_cases he : a = b
        · subst he; simp [UInt64.xor_self, lo32, hi32]
        · have hne : a ^^^ b ≠ 0 := fun h => he (hxor0.mp h)
          have hf : ((lo32 (a ^^^ b) ||| hi32 (a ^^^ b)) == 0) = false := by
            rw [this]; exact beq_false_of_ne hne
          simp [he, show (lo32 (a ^^^ b) ||| hi32 (a ^^^ b)) ≠ 0 from fun h => by rw [h] at hf; cases hf]
      by_cases he : a = b <;> simp [he, hOrEq]
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).2]
      rw [evalSym32_ext e25 mb ps es _ hz1, evZ1]
  · -- ne
    have s2 := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .xor)
    have s3 := mkOp32_spec s2.2.1 (Nat.lt_of_lt_of_le hAH1 s2.1.1) (Nat.lt_of_lt_of_le hBH1 s2.1.1) (op := .xor)
    have e23 := sym32ArenaExt_trans s2.1 s3.1
    have s4 := mkOp32_spec s3.2.1 (Nat.lt_of_lt_of_le s2.2.2.1 s3.1.1) s3.2.2.1 (op := .or)
    have e24 := sym32ArenaExt_trans e23 s4.1
    have s5 := mkOp32_spec s4.2.1 (Nat.lt_of_lt_of_le hz1 e24.1) s4.2.2.1 (op := .sltu)
    have e25 := sym32ArenaExt_trans e24 s5.1
    refine ⟨sym32ArenaExt_trans e01 e25, s5.2.1, s5.2.2.1, Nat.lt_of_lt_of_le hz1 e25.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).1]
      rw [s5.2.2.2, evalRvAlu, s4.2.2.2, evalRvAlu, evalSym32_ext s3.1 mb ps es _ s2.2.2.1,
        s2.2.2.2, evalRvAlu, evAL1, evBL1, s3.2.2.2, evalRvAlu,
        evalSym32_ext s2.1 mb ps es _ hAH1, evalSym32_ext s2.1 mb ps es _ hBH1, evAH1, evBH1,
        evalSym32_ext e24 mb ps es _ hz1, evZ1, sltu_zero_eq]
      rw [← lo32_xor, ← hi32_xor]
      have := or_lo_hi_eq_zero_iff (a ^^^ b)
      by_cases he : a = b
      · subst he; simp [UInt64.xor_self, lo32, hi32]
      · have hne : a ^^^ b ≠ 0 := by
          intro h; apply he; apply u64_ext_lsb; intro i hi
          have hb := congrArg (fun u : UInt64 => u.toBitVec.getLsbD i) h
          rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor] at hb
          have h0 : (0 : UInt64).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
          rw [h0] at hb
          cases ha1 : a.toBitVec.getLsbD i <;> cases hb1 : b.toBitVec.getLsbD i <;> simp_all
        have hf : ((lo32 (a ^^^ b) ||| hi32 (a ^^^ b)) == 0) = false := by rw [this]; exact beq_false_of_ne hne
        have hne2 : (lo32 (a ^^^ b) ||| hi32 (a ^^^ b)) ≠ 0 := fun h => by rw [h] at hf; cases hf
        simp [he, hne2]
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).2]
      rw [evalSym32_ext e25 mb ps es _ hz1, evZ1]
  · -- ltU
    have s2 := lowerLt64Aux_spec ho.2.1 .sltu ho.2.2.1 hAL1 hAH1 hBL1 hBH1 ho.2.2.2.2
    refine ⟨sym32ArenaExt_trans e01 s2.1, s2.2.1, s2.2.2.1, Nat.lt_of_lt_of_le hz1 s2.1.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).1]
      rw [s2.2.2.2, evAL1, evAH1, evBL1, evBH1, evalRvAlu]
      simp only [ltU64_iff]
      by_cases h1 : hi32 a < hi32 b <;> by_cases h2 : hi32 a = hi32 b <;> by_cases h3 : lo32 a < lo32 b <;> simp [h1, h2, h3]
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).2]
      rw [evalSym32_ext s2.1 mb ps es _ hz1, evZ1]
  · -- leU
    have sz2 := c32_spec ho.2.1 0
    have so2 := c32_spec sz2.2.1 1; have ez := sym32ArenaExt_trans sz2.1 so2.1
    have s4 := lowerLt64Aux_spec so2.2.1 .sltu so2.2.2.1 (Nat.lt_of_lt_of_le hBL1 ez.1)
      (Nat.lt_of_lt_of_le hBH1 ez.1) (Nat.lt_of_lt_of_le hAL1 ez.1) (Nat.lt_of_lt_of_le hAH1 ez.1) so2.2.2.2.2
    have e24 := sym32ArenaExt_trans ez s4.1
    have s5 := mkOp32_spec s4.2.1 s4.2.2.1 (Nat.lt_of_lt_of_le ho.2.2.1 e24.1) (op := .xor)
    have e25 := sym32ArenaExt_trans e24 s5.1
    refine ⟨sym32ArenaExt_trans e01 e25, s5.2.1, s5.2.2.1, Nat.lt_of_lt_of_le hz1 e25.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).1]
      rw [s5.2.2.2, evalRvAlu, s4.2.2.2, evalRvAlu, evalSym32_ext ez mb ps es _ hBL1,
        evalSym32_ext ez mb ps es _ hBH1, evalSym32_ext ez mb ps es _ hAL1,
        evalSym32_ext ez mb ps es _ hAH1, evBL1, evBH1, evAL1, evAH1,
        evalSym32_ext e24 mb ps es _ ho.2.2.1, evO1]
      have hleIff : (a ≤ b) ↔ ¬(b < a) := by show a.toNat ≤ b.toNat ↔ ¬(b.toNat < a.toNat); omega
      simp only [hleIff, ltU64_iff]
      by_cases h1 : hi32 b < hi32 a <;> by_cases h2 : hi32 b = hi32 a <;> by_cases h3 : lo32 b < lo32 a <;> simp [h1, h2, h3]
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).2]
      rw [evalSym32_ext e25 mb ps es _ hz1, evZ1]
  · -- gtU
    have s2 := lowerLt64Aux_spec ho.2.1 .sltu ho.2.2.1 hBL1 hBH1 hAL1 hAH1 ho.2.2.2.2
    refine ⟨sym32ArenaExt_trans e01 s2.1, s2.2.1, s2.2.2.1, Nat.lt_of_lt_of_le hz1 s2.1.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).1]
      rw [s2.2.2.2, evAL1, evAH1, evBL1, evBH1, evalRvAlu]
      simp only [ltU64_iff]
      by_cases h1 : hi32 b < hi32 a <;> by_cases h2 : hi32 b = hi32 a <;> by_cases h3 : lo32 b < lo32 a <;> simp [h1, h2, h3]
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).2]
      rw [evalSym32_ext s2.1 mb ps es _ hz1, evZ1]
  · -- geU
    have sz2 := c32_spec ho.2.1 0
    have so2 := c32_spec sz2.2.1 1; have ez := sym32ArenaExt_trans sz2.1 so2.1
    have s4 := lowerLt64Aux_spec so2.2.1 .sltu so2.2.2.1 (Nat.lt_of_lt_of_le hAL1 ez.1)
      (Nat.lt_of_lt_of_le hAH1 ez.1) (Nat.lt_of_lt_of_le hBL1 ez.1) (Nat.lt_of_lt_of_le hBH1 ez.1) so2.2.2.2.2
    have e24 := sym32ArenaExt_trans ez s4.1
    have s5 := mkOp32_spec s4.2.1 s4.2.2.1 (Nat.lt_of_lt_of_le ho.2.2.1 e24.1) (op := .xor)
    have e25 := sym32ArenaExt_trans e24 s5.1
    refine ⟨sym32ArenaExt_trans e01 e25, s5.2.1, s5.2.2.1, Nat.lt_of_lt_of_le hz1 e25.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).1]
      rw [s5.2.2.2, evalRvAlu, s4.2.2.2, evalRvAlu, evalSym32_ext ez mb ps es _ hAL1,
        evalSym32_ext ez mb ps es _ hAH1, evalSym32_ext ez mb ps es _ hBL1,
        evalSym32_ext ez mb ps es _ hBH1, evBL1, evBH1, evAL1, evAH1,
        evalSym32_ext e24 mb ps es _ ho.2.2.1, evO1]
      have hgeIff : (b ≤ a) ↔ ¬(a < b) := by show b.toNat ≤ a.toNat ↔ ¬(a.toNat < b.toNat); omega
      simp only [hgeIff, ltU64_iff]
      by_cases h1 : hi32 a < hi32 b <;> by_cases h2 : hi32 a = hi32 b <;> by_cases h3 : lo32 a < lo32 b <;> simp [h1, h2, h3]
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).2]
      rw [evalSym32_ext e25 mb ps es _ hz1, evZ1]
  · -- ltS
    have s2 := lowerLt64Aux_spec ho.2.1 .slt ho.2.2.1 hAL1 hAH1 hBL1 hBH1 ho.2.2.2.2
    refine ⟨sym32ArenaExt_trans e01 s2.1, s2.2.1, s2.2.2.1, Nat.lt_of_lt_of_le hz1 s2.1.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64, hSlt64Eq, (hBoolCmp _).1]
      rw [s2.2.2.2, evAL1, evAH1, evBL1, evBH1, evalRvAlu]
      simp only [ltS64_iff]
      cases h1 : slt32 (hi32 a) (hi32 b) <;> by_cases h2 : hi32 a = hi32 b <;> by_cases h3 : lo32 a < lo32 b <;> simp [h2, h3]
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).2]
      rw [evalSym32_ext s2.1 mb ps es _ hz1, evZ1]
  · -- leS
    have sz2 := c32_spec ho.2.1 0
    have so2 := c32_spec sz2.2.1 1; have ez := sym32ArenaExt_trans sz2.1 so2.1
    have s4 := lowerLt64Aux_spec so2.2.1 .slt so2.2.2.1 (Nat.lt_of_lt_of_le hBL1 ez.1)
      (Nat.lt_of_lt_of_le hBH1 ez.1) (Nat.lt_of_lt_of_le hAL1 ez.1) (Nat.lt_of_lt_of_le hAH1 ez.1) so2.2.2.2.2
    have e24 := sym32ArenaExt_trans ez s4.1
    have s5 := mkOp32_spec s4.2.1 s4.2.2.1 (Nat.lt_of_lt_of_le ho.2.2.1 e24.1) (op := .xor)
    have e25 := sym32ArenaExt_trans e24 s5.1
    refine ⟨sym32ArenaExt_trans e01 e25, s5.2.1, s5.2.2.1, Nat.lt_of_lt_of_le hz1 e25.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64, hSlt64EqR, (hBoolCmp _).1]
      rw [s5.2.2.2, evalRvAlu, s4.2.2.2, evalRvAlu, evalSym32_ext ez mb ps es _ hBL1,
        evalSym32_ext ez mb ps es _ hBH1, evalSym32_ext ez mb ps es _ hAL1,
        evalSym32_ext ez mb ps es _ hAH1, evBL1, evBH1, evAL1, evAH1,
        evalSym32_ext e24 mb ps es _ ho.2.2.1, evO1]
      have hnot : ((!signedLt .u64 b a) = true) ↔ ¬(signedLt .u64 b a = true) := by cases signedLt .u64 b a <;> simp
      simp only [hnot, ltS64_iff]
      cases h1 : slt32 (hi32 b) (hi32 a) <;> by_cases h2 : hi32 b = hi32 a <;> by_cases h3 : lo32 b < lo32 a <;> simp [h2, h3]
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).2]
      rw [evalSym32_ext e25 mb ps es _ hz1, evZ1]
  · -- gtS
    have s2 := lowerLt64Aux_spec ho.2.1 .slt ho.2.2.1 hBL1 hBH1 hAL1 hAH1 ho.2.2.2.2
    refine ⟨sym32ArenaExt_trans e01 s2.1, s2.2.1, s2.2.2.1, Nat.lt_of_lt_of_le hz1 s2.1.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64, hSlt64EqR, (hBoolCmp _).1]
      rw [s2.2.2.2, evAL1, evAH1, evBL1, evBH1, evalRvAlu]
      simp only [ltS64_iff]
      cases h1 : slt32 (hi32 b) (hi32 a) <;> by_cases h2 : hi32 b = hi32 a <;> by_cases h3 : lo32 b < lo32 a <;> simp [h2, h3]
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).2]
      rw [evalSym32_ext s2.1 mb ps es _ hz1, evZ1]
  · -- geS
    have sz2 := c32_spec ho.2.1 0
    have so2 := c32_spec sz2.2.1 1; have ez := sym32ArenaExt_trans sz2.1 so2.1
    have s4 := lowerLt64Aux_spec so2.2.1 .slt so2.2.2.1 (Nat.lt_of_lt_of_le hAL1 ez.1)
      (Nat.lt_of_lt_of_le hAH1 ez.1) (Nat.lt_of_lt_of_le hBL1 ez.1) (Nat.lt_of_lt_of_le hBH1 ez.1) so2.2.2.2.2
    have e24 := sym32ArenaExt_trans ez s4.1
    have s5 := mkOp32_spec s4.2.1 s4.2.2.1 (Nat.lt_of_lt_of_le ho.2.2.1 e24.1) (op := .xor)
    have e25 := sym32ArenaExt_trans e24 s5.1
    refine ⟨sym32ArenaExt_trans e01 e25, s5.2.1, s5.2.2.1, Nat.lt_of_lt_of_le hz1 e25.1, ?_, ?_⟩
    · simp only [evalBinOpV2, hMask64, hSlt64Eq, (hBoolCmp _).1]
      rw [s5.2.2.2, evalRvAlu, s4.2.2.2, evalRvAlu, evalSym32_ext ez mb ps es _ hAL1,
        evalSym32_ext ez mb ps es _ hAH1, evalSym32_ext ez mb ps es _ hBL1,
        evalSym32_ext ez mb ps es _ hBH1, evBL1, evBH1, evAL1, evAH1,
        evalSym32_ext e24 mb ps es _ ho.2.2.1, evO1]
      have hnot : ((!signedLt .u64 a b) = true) ↔ ¬(signedLt .u64 a b = true) := by cases signedLt .u64 a b <;> simp
      simp only [hnot, ltS64_iff]
      cases h1 : slt32 (hi32 a) (hi32 b) <;> by_cases h2 : hi32 a = hi32 b <;> by_cases h3 : lo32 a < lo32 b <;> simp [h2, h3]
    · simp only [evalBinOpV2, hMask64, (hBoolCmp _).2]
      rw [evalSym32_ext e25 mb ps es _ hz1, evZ1]

private theorem shrS32_eq_lo32 (opTy : IntTy) (h32 : opTy.is64 = false) (a b : UInt64) :
    (match opTy with
      | .u8 | .i8 => sra32 (lo32 (sextToU64 opTy a)) (lo32 b &&& opTy.shiftMask) &&& 0xFF
      | .u16 | .i16 => sra32 (lo32 (sextToU64 opTy a)) (lo32 b &&& opTy.shiftMask) &&& 0xFFFF
      | _ => sra32 (lo32 (sextToU64 opTy a)) (lo32 b &&& opTy.shiftMask)) =
    lo32 (shrSVal opTy a b) := by
  have hShLt32 : (lo32 b &&& opTy.shiftMask).toNat < 32 := shiftMask_lt_32 opTy h32 (lo32 b)
  have hSh31 : ((lo32 b &&& opTy.shiftMask) &&& 31).toNat = (lo32 b &&& opTy.shiftMask).toNat := by
    rw [u32_and_31_toNat]; exact Nat.mod_eq_of_lt hShLt32
  have hSh64 : ((b.toUInt32 &&& opTy.shiftMask).toUInt64).toNat = (lo32 b &&& opTy.shiftMask).toNat :=
    UInt32.toNat_toUInt64 _
  have hSra64 : ∀ i < 32, (shrSVal opTy a b).toBitVec.getLsbD i =
      ((if i + (lo32 b &&& opTy.shiftMask).toNat < 32 then
          (lo32 (sextToU64 opTy a)).toBitVec.getLsbD (i + (lo32 b &&& opTy.shiftMask).toNat)
        else (lo32 (sextToU64 opTy a)).toBitVec.getLsbD 31) && opTy.mask.toBitVec.getLsbD i) := by
    intro i hi
    unfold shrSVal; dsimp only
    have hbw : opTy.bitWidth ≤ 32 := by cases opTy <;> simp [IntTy.is64] at h32 <;> decide
    have hSign64 : ((sextToU64 opTy a &&& 0x8000000000000000) != 0) = (lo32 (sextToU64 opTy a)).toBitVec.getLsbD 31 := by
      rw [u64_bit63_bne_zero, sextToU64_bit_non64 opTy a h32 63 (by omega), lo32_bit _ 31 (by omega),
        sextToU64_bit_non64 opTy a h32 31 (by omega)]
      simp only [show ¬(63 < opTy.bitWidth) by omega, ↓reduceIte]
      by_cases h31 : 31 < opTy.bitWidth
      · have h32eq : opTy.bitWidth = 32 := by omega
        rw [h32eq]; simp
      · simp [h31]
    by_cases h0 : (lo32 b &&& opTy.shiftMask).toNat = 0
    · have hsh0 : (b.toUInt32 &&& opTy.shiftMask).toUInt64 = 0 := u64_eq_of_toNat_eq (hSh64.trans h0)
      simp only [hsh0, beq_self_eq_true, ↓reduceIte, UInt64.toBitVec_and, BitVec.getLsbD_and,
        h0, Nat.add_zero, hi]
      rw [lo32_bit _ i hi]
    · have hshNe : (b.toUInt32 &&& opTy.shiftMask).toUInt64 ≠ 0 := fun h => h0 (by rw [← hSh64, h]; rfl)
      have hshF : ((b.toUInt32 &&& opTy.shiftMask).toUInt64 == 0) = false := beq_false_of_ne hshNe
      simp only [hshF, Bool.false_eq_true, ↓reduceIte, hSign64]
      have hshMod64 : ((b.toUInt32 &&& opTy.shiftMask).toUInt64).toNat % 64 = (lo32 b &&& opTy.shiftMask).toNat := by
        rw [hSh64]; exact Nat.mod_eq_of_lt (by omega)
      have hsub64 : (64 - (b.toUInt32 &&& opTy.shiftMask).toUInt64).toNat = 64 - (lo32 b &&& opTy.shiftMask).toNat := by
        rw [UInt64.toNat_sub_of_le]
        · rw [hSh64]; rfl
        · show ((b.toUInt32 &&& opTy.shiftMask).toUInt64).toNat ≤ (64 : UInt64).toNat
          have : (64 : UInt64).toNat = 64 := rfl; rw [hSh64]; omega
      cases hs : (lo32 (sextToU64 opTy a)).toBitVec.getLsbD 31 with
      | true =>
          simp only [↓reduceIte, UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_or, BitVec.getLsbD_or,
            u64_shiftRight_bit, u64_shiftLeft_bit _ _ i (by omega), hshMod64, hsub64,
            Nat.mod_eq_of_lt (show 64 - (lo32 b &&& opTy.shiftMask).toNat < 64 by omega)]
          have hnle : ¬(64 - (lo32 b &&& opTy.shiftMask).toNat ≤ i) := by omega
          simp only [hnle, ↓reduceIte, Bool.or_false]
          congr 1
          by_cases hlt : i + (lo32 b &&& opTy.shiftMask).toNat < 32
          · simp only [hlt, ↓reduceIte]; rw [lo32_bit _ _ hlt]
          · simp only [hlt, ↓reduceIte]
            rw [sextToU64_bit_non64 opTy a h32 _ (by omega)]
            simp only [show ¬(i + (lo32 b &&& opTy.shiftMask).toNat < opTy.bitWidth) by omega, ↓reduceIte]
            rw [lo32_bit _ 31 (by omega), sextToU64_bit_non64 opTy a h32 31 (by omega)] at hs
            by_cases h31 : 31 < opTy.bitWidth
            · have h32eq : opTy.bitWidth = 32 := by omega
              rw [h32eq] at hs ⊢; simp at hs; exact hs
            · simp [h31] at hs; exact hs
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toBitVec_and, BitVec.getLsbD_and,
            u64_shiftRight_bit, hshMod64]
          congr 1
          by_cases hlt : i + (lo32 b &&& opTy.shiftMask).toNat < 32
          · simp only [hlt, ↓reduceIte]; rw [lo32_bit _ _ hlt]
          · simp only [hlt, ↓reduceIte]
            rw [sextToU64_bit_non64 opTy a h32 _ (by omega)]
            simp only [show ¬(i + (lo32 b &&& opTy.shiftMask).toNat < opTy.bitWidth) by omega, ↓reduceIte]
            rw [lo32_bit _ 31 (by omega), sextToU64_bit_non64 opTy a h32 31 (by omega)] at hs
            by_cases h31 : 31 < opTy.bitWidth
            · have h32eq : opTy.bitWidth = 32 := by omega
              rw [h32eq] at hs ⊢; simp at hs; exact hs
            · simp [h31] at hs; exact hs
  apply u32_ext_lsb; intro i hi
  rw [lo32_bit _ i hi, hSra64 i hi]
  cases opTy <;> simp [IntTy.is64] at h32
  all_goals
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, sra32_bit _ _ i hi, hSh31, IntTy.mask]
    have hm : ∀ k < 32,
        (0xFF : UInt32).toBitVec.getLsbD k = (0xFF : UInt64).toBitVec.getLsbD k ∧
        (0xFFFF : UInt32).toBitVec.getLsbD k = (0xFFFF : UInt64).toBitVec.getLsbD k ∧
        (0xFFFFFFFF : UInt64).toBitVec.getLsbD k = true := by decide
    rcases hm i hi with ⟨h8, h16, h32m⟩
    try rw [h8]
    try rw [h16]
    try rw [h32m, Bool.and_true]

theorem lowerBinOpSym_spec {nodes : List Sym32} (hWF : Sym32ArenaWF nodes)
    (op : BinOpV2) (opTy : IntTy)
    {aLo aHi bLo bHi : Nat}
    (hAL : aLo < nodes.length) (hAH : aHi < nodes.length)
    (hBL : bLo < nodes.length) (hBH : bHi < nodes.length)
    {mb : UInt32} {ps : List UInt64} {es : List (UInt32 × UInt32)} {a b : UInt64}
    (hmA : maskVal opTy a = a) (hmB : maskVal opTy b = b)
    (evAL : evalSym32 nodes mb ps es aLo = lo32 a)
    (evAH : evalSym32 nodes mb ps es aHi = hi32 a)
    (evBL : evalSym32 nodes mb ps es bLo = lo32 b)
    (evBH : evalSym32 nodes mb ps es bHi = hi32 b) :
    let res := lowerBinOpSym nodes op opTy aLo aHi bLo bHi
    Sym32ArenaExt nodes res.1 ∧ Sym32ArenaWF res.1 ∧ res.2.1 < res.1.length ∧ res.2.2 < res.1.length ∧
    evalSym32 res.1 mb ps es res.2.1 = lo32 (evalBinOpV2 op opTy a b) ∧
    evalSym32 res.1 mb ps es res.2.2 = hi32 (evalBinOpV2 op opTy a b) := by
  unfold lowerBinOpSym
  cases h64 : opTy.is64 with
  | true =>
      simp only [↓reduceIte]
      exact lowerBinOpSym64_spec hWF op opTy h64 hAL hAH hBL hBH evAL evAH evBL evBH
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hRes32 : (op.resultTy opTy).is64 = false := by
        cases op <;> simp only [BinOpV2.resultTy] <;> first | exact h64 | rfl
      have hHiRes : hi32 (evalBinOpV2 op opTy a b) = 0 := by
        have hMaskIdem : ∀ (t : IntTy) (x : UInt64), maskVal t (maskVal t x) = maskVal t x := by
          intro t x; apply u64_ext_lsb; intro i hi
          simp only [maskVal, UInt64.toBitVec_and, BitVec.getLsbD_and, Bool.and_assoc, Bool.and_self]
        have hBoolMask : ∀ (P : Prop) [Decidable P], maskVal .u32 (if P then 1 else 0) = if P then 1 else 0 := by
          intro P _; split <;> rfl
        have hShrSMask : ∀ x y, maskVal opTy (shrSVal opTy x y) = shrSVal opTy x y := by
          intro x y; unfold shrSVal; dsimp only
          split
          · exact hMaskIdem opTy _
          · split
            · exact hMaskIdem opTy _
            · exact hMaskIdem opTy _
        have hM : maskVal (op.resultTy opTy) (evalBinOpV2 op opTy a b) = evalBinOpV2 op opTy a b := by
          cases op
          · exact hMaskIdem opTy _
          · exact hMaskIdem opTy _
          · apply u64_ext_lsb; intro i hi
            simp only [evalBinOpV2, BinOpV2.resultTy, BinOpV2.isComparison, Bool.false_eq_true, ↓reduceIte,
              maskVal, UInt64.toBitVec_and, BitVec.getLsbD_and]
            cases opTy.mask.toBitVec.getLsbD i <;> simp
          · apply u64_ext_lsb; intro i hi
            simp only [evalBinOpV2, BinOpV2.resultTy, BinOpV2.isComparison, Bool.false_eq_true, ↓reduceIte,
              maskVal, UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
            cases opTy.mask.toBitVec.getLsbD i <;> simp
          · apply u64_ext_lsb; intro i hi
            simp only [evalBinOpV2, BinOpV2.resultTy, BinOpV2.isComparison, Bool.false_eq_true, ↓reduceIte,
              maskVal, UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor]
            cases opTy.mask.toBitVec.getLsbD i <;> simp
          · exact hMaskIdem opTy _
          · exact hMaskIdem opTy _
          · exact hShrSMask _ _
          · exact hBoolMask _
          · exact hBoolMask _
          · exact hBoolMask _
          · exact hBoolMask _
          · exact hBoolMask _
          · exact hBoolMask _
          · exact hBoolMask _
          · exact hBoolMask _
          · exact hBoolMask _
          · exact hBoolMask _
        exact hi32_eq_zero_of_masked_non64 hRes32 hM
      have hBoolCmp : ∀ (P : Prop) [Decidable P],
          lo32 (if P then (1 : UInt64) else 0) = (if P then (1 : UInt32) else 0) := by
        intro P _; split <;> rfl
      have hNatA := masked_non64_toNat_eq_lo32 h64 hmA
      have hNatB := masked_non64_toNat_eq_lo32 h64 hmB
      have hEqIff : (a = b) ↔ (lo32 a = lo32 b) :=
        ⟨fun h => by rw [h], fun h => u64_eq_of_toNat_eq (by rw [hNatA, hNatB, h])⟩
      have hLtIff : (a < b) ↔ (lo32 a < lo32 b) := by
        show a.toNat < b.toNat ↔ (lo32 a).toNat < (lo32 b).toNat; rw [hNatA, hNatB]
      have hLeIff : (a ≤ b) ↔ ¬(lo32 b < lo32 a) := by
        show a.toNat ≤ b.toNat ↔ ¬((lo32 b).toNat < (lo32 a).toNat); rw [hNatA, hNatB]; omega
      have hGeIff : (b ≤ a) ↔ ¬(lo32 a < lo32 b) := by
        show b.toNat ≤ a.toNat ↔ ¬((lo32 a).toNat < (lo32 b).toNat); rw [hNatA, hNatB]; omega
      have hz := c32_spec hWF 0
      have ho := c32_spec hz.2.1 1
      have e01 := sym32ArenaExt_trans hz.1 ho.1
      have hAL1 := Nat.lt_of_lt_of_le hAL e01.1
      have hBL1 := Nat.lt_of_lt_of_le hBL e01.1
      have hz1 := Nat.lt_of_lt_of_le hz.2.2.1 ho.1.1
      have evZ1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es (c32 nodes 0).2 = 0 := by
        rw [evalSym32_ext ho.1 mb ps es _ hz.2.2.1, hz.2.2.2.2]
      have evO1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es (c32 (c32 nodes 0).1 1).2 = 1 := ho.2.2.2.2 mb ps es
      have evAL1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es aLo = lo32 a := by rw [evalSym32_ext e01 mb ps es _ hAL, evAL]
      have evBL1 : evalSym32 (c32 (c32 nodes 0).1 1).1 mb ps es bLo = lo32 b := by rw [evalSym32_ext e01 mb ps es _ hBL, evBL]
      have hFinish : ∀ (n2 : List Sym32) (res : Nat),
          Sym32ArenaExt (c32 (c32 nodes 0).1 1).1 n2 → Sym32ArenaWF n2 → res < n2.length →
          evalSym32 n2 mb ps es res = lo32 (evalBinOpV2 op opTy a b) →
          Sym32ArenaExt nodes n2 ∧ Sym32ArenaWF n2 ∧ res < n2.length ∧ (c32 nodes 0).2 < n2.length ∧
          evalSym32 n2 mb ps es res = lo32 (evalBinOpV2 op opTy a b) ∧
          evalSym32 n2 mb ps es (c32 nodes 0).2 = hi32 (evalBinOpV2 op opTy a b) := by
        intro n2 res he hw hr hev
        exact ⟨sym32ArenaExt_trans e01 he, hw, hr, Nat.lt_of_lt_of_le hz1 he.1, hev, by
          rw [evalSym32_ext he mb ps es _ hz1, evZ1, hHiRes]⟩
      cases op
      · -- add
        have sa := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .add)
        have sb := maskSym32_spec sa.2.1 opTy sa.2.2.1
        apply hFinish _ _ (sym32ArenaExt_trans sa.1 sb.1) sb.2.1 sb.2.2.1
        rw [evalBinOpV2, hmA, hmB]
        exact maskSym32_eval_lo32 sa.2.1 opTy h64 sa.2.2.1 (by rw [sa.2.2.2, evalRvAlu, evAL1, evBL1, lo32_add])
      · -- sub
        have sa := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .sub)
        have sb := maskSym32_spec sa.2.1 opTy sa.2.2.1
        apply hFinish _ _ (sym32ArenaExt_trans sa.1 sb.1) sb.2.1 sb.2.2.1
        rw [evalBinOpV2, hmA, hmB]
        exact maskSym32_eval_lo32 sa.2.1 opTy h64 sa.2.2.1 (by rw [sa.2.2.2, evalRvAlu, evAL1, evBL1, lo32_sub])
      · -- and
        have sa := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .and)
        apply hFinish _ _ sa.1 sa.2.1 sa.2.2.1
        rw [sa.2.2.2, evalRvAlu, evAL1, evBL1, evalBinOpV2, hmA, hmB, lo32_and]
      · -- or
        have sa := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .or)
        apply hFinish _ _ sa.1 sa.2.1 sa.2.2.1
        rw [sa.2.2.2, evalRvAlu, evAL1, evBL1, evalBinOpV2, hmA, hmB, lo32_or]
      · -- xor
        have sa := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .xor)
        apply hFinish _ _ sa.1 sa.2.1 sa.2.2.1
        rw [sa.2.2.2, evalRvAlu, evAL1, evBL1, evalBinOpV2, hmA, hmB, lo32_xor]
      · -- shl
        have sa := shiftMaskSym32_spec ho.2.1 opTy h64 hBL1
        have sb := mkOp32_spec sa.2.1 (Nat.lt_of_lt_of_le hAL1 sa.1.1) sa.2.2.1 (op := .sll)
        have sc := maskSym32_spec sb.2.1 opTy sb.2.2.1
        apply hFinish _ _ (sym32ArenaExt_trans sa.1 (sym32ArenaExt_trans sb.1 sc.1)) sc.2.1 sc.2.2.1
        rw [evalBinOpV2, hmA, hmB]
        apply maskSym32_eval_lo32 sb.2.1 opTy h64 sb.2.2.1
        rw [sb.2.2.2, evalRvAlu, evalSym32_ext sa.1 mb ps es _ hAL1, evAL1, sa.2.2.2, evBL1]
        have hShLt : (lo32 b &&& opTy.shiftMask).toNat < 32 := shiftMask_lt_32 opTy h64 (lo32 b)
        have hbLo : b.toUInt32 = lo32 b := rfl
        rw [hbLo]
        apply u32_ext_lsb; intro i hi
        rw [u32_shiftLeft_bit _ _ i hi, lo32_bit _ i hi, u64_shiftLeft_bit _ _ i (by omega),
          UInt32.toNat_toUInt64, Nat.mod_eq_of_lt hShLt, Nat.mod_eq_of_lt (by omega : (lo32 b &&& opTy.shiftMask).toNat < 64)]
        split
        · exact lo32_bit a _ (by omega)
        · rfl
      · -- shrU
        have sa := shiftMaskSym32_spec ho.2.1 opTy h64 hBL1
        have sb := mkOp32_spec sa.2.1 (Nat.lt_of_lt_of_le hAL1 sa.1.1) sa.2.2.1 (op := .srl)
        apply hFinish _ _ (sym32ArenaExt_trans sa.1 sb.1) sb.2.1 sb.2.2.1
        rw [sb.2.2.2, evalRvAlu, evalSym32_ext sa.1 mb ps es _ hAL1, evAL1, sa.2.2.2, evBL1,
          evalBinOpV2, hmA, hmB]
        have hShLt : (lo32 b &&& opTy.shiftMask).toNat < 32 := shiftMask_lt_32 opTy h64 (lo32 b)
        have hbLo : b.toUInt32 = lo32 b := rfl
        rw [hbLo]
        have hNoMask : maskVal opTy (a >>> (lo32 b &&& opTy.shiftMask).toUInt64) =
            a >>> (lo32 b &&& opTy.shiftMask).toUInt64 := by
          apply u64_ext_lsb; intro i hi
          rw [maskVal, UInt64.toBitVec_and, BitVec.getLsbD_and, u64_shiftRight_bit, UInt32.toNat_toUInt64,
            Nat.mod_eq_of_lt (by omega : (lo32 b &&& opTy.shiftMask).toNat < 64)]
          have hAbit : ∀ k < 64, opTy.mask.toBitVec.getLsbD k = false → a.toBitVec.getLsbD k = false := by
            intro k hk hm0
            have := congrArg (fun u : UInt64 => u.toBitVec.getLsbD k) hmA
            rw [maskVal, UInt64.toBitVec_and, BitVec.getLsbD_and, hm0, Bool.and_false] at this
            exact this.symm
          have hMono : opTy.mask.toBitVec.getLsbD i = false →
              i + (lo32 b &&& opTy.shiftMask).toNat < 64 →
              opTy.mask.toBitVec.getLsbD (i + (lo32 b &&& opTy.shiftMask).toNat) = false := by
            cases opTy <;> simp [IntTy.is64] at h64
            all_goals
              intro hmi hlt64
              have hM : ∀ k < 64,
                  (0xFF : UInt64).toBitVec.getLsbD k = decide (k < 8) ∧
                  (0xFFFF : UInt64).toBitVec.getLsbD k = decide (k < 16) ∧
                  (0xFFFFFFFF : UInt64).toBitVec.getLsbD k = decide (k < 32) := by decide
              simp only [IntTy.mask] at hmi ⊢
              first
                | (rw [(hM i hi).1] at hmi; rw [(hM _ hlt64).1]; have := of_decide_eq_false hmi; exact decide_eq_false (by omega))
                | (rw [(hM i hi).2.1] at hmi; rw [(hM _ hlt64).2.1]; have := of_decide_eq_false hmi; exact decide_eq_false (by omega))
                | (rw [(hM i hi).2.2] at hmi; rw [(hM _ hlt64).2.2]; have := of_decide_eq_false hmi; exact decide_eq_false (by omega))
          cases hmi : opTy.mask.toBitVec.getLsbD i with
          | true => simp only [Bool.and_true]
          | false =>
              simp only [Bool.and_false]
              by_cases hlt64 : i + (lo32 b &&& opTy.shiftMask).toNat < 64
              · exact (hAbit _ hlt64 (hMono hmi hlt64)).symm
              · exact (getLsbD_ge_64 _ _ (by omega)).symm
        rw [hNoMask]
        apply u32_ext_lsb; intro i hi
        rw [u32_shiftRight_bit, lo32_bit _ i hi, u64_shiftRight_bit, UInt32.toNat_toUInt64,
          Nat.mod_eq_of_lt hShLt, Nat.mod_eq_of_lt (by omega : (lo32 b &&& opTy.shiftMask).toNat < 64)]
        by_cases h32 : i + (lo32 b &&& opTy.shiftMask).toNat < 32
        · exact lo32_bit a _ h32
        · rw [getLsbD_ge_32 _ _ (by omega)]
          have hHi0 := hi32_eq_zero_of_masked_non64 h64 hmA
          by_cases h64lt : i + (lo32 b &&& opTy.shiftMask).toNat < 64
          · have hk := hi32_bit a (i + (lo32 b &&& opTy.shiftMask).toNat - 32) (by omega)
            rw [hHi0] at hk
            have : i + (lo32 b &&& opTy.shiftMask).toNat - 32 + 32 = i + (lo32 b &&& opTy.shiftMask).toNat := by omega
            rw [this] at hk; rw [← hk]; exact BitVec.getLsbD_zero.symm
          · exact (getLsbD_ge_64 _ _ (by omega)).symm
      · -- shrS
        rcases pair_exists (sextSym32 (c32 (c32 nodes 0).1 1).1 opTy aLo) with ⟨na, ida, hpa⟩
        have sa := sextSym32_spec ho.2.1 opTy hAL1; rw [hpa] at sa; simp only at sa
        rcases pair_exists (shiftMaskSym32 na opTy bLo) with ⟨nb, idb, hpb⟩
        have sb := shiftMaskSym32_spec sa.2.1 opTy h64 (Nat.lt_of_lt_of_le hBL1 sa.1.1); rw [hpb] at sb; simp only at sb
        have eab := sym32ArenaExt_trans sa.1 sb.1
        rcases pair_exists (mkOp32 nb .sra ida idb) with ⟨nc, idc, hpc⟩
        have sc := mkOp32_step sb.2.1 .sra (Nat.lt_of_lt_of_le sa.2.2.1 sb.1.1) sb.2.2.1 hpc
        have sd := maskSym32_spec sc.2.1 opTy sc.2.2.1
        dsimp only; rw [hpa, hpb, hpc]
        apply hFinish _ _ (sym32ArenaExt_trans eab (sym32ArenaExt_trans sc.1 sd.1)) sd.2.1 sd.2.2.1
        have hSEa : evalSym32 na mb ps es ida = lo32 (sextToU64 opTy a) := by
          have h := sextSym32_eval_lo32 ho.2.1 opTy h64 hAL1 evAL1; rw [hpa] at h; exact h
        have hShEq : evalSym32 nc mb ps es idc = sra32 (lo32 (sextToU64 opTy a)) (lo32 b &&& opTy.shiftMask) := by
          rw [sc.2.2.2, evalRvAlu, evalSym32_ext sb.1 mb ps es _ sa.2.2.1, hSEa]
          unfold sra32
          rw [sb.2.2.2, evalSym32_ext sa.1 mb ps es _ hBL1, evBL1]
          have hShLt : (lo32 b &&& opTy.shiftMask).toNat < 32 := shiftMask_lt_32 opTy h64 (lo32 b)
          have h31 : (lo32 b &&& opTy.shiftMask) &&& 31 = lo32 b &&& opTy.shiftMask :=
            u32_eq_of_toNat_eq (by rw [u32_and_31_toNat]; exact Nat.mod_eq_of_lt hShLt)
          rw [h31]
        rw [sd.2.2.2, hShEq, evalBinOpV2, hmA, hmB]
        have hS32 := shrS32_eq_lo32 opTy h64 a b
        cases opTy <;> simp [IntTy.is64] at h64 <;> exact hS32
      · -- eq
        have sa := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .xor)
        have sb := mkOp32_spec sa.2.1 sa.2.2.1 (Nat.lt_of_lt_of_le ho.2.2.1 sa.1.1) (op := .sltu)
        apply hFinish _ _ (sym32ArenaExt_trans sa.1 sb.1) sb.2.1 sb.2.2.1
        rw [sb.2.2.2, evalRvAlu, sa.2.2.2, evalRvAlu, evAL1, evBL1, evalSym32_ext sa.1 mb ps es _ ho.2.2.1,
          evO1, sltu_one_eq, evalBinOpV2, hmA, hmB, hBoolCmp]
        simp only [u32_xor_eq_zero_iff, ← hEqIff, beq_iff_eq]
      · -- ne
        have sa := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .xor)
        have sb := mkOp32_spec sa.2.1 (Nat.lt_of_lt_of_le hz1 sa.1.1) sa.2.2.1 (op := .sltu)
        apply hFinish _ _ (sym32ArenaExt_trans sa.1 sb.1) sb.2.1 sb.2.2.1
        rw [sb.2.2.2, evalRvAlu, sa.2.2.2, evalRvAlu, evAL1, evBL1, evalSym32_ext sa.1 mb ps es _ hz1,
          evZ1, sltu_zero_eq, evalBinOpV2, hmA, hmB, hBoolCmp]
        by_cases he : a = b
        · subst he; simp
        · have hne : lo32 a ^^^ lo32 b ≠ 0 := fun h => he (hEqIff.mpr ((u32_xor_eq_zero_iff _ _).mp h))
          simp [he, hne]
      · -- ltU
        have sa := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .sltu)
        apply hFinish _ _ sa.1 sa.2.1 sa.2.2.1
        rw [sa.2.2.2, evalRvAlu, evAL1, evBL1, evalBinOpV2, hmA, hmB, hBoolCmp]; simp only [hLtIff]
      · -- leU
        have sa := mkOp32_spec ho.2.1 hBL1 hAL1 (op := .sltu)
        have sb := mkOp32_spec sa.2.1 sa.2.2.1 (Nat.lt_of_lt_of_le ho.2.2.1 sa.1.1) (op := .xor)
        apply hFinish _ _ (sym32ArenaExt_trans sa.1 sb.1) sb.2.1 sb.2.2.1
        rw [sb.2.2.2, evalRvAlu, sa.2.2.2, evalRvAlu, evAL1, evBL1, evalSym32_ext sa.1 mb ps es _ ho.2.2.1,
          evO1, evalBinOpV2, hmA, hmB, hBoolCmp]; simp only [hLeIff]
        by_cases h : lo32 b < lo32 a <;> simp [h]
      · -- gtU
        have sa := mkOp32_spec ho.2.1 hBL1 hAL1 (op := .sltu)
        apply hFinish _ _ sa.1 sa.2.1 sa.2.2.1
        rw [sa.2.2.2, evalRvAlu, evAL1, evBL1, evalBinOpV2, hmA, hmB, hBoolCmp]
        have hGtIff : (b < a) ↔ (lo32 b < lo32 a) := by
          show b.toNat < a.toNat ↔ (lo32 b).toNat < (lo32 a).toNat; rw [hNatA, hNatB]
        simp only [hGtIff]
      · -- geU
        have sa := mkOp32_spec ho.2.1 hAL1 hBL1 (op := .sltu)
        have sb := mkOp32_spec sa.2.1 sa.2.2.1 (Nat.lt_of_lt_of_le ho.2.2.1 sa.1.1) (op := .xor)
        apply hFinish _ _ (sym32ArenaExt_trans sa.1 sb.1) sb.2.1 sb.2.2.1
        rw [sb.2.2.2, evalRvAlu, sa.2.2.2, evalRvAlu, evAL1, evBL1, evalSym32_ext sa.1 mb ps es _ ho.2.2.1,
          evO1, evalBinOpV2, hmA, hmB, hBoolCmp]; simp only [hGeIff]
        by_cases h : lo32 a < lo32 b <;> simp [h]
      · -- ltS
        have sa := sextSym32_spec ho.2.1 opTy hAL1
        have sb := sextSym32_spec sa.2.1 opTy (Nat.lt_of_lt_of_le hBL1 sa.1.1)
        have sc := mkOp32_spec sb.2.1 (Nat.lt_of_lt_of_le sa.2.2.1 sb.1.1) sb.2.2.1 (op := .slt)
        apply hFinish _ _ (sym32ArenaExt_trans sa.1 (sym32ArenaExt_trans sb.1 sc.1)) sc.2.1 sc.2.2.1
        have hSEa := sextSym32_eval_lo32 ho.2.1 opTy h64 hAL1 evAL1
        have hSEb := sextSym32_eval_lo32 sa.2.1 opTy h64 (Nat.lt_of_lt_of_le hBL1 sa.1.1) (by rw [evalSym32_ext sa.1 mb ps es _ hBL1, evBL1])
        rw [sc.2.2.2, evalRvAlu, evalSym32_ext sb.1 mb ps es _ sa.2.2.1, hSEa, hSEb,
          slt32_eq_signedLt_non64 opTy a b h64, evalBinOpV2, hmA, hmB, hBoolCmp]
      · -- leS
        have sa := sextSym32_spec ho.2.1 opTy hAL1
        have sb := sextSym32_spec sa.2.1 opTy (Nat.lt_of_lt_of_le hBL1 sa.1.1)
        have eab := sym32ArenaExt_trans sa.1 sb.1
        have sc := mkOp32_spec sb.2.1 sb.2.2.1 (Nat.lt_of_lt_of_le sa.2.2.1 sb.1.1) (op := .slt)
        have sd := mkOp32_spec sc.2.1 sc.2.2.1 (Nat.lt_of_lt_of_le ho.2.2.1 (sym32ArenaExt_trans eab sc.1).1) (op := .xor)
        apply hFinish _ _ (sym32ArenaExt_trans eab (sym32ArenaExt_trans sc.1 sd.1)) sd.2.1 sd.2.2.1
        have hSEa := sextSym32_eval_lo32 ho.2.1 opTy h64 hAL1 evAL1
        have hSEb := sextSym32_eval_lo32 sa.2.1 opTy h64 (Nat.lt_of_lt_of_le hBL1 sa.1.1) (by rw [evalSym32_ext sa.1 mb ps es _ hBL1, evBL1])
        rw [sd.2.2.2, evalRvAlu, sc.2.2.2, evalRvAlu, evalSym32_ext sb.1 mb ps es _ sa.2.2.1, hSEa, hSEb,
          evalSym32_ext (sym32ArenaExt_trans eab sc.1) mb ps es _ ho.2.2.1, evO1,
          slt32_eq_signedLt_non64 opTy b a h64, evalBinOpV2, hmA, hmB, hBoolCmp]
        cases signedLt opTy b a <;> simp
      · -- gtS
        have sa := sextSym32_spec ho.2.1 opTy hAL1
        have sb := sextSym32_spec sa.2.1 opTy (Nat.lt_of_lt_of_le hBL1 sa.1.1)
        have sc := mkOp32_spec sb.2.1 sb.2.2.1 (Nat.lt_of_lt_of_le sa.2.2.1 sb.1.1) (op := .slt)
        apply hFinish _ _ (sym32ArenaExt_trans sa.1 (sym32ArenaExt_trans sb.1 sc.1)) sc.2.1 sc.2.2.1
        have hSEa := sextSym32_eval_lo32 ho.2.1 opTy h64 hAL1 evAL1
        have hSEb := sextSym32_eval_lo32 sa.2.1 opTy h64 (Nat.lt_of_lt_of_le hBL1 sa.1.1) (by rw [evalSym32_ext sa.1 mb ps es _ hBL1, evBL1])
        rw [sc.2.2.2, evalRvAlu, evalSym32_ext sb.1 mb ps es _ sa.2.2.1, hSEa, hSEb,
          slt32_eq_signedLt_non64 opTy b a h64, evalBinOpV2, hmA, hmB, hBoolCmp]
      · -- geS
        have sa := sextSym32_spec ho.2.1 opTy hAL1
        have sb := sextSym32_spec sa.2.1 opTy (Nat.lt_of_lt_of_le hBL1 sa.1.1)
        have eab := sym32ArenaExt_trans sa.1 sb.1
        have sc := mkOp32_spec sb.2.1 (Nat.lt_of_lt_of_le sa.2.2.1 sb.1.1) sb.2.2.1 (op := .slt)
        have sd := mkOp32_spec sc.2.1 sc.2.2.1 (Nat.lt_of_lt_of_le ho.2.2.1 (sym32ArenaExt_trans eab sc.1).1) (op := .xor)
        apply hFinish _ _ (sym32ArenaExt_trans eab (sym32ArenaExt_trans sc.1 sd.1)) sd.2.1 sd.2.2.1
        have hSEa := sextSym32_eval_lo32 ho.2.1 opTy h64 hAL1 evAL1
        have hSEb := sextSym32_eval_lo32 sa.2.1 opTy h64 (Nat.lt_of_lt_of_le hBL1 sa.1.1) (by rw [evalSym32_ext sa.1 mb ps es _ hBL1, evBL1])
        rw [sd.2.2.2, evalRvAlu, sc.2.2.2, evalRvAlu, evalSym32_ext sb.1 mb ps es _ sa.2.2.1, hSEa, hSEb,
          evalSym32_ext (sym32ArenaExt_trans eab sc.1) mb ps es _ ho.2.2.1, evO1,
          slt32_eq_signedLt_non64 opTy a b h64, evalBinOpV2, hmA, hmB, hBoolCmp]
        cases signedLt opTy a b <;> simp

theorem lowerCastSym_spec {nodes : List Sym32} (hWF : Sym32ArenaWF nodes)
    (op : CastOp) (srcTy dstTy : IntTy) (hValid : castOpValid op srcTy dstTy = true)
    {sLo sHi : Nat} (hSL : sLo < nodes.length) (hSH : sHi < nodes.length)
    {mb : UInt32} {ps : List UInt64} {es : List (UInt32 × UInt32)} {v : UInt64}
    (hm : maskVal srcTy v = v)
    (evSL : evalSym32 nodes mb ps es sLo = lo32 v)
    (evSH : evalSym32 nodes mb ps es sHi = hi32 v) :
    let res := lowerCastSym nodes op srcTy dstTy sLo sHi
    Sym32ArenaExt nodes res.1 ∧ Sym32ArenaWF res.1 ∧ res.2.1 < res.1.length ∧ res.2.2 < res.1.length ∧
    evalSym32 res.1 mb ps es res.2.1 = lo32 (evalCastV2 op srcTy dstTy v) ∧
    evalSym32 res.1 mb ps es res.2.2 = hi32 (evalCastV2 op srcTy dstTy v) := by
  have hz := c32_spec hWF 0
  have hSL0 := Nat.lt_of_lt_of_le hSL hz.1.1
  have hSH0 := Nat.lt_of_lt_of_le hSH hz.1.1
  have evSL0 : evalSym32 (c32 nodes 0).1 mb ps es sLo = lo32 v := by rw [evalSym32_ext hz.1 mb ps es _ hSL, evSL]
  have evSH0 : evalSym32 (c32 nodes 0).1 mb ps es sHi = hi32 v := by rw [evalSym32_ext hz.1 mb ps es _ hSH, evSH]
  have hMask64 : ∀ (t : IntTy) (x : UInt64), t.is64 = true → maskVal t x = x := by
    intro t x ht; cases t <;> simp [IntTy.is64] at ht
    all_goals
      apply u64_ext_lsb; intro k hk
      simp only [maskVal, IntTy.mask, UInt64.toBitVec_and, BitVec.getLsbD_and]
      have : ∀ j < 64, (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD j = true := by decide
      rw [this k hk, Bool.and_true]
  dsimp only [lowerCastSym]
  cases op
  · -- zext
    have hLt : srcTy.bitWidth < dstTy.bitWidth := of_decide_eq_true hValid
    have hSrc32 : srcTy.is64 = false := by
      cases srcTy <;> cases dstTy <;> simp [IntTy.bitWidth] at hLt <;> rfl
    have hMaskWiden : maskVal dstTy v = v := by
      rw [← hm]; apply u64_ext_lsb; intro i hi
      simp only [maskVal, UInt64.toBitVec_and, BitVec.getLsbD_and, Bool.and_assoc]
      congr 1
      cases srcTy <;> cases dstTy <;> simp [IntTy.bitWidth] at hLt
      all_goals
        have h : ∀ k < 64,
            ((0xFF : UInt64).toBitVec.getLsbD k && (0xFFFF : UInt64).toBitVec.getLsbD k) = (0xFF : UInt64).toBitVec.getLsbD k ∧
            ((0xFF : UInt64).toBitVec.getLsbD k && (0xFFFFFFFF : UInt64).toBitVec.getLsbD k) = (0xFF : UInt64).toBitVec.getLsbD k ∧
            ((0xFF : UInt64).toBitVec.getLsbD k && (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k) = (0xFF : UInt64).toBitVec.getLsbD k ∧
            ((0xFFFF : UInt64).toBitVec.getLsbD k && (0xFFFFFFFF : UInt64).toBitVec.getLsbD k) = (0xFFFF : UInt64).toBitVec.getLsbD k ∧
            ((0xFFFF : UInt64).toBitVec.getLsbD k && (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k) = (0xFFFF : UInt64).toBitVec.getLsbD k ∧
            ((0xFFFFFFFF : UInt64).toBitVec.getLsbD k && (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k) = (0xFFFFFFFF : UInt64).toBitVec.getLsbD k := by decide
        rcases h i hi with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [IntTy.mask]; first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
    refine ⟨hz.1, hz.2.1, hSL0, hz.2.2.1, ?_, ?_⟩
    · simp only [evalCastV2, hm, hMaskWiden]; exact evSL0
    · simp only [evalCastV2, hm, hMaskWiden, hz.2.2.2.2, hi32_eq_zero_of_masked_non64 hSrc32 hm]
  · -- sext
    have hLt : srcTy.bitWidth < dstTy.bitWidth := of_decide_eq_true hValid
    have hSrc32 : srcTy.is64 = false := by
      cases srcTy <;> cases dstTy <;> simp [IntTy.bitWidth] at hLt <;> rfl
    have s1 := sextSym32_spec hz.2.1 srcTy hSL0
    have hSE := sextSym32_eval_lo32 hz.2.1 srcTy hSrc32 hSL0 evSL0
    cases hDst64 : dstTy.is64 with
    | true =>
        simp only [↓reduceIte]
        have s2 := c32_spec s1.2.1 31
        have s3 := mkOp32_spec s2.2.1 (Nat.lt_of_lt_of_le s1.2.2.1 s2.1.1) s2.2.2.1 (op := .sra)
        have e13 := sym32ArenaExt_trans s1.1 (sym32ArenaExt_trans s2.1 s3.1)
        refine ⟨sym32ArenaExt_trans hz.1 e13, s3.2.1, Nat.lt_of_lt_of_le s1.2.2.1 (sym32ArenaExt_trans s2.1 s3.1).1, s3.2.2.1, ?_, ?_⟩
        · simp only [evalCastV2, hMask64 dstTy _ hDst64]
          rw [evalSym32_ext (sym32ArenaExt_trans s2.1 s3.1) mb ps es _ s1.2.2.1, hSE]
        · simp only [evalCastV2, hMask64 dstTy _ hDst64]
          rw [s3.2.2.2, evalRvAlu, evalSym32_ext s2.1 mb ps es _ s1.2.2.1, hSE,
            s2.2.2.2.2, hi32_sextToU64_non64 srcTy v hSrc32]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have s2 := maskSym32_spec s1.2.1 dstTy s1.2.2.1
        have e12 := sym32ArenaExt_trans s1.1 s2.1
        refine ⟨sym32ArenaExt_trans hz.1 e12, s2.2.1, s2.2.2.1, Nat.lt_of_lt_of_le hz.2.2.1 e12.1, ?_, ?_⟩
        · simp only [evalCastV2]
          exact maskSym32_eval_lo32 s1.2.1 dstTy hDst64 s1.2.2.1 hSE
        · simp only [evalCastV2, hi32_maskVal_non64 dstTy _ hDst64]
          rw [evalSym32_ext e12 mb ps es _ hz.2.2.1, hz.2.2.2.2]
  · -- trunc
    have hGt : srcTy.bitWidth > dstTy.bitWidth := of_decide_eq_true hValid
    have hDst32 : dstTy.is64 = false := by
      cases srcTy <;> cases dstTy <;> simp [IntTy.bitWidth] at hGt <;> rfl
    have s1 := maskSym32_spec hz.2.1 dstTy hSL0
    refine ⟨sym32ArenaExt_trans hz.1 s1.1, s1.2.1, s1.2.2.1, Nat.lt_of_lt_of_le hz.2.2.1 s1.1.1, ?_, ?_⟩
    · simp only [evalCastV2]
      exact maskSym32_eval_lo32 hz.2.1 dstTy hDst32 hSL0 evSL0
    · simp only [evalCastV2, hi32_maskVal_non64 dstTy _ hDst32]
      rw [evalSym32_ext s1.1 mb ps es _ hz.2.2.1, hz.2.2.2.2]
  · -- bitcast
    have hEqW : srcTy.bitWidth = dstTy.bitWidth := of_decide_eq_true hValid
    have hSameMask : maskVal dstTy v = v := by
      rw [← hm]; unfold maskVal; congr 1
      cases srcTy <;> cases dstTy <;> simp [IntTy.bitWidth] at hEqW <;> rfl
    cases hDst64 : dstTy.is64 with
    | true =>
        simp only [↓reduceIte, evalCastV2, hSameMask]
        exact ⟨hz.1, hz.2.1, hSL0, hSH0, evSL0, evSH0⟩
    | false =>
        have hSrc32 : srcTy.is64 = false := by
          cases srcTy <;> cases dstTy <;> simp [IntTy.bitWidth, IntTy.is64] at hEqW hDst64 <;> rfl
        simp only [Bool.false_eq_true, ↓reduceIte, evalCastV2, hSameMask]
        exact ⟨hz.1, hz.2.1, hSL0, hz.2.2.1, evSL0, by rw [hz.2.2.2.2, hi32_eq_zero_of_masked_non64 hSrc32 hm]⟩

/-! ## 3. Machine-Effect Trace Relation & `lowerIrBlockSym_sim` -/

/-- Exact 32-bit word returned by RV32I `lb`/`lbu`/`lh`/`lhu`/`lw` on `raw` loaded by `memLoadLE`. -/
def rvLoadResult32 (w : MemWidth) (signed : Bool) (raw : UInt64) : UInt32 :=
  match w, signed with
  | .byte, true  => sext8 raw.toUInt8
  | .byte, false => raw.toUInt8.toUInt32
  | .half, true  => sext16 raw.toUInt32
  | .half, false => raw.toUInt32 &&& 0xFFFF
  | _,     _     => raw.toUInt32

/-- Flatten a list of `MiniIR v2` `UInt64` arguments according to parameter types into ILP32 32-bit words. -/
def flattenU64Args (f : FunctionV2) : List Nat → List UInt64 → List UInt32
  | p :: ps, v :: vs =>
      let tail := flattenU64Args f ps vs
      match f.valueTypes[p]? with
      | some ty => if ty.is64 then lo32 v :: hi32 v :: tail else lo32 v :: tail
      | none => tail
  | _, _ => []

/-- Concrete semantics of a sequence of `MachEffect`s starting at effect index `k`,
    with all concrete effect result pairs recorded in `allEffs`, and every nested call bounded
    by peak stack weight `peakBound` under per-function weight `fw`. -/
inductive ExecMachEffects (fw : Nat → Nat) (peakBound : Nat) (m : ModuleV2) (nodes : List Sym32) (mb : UInt32)
    (ps : List UInt64) (allEffs : List (UInt32 × UInt32)) :
    Nat → List MachEffect → List UInt8 → Nat → List UInt8 → Nat → Prop where
  | nil (k : Nat) (mem : List UInt8) (fuel : Nat) :
      ExecMachEffects fw peakBound m nodes mb ps allEffs k [] mem fuel mem fuel
  | load32 (k : Nat) (w : MemWidth) (signed : Bool) (addrSym : Nat) (rest : List MachEffect)
      (mem memFinal : List UInt8) (fuel fuelFinal : Nat) (raw : UInt64) :
      addrSym < nodes.length →
      w ≠ .dword →
      memLoadLE mem (evalSym32 nodes mb ps allEffs addrSym) w = .ok raw →
      allEffs[k]? = some (rvLoadResult32 w signed raw, 0) →
      ExecMachEffects fw peakBound m nodes mb ps allEffs (k + 1) rest mem fuel memFinal fuelFinal →
      ExecMachEffects fw peakBound m nodes mb ps allEffs k (.load32 w signed addrSym :: rest) mem fuel memFinal fuelFinal
  | store32 (k : Nat) (w : MemWidth) (addrSym valSym : Nat) (rest : List MachEffect)
      (mem mem' memFinal : List UInt8) (fuel fuelFinal : Nat) :
      addrSym < nodes.length →
      valSym < nodes.length →
      w ≠ .dword →
      memStoreLE mem (evalSym32 nodes mb ps allEffs addrSym) w (evalSym32 nodes mb ps allEffs valSym).toUInt64 = .ok mem' →
      ExecMachEffects fw peakBound m nodes mb ps allEffs (k + 1) rest mem' fuel memFinal fuelFinal →
      ExecMachEffects fw peakBound m nodes mb ps allEffs k (.store32 w addrSym valSym :: rest) mem fuel memFinal fuelFinal
  | call (k : Nat) (callee : Nat) (argSyms : List Nat) (rest : List MachEffect)
      (cf : FunctionV2) (cb0 : BlockV2) (args64 : List UInt64) (retVal : UInt64)
      (mem mem' memFinal : List UInt8) (fuel fuel' remFuel fuelFinal : Nat) :
      (∀ a ∈ argSyms, a < nodes.length) →
      m.functions[callee]? = some cf →
      cf.blocks[0]? = some cb0 →
      args64.length = cb0.params.length →
      (∀ (j : Nat) (p : Nat) (v : UInt64) (ty : IntTy),
        cb0.params[j]? = some p → args64[j]? = some v → cf.valueTypes[p]? = some ty → maskVal ty v = v) →
      flattenU64Args cf cb0.params args64 = argSyms.map (evalSym32 nodes mb ps allEffs) →
      fuel = fuel' + 1 →
      evalFuncV2 m callee args64 mem (fuel' + 1) = .ok (retVal, mem', remFuel) →
      evalFuncV2Peak fw m callee args64 mem (fuel' + 1) ≤ peakBound →
      maskVal cf.retTy retVal = retVal →
      allEffs[k]? = some (lo32 retVal, hi32 retVal) →
      ExecMachEffects fw peakBound m nodes mb ps allEffs (k + 1) rest mem' (min remFuel fuel') memFinal fuelFinal →
      ExecMachEffects fw peakBound m nodes mb ps allEffs k (.call callee argSyms :: rest) mem fuel memFinal fuelFinal

theorem execMachEffects_ext {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2} {n1 n2 : List Sym32} (hExt : Sym32ArenaExt n1 n2)
    {mb : UInt32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {k : Nat} {effs : List MachEffect} {mem0 mem1 : List UInt8} {f0 f1 : Nat}
    (h : ExecMachEffects fw peakBound m n1 mb ps allEffs k effs mem0 f0 mem1 f1) :
    ExecMachEffects fw peakBound m n2 mb ps allEffs k effs mem0 f0 mem1 f1 := by
  induction h with
  | nil k mem fuel => exact .nil k mem fuel
  | load32 k w signed addrSym rest mem memFinal fuel fuelFinal raw hlt hnd hld heff _ ih =>
      exact .load32 k w signed addrSym rest mem memFinal fuel fuelFinal raw
        (Nat.lt_of_lt_of_le hlt hExt.1) hnd
        (by rw [evalSym32_ext hExt mb ps allEffs _ hlt]; exact hld) heff ih
  | store32 k w addrSym valSym rest mem mem' memFinal fuel fuelFinal ha hv hnd hst _ ih =>
      exact .store32 k w addrSym valSym rest mem mem' memFinal fuel fuelFinal
        (Nat.lt_of_lt_of_le ha hExt.1) (Nat.lt_of_lt_of_le hv hExt.1) hnd
        (by rw [evalSym32_ext hExt mb ps allEffs _ ha, evalSym32_ext hExt mb ps allEffs _ hv]; exact hst) ih
  | call k callee argSyms rest cf cb0 args64 retVal mem mem' memFinal fuel fuel' remFuel fuelFinal
      hargs hcf hcb0 hlen hmask hflat hfq hev hpk hrm heff _ ih =>
      refine .call k callee argSyms rest cf cb0 args64 retVal mem mem' memFinal fuel fuel' remFuel fuelFinal
        (fun a ha => Nat.lt_of_lt_of_le (hargs a ha) hExt.1) hcf hcb0 hlen hmask ?_ hfq hev hpk hrm heff ih
      rw [hflat]
      apply List.map_congr_left
      intro a ha; exact (evalSym32_ext hExt mb ps allEffs a (hargs a ha)).symm

theorem execMachEffects_append {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2} {nodes : List Sym32} {mb : UInt32}
    {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {k : Nat} {e1 e2 : List MachEffect} {mem0 mem1 mem2 : List UInt8} {f0 f1 f2 : Nat}
    (h1 : ExecMachEffects fw peakBound m nodes mb ps allEffs k e1 mem0 f0 mem1 f1)
    (h2 : ExecMachEffects fw peakBound m nodes mb ps allEffs (k + e1.length) e2 mem1 f1 mem2 f2) :
    ExecMachEffects fw peakBound m nodes mb ps allEffs k (e1 ++ e2) mem0 f0 mem2 f2 := by
  induction h1 with
  | nil k mem fuel => simpa using h2
  | load32 k w signed addrSym rest mem memMid fuel fuelMid raw hlt hnd hld heff _ ih =>
      simp only [List.cons_append]
      exact .load32 k w signed addrSym (rest ++ e2) mem mem2 fuel f2 raw hlt hnd hld heff
        (ih (by simpa [Nat.add_assoc, Nat.add_comm 1] using h2))
  | store32 k w addrSym valSym rest mem mem' memMid fuel fuelMid ha hv hnd hst _ ih =>
      simp only [List.cons_append]
      exact .store32 k w addrSym valSym (rest ++ e2) mem mem' mem2 fuel f2 ha hv hnd hst
        (ih (by simpa [Nat.add_assoc, Nat.add_comm 1] using h2))
  | call k callee argSyms rest cf cb0 args64 retVal mem mem' memMid fuel fuel' remFuel fuelMid
      hargs hcf hcb0 hlen hmask hflat hfq hev hpk hrm heff _ ih =>
      simp only [List.cons_append]
      exact .call k callee argSyms (rest ++ e2) cf cb0 args64 retVal mem mem' mem2 fuel fuel' remFuel f2
        hargs hcf hcb0 hlen hmask hflat hfq hev hpk hrm heff
        (ih (by simpa [Nat.add_assoc, Nat.add_comm 1] using h2))

/-- Concrete semantics of a sequence of `MachEffect`s that encounters a trapped nested call at
    some point along the sequence (every preceding effect succeeds). -/
inductive ExecMachEffectsTrap (fw : Nat → Nat) (peakBound : Nat) (m : ModuleV2) (nodes : List Sym32) (mb : UInt32)
    (ps : List UInt64) (allEffs : List (UInt32 × UInt32)) :
    Nat → List MachEffect → List UInt8 → Nat → Prop where
  | load32 (k : Nat) (w : MemWidth) (signed : Bool) (addrSym : Nat) (rest : List MachEffect)
      (mem : List UInt8) (fuel : Nat) (raw : UInt64) :
      addrSym < nodes.length →
      w ≠ .dword →
      memLoadLE mem (evalSym32 nodes mb ps allEffs addrSym) w = .ok raw →
      allEffs[k]? = some (rvLoadResult32 w signed raw, 0) →
      ExecMachEffectsTrap fw peakBound m nodes mb ps allEffs (k + 1) rest mem fuel →
      ExecMachEffectsTrap fw peakBound m nodes mb ps allEffs k (.load32 w signed addrSym :: rest) mem fuel
  | store32 (k : Nat) (w : MemWidth) (addrSym valSym : Nat) (rest : List MachEffect)
      (mem mem' : List UInt8) (fuel : Nat) :
      addrSym < nodes.length →
      valSym < nodes.length →
      w ≠ .dword →
      memStoreLE mem (evalSym32 nodes mb ps allEffs addrSym) w (evalSym32 nodes mb ps allEffs valSym).toUInt64 = .ok mem' →
      ExecMachEffectsTrap fw peakBound m nodes mb ps allEffs (k + 1) rest mem' fuel →
      ExecMachEffectsTrap fw peakBound m nodes mb ps allEffs k (.store32 w addrSym valSym :: rest) mem fuel
  | callOk (k : Nat) (callee : Nat) (argSyms : List Nat) (rest : List MachEffect)
      (cf : FunctionV2) (cb0 : BlockV2) (args64 : List UInt64) (retVal : UInt64)
      (mem mem' : List UInt8) (fuel fuel' remFuel : Nat) :
      (∀ a ∈ argSyms, a < nodes.length) →
      m.functions[callee]? = some cf →
      cf.blocks[0]? = some cb0 →
      args64.length = cb0.params.length →
      (∀ (j : Nat) (p : Nat) (v : UInt64) (ty : IntTy),
        cb0.params[j]? = some p → args64[j]? = some v → cf.valueTypes[p]? = some ty → maskVal ty v = v) →
      flattenU64Args cf cb0.params args64 = argSyms.map (evalSym32 nodes mb ps allEffs) →
      fuel = fuel' + 1 →
      evalFuncV2 m callee args64 mem (fuel' + 1) = .ok (retVal, mem', remFuel) →
      evalFuncV2Peak fw m callee args64 mem (fuel' + 1) ≤ peakBound →
      maskVal cf.retTy retVal = retVal →
      allEffs[k]? = some (lo32 retVal, hi32 retVal) →
      ExecMachEffectsTrap fw peakBound m nodes mb ps allEffs (k + 1) rest mem' (min remFuel fuel') →
      ExecMachEffectsTrap fw peakBound m nodes mb ps allEffs k (.call callee argSyms :: rest) mem fuel
  | callTrap (k : Nat) (callee : Nat) (argSyms : List Nat) (rest : List MachEffect)
      (cf : FunctionV2) (cb0 : BlockV2) (args64 : List UInt64)
      (mem : List UInt8) (fuel fuel' : Nat) :
      (∀ a ∈ argSyms, a < nodes.length) →
      m.functions[callee]? = some cf →
      cf.blocks[0]? = some cb0 →
      args64.length = cb0.params.length →
      (∀ (j : Nat) (p : Nat) (v : UInt64) (ty : IntTy),
        cb0.params[j]? = some p → args64[j]? = some v → cf.valueTypes[p]? = some ty → maskVal ty v = v) →
      flattenU64Args cf cb0.params args64 = argSyms.map (evalSym32 nodes mb ps allEffs) →
      fuel = fuel' + 1 →
      evalFuncV2 m callee args64 mem (fuel' + 1) = .error .trapped →
      evalFuncV2Peak fw m callee args64 mem (fuel' + 1) ≤ peakBound →
      ExecMachEffectsTrap fw peakBound m nodes mb ps allEffs k (.call callee argSyms :: rest) mem fuel

theorem execMachEffectsTrap_ext {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2} {n1 n2 : List Sym32} (hExt : Sym32ArenaExt n1 n2)
    {mb : UInt32} {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {k : Nat} {effs : List MachEffect} {mem0 : List UInt8} {f0 : Nat}
    (h : ExecMachEffectsTrap fw peakBound m n1 mb ps allEffs k effs mem0 f0) :
    ExecMachEffectsTrap fw peakBound m n2 mb ps allEffs k effs mem0 f0 := by
  induction h with
  | load32 k w signed addrSym rest mem fuel raw hlt hnd hld heff _ ih =>
      exact .load32 k w signed addrSym rest mem fuel raw
        (Nat.lt_of_lt_of_le hlt hExt.1) hnd
        (by rw [evalSym32_ext hExt mb ps allEffs _ hlt]; exact hld) heff ih
  | store32 k w addrSym valSym rest mem mem' fuel ha hv hnd hst _ ih =>
      exact .store32 k w addrSym valSym rest mem mem' fuel
        (Nat.lt_of_lt_of_le ha hExt.1) (Nat.lt_of_lt_of_le hv hExt.1) hnd
        (by rw [evalSym32_ext hExt mb ps allEffs _ ha, evalSym32_ext hExt mb ps allEffs _ hv]; exact hst) ih
  | callOk k callee argSyms rest cf cb0 args64 retVal mem mem' fuel fuel' remFuel
      hargs hcf hcb0 hlen hmask hflat hfq hev hpk hrm heff _ ih =>
      refine .callOk k callee argSyms rest cf cb0 args64 retVal mem mem' fuel fuel' remFuel
        (fun a ha => Nat.lt_of_lt_of_le (hargs a ha) hExt.1) hcf hcb0 hlen hmask ?_ hfq hev hpk hrm heff ih
      rw [hflat]
      apply List.map_congr_left
      intro a ha; exact (evalSym32_ext hExt mb ps allEffs a (hargs a ha)).symm
  | callTrap k callee argSyms rest cf cb0 args64 mem fuel fuel'
      hargs hcf hcb0 hlen hmask hflat hfq hev hpk =>
      refine .callTrap k callee argSyms rest cf cb0 args64 mem fuel fuel'
        (fun a ha => Nat.lt_of_lt_of_le (hargs a ha) hExt.1) hcf hcb0 hlen hmask ?_ hfq hev hpk
      rw [hflat]
      apply List.map_congr_left
      intro a ha; exact (evalSym32_ext hExt mb ps allEffs a (hargs a ha)).symm

theorem execMachEffectsTrap_prepend_ok {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2} {nodes : List Sym32} {mb : UInt32}
    {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {k : Nat} {e1 e2 : List MachEffect} {mem0 mem1 : List UInt8} {f0 f1 : Nat}
    (h1 : ExecMachEffects fw peakBound m nodes mb ps allEffs k e1 mem0 f0 mem1 f1)
    (h2 : ExecMachEffectsTrap fw peakBound m nodes mb ps allEffs (k + e1.length) e2 mem1 f1) :
    ExecMachEffectsTrap fw peakBound m nodes mb ps allEffs k (e1 ++ e2) mem0 f0 := by
  induction h1 with
  | nil k mem fuel => simpa using h2
  | load32 k w signed addrSym rest mem memMid fuel fuelMid raw hlt hnd hld heff _ ih =>
      simp only [List.cons_append]
      exact .load32 k w signed addrSym (rest ++ e2) mem fuel raw hlt hnd hld heff
        (ih (by simpa [Nat.add_assoc, Nat.add_comm 1] using h2))
  | store32 k w addrSym valSym rest mem mem' memMid fuel fuelMid ha hv hnd hst _ ih =>
      simp only [List.cons_append]
      exact .store32 k w addrSym valSym (rest ++ e2) mem mem' fuel ha hv hnd hst
        (ih (by simpa [Nat.add_assoc, Nat.add_comm 1] using h2))
  | call k callee argSyms rest cf cb0 args64 retVal mem mem' memMid fuel fuel' remFuel fuelMid
      hargs hcf hcb0 hlen hmask hflat hfq hev hpk hrm heff _ ih =>
      simp only [List.cons_append]
      exact .callOk k callee argSyms (rest ++ e2) cf cb0 args64 retVal mem mem' fuel fuel' remFuel
        hargs hcf hcb0 hlen hmask hflat hfq hev hpk hrm heff
        (ih (by simpa [Nat.add_assoc, Nat.add_comm 1] using h2))

theorem execMachEffectsTrap_append_tail {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2} {nodes : List Sym32} {mb : UInt32}
    {ps : List UInt64} {allEffs : List (UInt32 × UInt32)}
    {k : Nat} {e1 e2 : List MachEffect} {mem0 : List UInt8} {f0 : Nat}
    (h1 : ExecMachEffectsTrap fw peakBound m nodes mb ps allEffs k e1 mem0 f0) :
    ExecMachEffectsTrap fw peakBound m nodes mb ps allEffs k (e1 ++ e2) mem0 f0 := by
  induction h1 with
  | load32 k w signed addrSym rest mem fuel raw hlt hnd hld heff _ ih =>
      exact .load32 k w signed addrSym (rest ++ e2) mem fuel raw hlt hnd hld heff ih
  | store32 k w addrSym valSym rest mem mem' fuel ha hv hnd hst _ ih =>
      exact .store32 k w addrSym valSym (rest ++ e2) mem mem' fuel ha hv hnd hst ih
  | callOk k callee argSyms rest cf cb0 args64 retVal mem mem' fuel fuel' remFuel
      hargs hcf hcb0 hlen hmask hflat hfq hev hpk hrm heff _ ih =>
      exact .callOk k callee argSyms (rest ++ e2) cf cb0 args64 retVal mem mem' fuel fuel' remFuel
        hargs hcf hcb0 hlen hmask hflat hfq hev hpk hrm heff ih
  | callTrap k callee argSyms rest cf cb0 args64 mem fuel fuel'
      hargs hcf hcb0 hlen hmask hflat hfq hev hpk =>
      exact .callTrap k callee argSyms (rest ++ e2) cf cb0 args64 mem fuel fuel'
        hargs hcf hcb0 hlen hmask hflat hfq hev hpk

theorem execMachEffects_effs_ext {nodes : List Sym32} {mb : UInt32}
    {ps : List UInt64} {effs1 effs2 : List (UInt32 × UInt32)}
    (hExtE : effs1.length ≤ effs2.length ∧ ∀ (j : Nat), j < effs1.length → effs2[j]? = effs1[j]?)
    (hBound : ∀ (id idx : Nat), id < nodes.length →
      (nodes[id]? = some (.effLo idx) ∨ nodes[id]? = some (.effHi idx)) → idx < effs1.length) :
    ∀ id < nodes.length, evalSym32 nodes mb ps effs2 id = evalSym32 nodes mb ps effs1 id := by
  intro id
  induction id using Nat.strongRecOn with
  | ind id ih =>
      intro hlt
      rw [evalSym32, evalSym32]
      cases hn : nodes[id]? with
      | none => rfl
      | some nd =>
          cases nd with
          | effLo idx =>
              have hidx := hBound id idx hlt (Or.inl hn)
              simp only [List.getD, hExtE.2 idx hidx]
          | effHi idx =>
              have hidx := hBound id idx hlt (Or.inr hn)
              simp only [List.getD, hExtE.2 idx hidx]
          | op op l r =>
              simp only
              split
              · rename_i hlr
                rw [ih l hlr.1 (Nat.lt_trans hlr.1 hlt), ih r hlr.2 (Nat.lt_trans hlr.2 hlt)]
              · rfl
          | _ => rfl

/-! ### Memory Load/Store Width Lemmas (1/2/4/8-byte LE) -/

private theorem memLoadLE_go_byte (mem : List UInt8) (a : Nat) :
    memLoadLE.go mem 1 a 0 0 = (mem.getD a 0).toUInt64 := by
  unfold memLoadLE.go; simp only [show (0 : Nat) < 1 by omega, ↓reduceIte, Nat.add_zero]
  unfold memLoadLE.go; simp only [show ¬((1 : Nat) < 1) by omega, ↓reduceIte]
  apply u64_ext_lsb; intro i hi
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, u64_shiftLeft_bit _ _ i hi]
  have h0 : (0 : UInt64).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
  rw [h0]; simp

private theorem memLoadLE_go_half (mem : List UInt8) (a : Nat) :
    memLoadLE.go mem 2 a 0 0 =
      (mem.getD a 0).toUInt64 ||| ((mem.getD (a + 1) 0).toUInt64 <<< 8) := by
  unfold memLoadLE.go; simp only [show (0 : Nat) < 2 by omega, ↓reduceIte, Nat.add_zero]
  unfold memLoadLE.go; simp only [show (1 : Nat) < 2 by omega, ↓reduceIte]
  unfold memLoadLE.go; simp only [show ¬((2 : Nat) < 2) by omega, ↓reduceIte]
  have h0s : ((mem.getD a 0).toUInt64 <<< UInt64.ofNat 0) = (mem.getD a 0).toUInt64 := by
    apply u64_ext_lsb; intro i hi; rw [u64_shiftLeft_bit _ _ i hi]; simp
  simp only [Nat.zero_mul, h0s, UInt64.zero_or]; rfl

private theorem memLoadLE_go_word (mem : List UInt8) (a : Nat) :
    memLoadLE.go mem 4 a 0 0 =
      (mem.getD a 0).toUInt64 |||
      ((mem.getD (a + 1) 0).toUInt64 <<< 8) |||
      ((mem.getD (a + 2) 0).toUInt64 <<< 16) |||
      ((mem.getD (a + 3) 0).toUInt64 <<< 24) := by
  unfold memLoadLE.go; simp only [show (0 : Nat) < 4 by omega, ↓reduceIte, Nat.add_zero]
  unfold memLoadLE.go; simp only [show (1 : Nat) < 4 by omega, ↓reduceIte]
  unfold memLoadLE.go; simp only [show (2 : Nat) < 4 by omega, ↓reduceIte]
  unfold memLoadLE.go; simp only [show (3 : Nat) < 4 by omega, ↓reduceIte]
  unfold memLoadLE.go; simp only [show ¬((4 : Nat) < 4) by omega, ↓reduceIte]
  have h0s : ((mem.getD a 0).toUInt64 <<< UInt64.ofNat 0) = (mem.getD a 0).toUInt64 := by
    apply u64_ext_lsb; intro i hi; rw [u64_shiftLeft_bit _ _ i hi]; simp
  simp only [Nat.zero_mul, h0s, UInt64.zero_or]; rfl

private theorem memLoadLE_go_dword (mem : List UInt8) (a : Nat) :
    lo32 (memLoadLE.go mem 8 a 0 0) = lo32 (memLoadLE.go mem 4 a 0 0) ∧
    hi32 (memLoadLE.go mem 8 a 0 0) = lo32 (memLoadLE.go mem 4 (a + 4) 0 0) := by
  have hUnf : memLoadLE.go mem 8 a 0 0 =
      memLoadLE.go mem 4 a 0 0 ||| (memLoadLE.go mem 4 (a + 4) 0 0 <<< 32) := by
    rw [memLoadLE_go_word mem a, memLoadLE_go_word mem (a + 4)]
    unfold memLoadLE.go; simp only [show (0 : Nat) < 8 by omega, ↓reduceIte, Nat.add_zero]
    unfold memLoadLE.go; simp only [show (1 : Nat) < 8 by omega, ↓reduceIte]
    unfold memLoadLE.go; simp only [show (2 : Nat) < 8 by omega, ↓reduceIte]
    unfold memLoadLE.go; simp only [show (3 : Nat) < 8 by omega, ↓reduceIte]
    unfold memLoadLE.go; simp only [show (4 : Nat) < 8 by omega, ↓reduceIte]
    unfold memLoadLE.go; simp only [show (5 : Nat) < 8 by omega, ↓reduceIte]
    unfold memLoadLE.go; simp only [show (6 : Nat) < 8 by omega, ↓reduceIte]
    unfold memLoadLE.go; simp only [show (7 : Nat) < 8 by omega, ↓reduceIte]
    unfold memLoadLE.go; simp only [show ¬((8 : Nat) < 8) by omega, ↓reduceIte]
    apply u64_ext_lsb; intro i hi
    simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, u64_shiftLeft_bit _ _ i hi]
    have h0 : (0 : UInt64).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
    rw [h0]
    have hs0 : (UInt64.ofNat (0 * 8)).toNat % 64 = 0 := rfl
    have hs8 : (UInt64.ofNat (1 * 8)).toNat % 64 = 8 := rfl
    have hs16 : (UInt64.ofNat (2 * 8)).toNat % 64 = 16 := rfl
    have hs24 : (UInt64.ofNat (3 * 8)).toNat % 64 = 24 := rfl
    have hs32 : (UInt64.ofNat (4 * 8)).toNat % 64 = 32 := rfl
    have hs40 : (UInt64.ofNat (5 * 8)).toNat % 64 = 40 := rfl
    have hs48 : (UInt64.ofNat (6 * 8)).toNat % 64 = 48 := rfl
    have hs56 : (UInt64.ofNat (7 * 8)).toNat % 64 = 56 := rfl
    have hs8' : (8 : UInt64).toNat % 64 = 8 := rfl
    have hs16' : (16 : UInt64).toNat % 64 = 16 := rfl
    have hs24' : (24 : UInt64).toNat % 64 = 24 := rfl
    have hs32' : (32 : UInt64).toNat % 64 = 32 := rfl
    rw [hs0, hs8, hs16, hs24, hs32, hs40, hs48, hs56, hs8', hs16', hs24', hs32']
    have ha41 : a + 4 + 1 = a + 5 := by omega
    have ha42 : a + 4 + 2 = a + 6 := by omega
    have ha43 : a + 4 + 3 = a + 7 := by omega
    rw [ha41, ha42, ha43]
    by_cases h32 : 32 ≤ i
    · simp only [h32, ↓reduceIte,
        u64_shiftLeft_bit _ _ (i - 32) (by omega), hs8', hs16', hs24']
      have hge8 : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toUInt64.toBitVec.getLsbD k = false := by
        intro b k hk
        show (b.toBitVec.setWidth 64).getLsbD k = false
        rw [BitVec.getLsbD_setWidth]; by_cases h64 : k < 64
        · simp only [h64, decide_true, Bool.true_and]; exact BitVec.getLsbD_of_ge b.toBitVec k hk
        · simp [h64]
      simp only [show (0 : Nat) ≤ i by omega, show (8 : Nat) ≤ i by omega, show (16 : Nat) ≤ i by omega,
        show (24 : Nat) ≤ i by omega, ↓reduceIte, Nat.sub_zero,
        hge8 _ i (by omega), hge8 _ (i - 8) (by omega), hge8 _ (i - 16) (by omega), hge8 _ (i - 24) (by omega),
        Bool.false_or, Bool.or_false]
      by_cases h40 : 40 ≤ i
      · by_cases h48 : 48 ≤ i
        · by_cases h56 : 56 ≤ i
          · simp [h40, h48, h56, show 8 ≤ i - 32 by omega, show 16 ≤ i - 32 by omega, show 24 ≤ i - 32 by omega,
              show i - 32 - 8 = i - 40 by omega, show i - 32 - 16 = i - 48 by omega, show i - 32 - 24 = i - 56 by omega]
          · simp [h40, h48, h56, show 8 ≤ i - 32 by omega, show 16 ≤ i - 32 by omega, show ¬(24 ≤ i - 32) by omega,
              show i - 32 - 8 = i - 40 by omega, show i - 32 - 16 = i - 48 by omega]
        · simp [h40, h48, show ¬(56 ≤ i) by omega, show 8 ≤ i - 32 by omega, show ¬(16 ≤ i - 32) by omega, show ¬(24 ≤ i - 32) by omega,
            show i - 32 - 8 = i - 40 by omega]
      · simp [h40, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega, show ¬(8 ≤ i - 32) by omega,
          show ¬(16 ≤ i - 32) by omega, show ¬(24 ≤ i - 32) by omega]
    · simp only [h32, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega,
        show (0 : Nat) ≤ i by omega, ↓reduceIte, Nat.sub_zero, Bool.false_or, Bool.or_false]
  rw [hUnf]
  have hWordHi0 : hi32 (memLoadLE.go mem 4 a 0 0) = 0 := by
    rw [memLoadLE_go_word]
    have hge8 : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toUInt64.toBitVec.getLsbD k = false := by
      intro b k hk
      show (b.toBitVec.setWidth 64).getLsbD k = false
      rw [BitVec.getLsbD_setWidth]; by_cases h64 : k < 64
      · simp only [h64, decide_true, Bool.true_and]; exact BitVec.getLsbD_of_ge b.toBitVec k hk
      · simp [h64]
    apply u32_ext_lsb; intro i hi
    rw [hi32_bit _ i hi]
    simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, u64_shiftLeft_bit _ _ (i + 32) (by omega)]
    have hs8' : (8 : UInt64).toNat % 64 = 8 := rfl
    have hs16' : (16 : UInt64).toNat % 64 = 16 := rfl
    have hs24' : (24 : UInt64).toNat % 64 = 24 := rfl
    rw [hs8', hs16', hs24']
    simp only [show 8 ≤ i + 32 by omega, show 16 ≤ i + 32 by omega, show 24 ≤ i + 32 by omega, ↓reduceIte,
      hge8 _ (i + 32) (by omega), hge8 _ (i + 32 - 8) (by omega), hge8 _ (i + 32 - 16) (by omega), hge8 _ (i + 32 - 24) (by omega)]
    exact BitVec.getLsbD_zero.symm
  constructor
  · apply u32_ext_lsb; intro i hi
    rw [lo32_bit _ i hi, UInt64.toBitVec_or, BitVec.getLsbD_or, u64_shiftLeft_bit _ _ i (by omega)]
    have hs32 : (32 : UInt64).toNat % 64 = 32 := rfl
    rw [hs32]; simp only [show ¬(32 ≤ i) by omega, ↓reduceIte, Bool.or_false]; exact (lo32_bit _ i hi).symm
  · apply u32_ext_lsb; intro i hi
    rw [hi32_bit _ i hi, UInt64.toBitVec_or, BitVec.getLsbD_or, u64_shiftLeft_bit _ _ (i + 32) (by omega)]
    have hs32 : (32 : UInt64).toNat % 64 = 32 := rfl
    rw [hs32]; simp only [show 32 ≤ i + 32 by omega, ↓reduceIte, show i + 32 - 32 = i by omega]
    rw [← hi32_bit _ i hi, hWordHi0]
    have h0 : (0 : UInt32).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
    rw [h0, Bool.false_or, lo32_bit _ i hi]

theorem memLoadLE_dword_split {mem : List UInt8} {addr : UInt32} {raw : UInt64}
    (hMemLen : mem.length ≤ 4294967296)
    (h : memLoadLE mem addr .dword = .ok raw) :
    ∃ rawLo rawHi,
      memLoadLE mem addr .word = .ok rawLo ∧
      memLoadLE mem (addr + 4) .word = .ok rawHi ∧
      lo32 raw = lo32 rawLo ∧ hi32 raw = lo32 rawHi := by
  unfold memLoadLE at h; dsimp only at h; simp only [MemWidth.bytes] at h
  have hAlign : (addr.toNat % 8 != 0) = false := by
    cases h1 : (addr.toNat % 8 != 0) with | true => simp [h1] at h | false => rfl
  simp only [hAlign, Bool.false_eq_true, ↓reduceIte] at h
  have hB1 : ¬(8 > mem.length) := by intro hc; simp [hc] at h
  have hB2 : ¬(addr.toNat > mem.length - 8) := by intro hc; simp [hc] at h
  simp [hB1, hB2] at h
  cases h
  have ha8 : addr.toNat % 8 = 0 := by
    simp only [bne_eq_false_iff_eq] at hAlign; exact hAlign
  have hBounds : 8 ≤ mem.length ∧ addr.toNat ≤ mem.length - 8 := by omega
  have hAdd4 : (addr + 4).toNat = addr.toNat + 4 := by
    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
    have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
    rw [h4, h232]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨memLoadLE.go mem 4 addr.toNat 0 0, memLoadLE.go mem 4 (addr.toNat + 4) 0 0, ?_, ?_, memLoadLE_go_dword mem addr.toNat⟩
  · unfold memLoadLE; dsimp only; simp only [MemWidth.bytes]
    simp [show addr.toNat % 4 = 0 by omega, show ¬(4 > mem.length) by omega, show ¬(addr.toNat > mem.length - 4) by omega]
  · unfold memLoadLE; dsimp only; simp only [MemWidth.bytes, hAdd4]
    simp [show (addr.toNat + 4) % 4 = 0 by omega, show ¬(4 > mem.length) by omega, show ¬(addr.toNat + 4 > mem.length - 4) by omega]

theorem memStoreLE_dword_split {mem mem' : List UInt8} {addr : UInt32} {val : UInt64}
    (hMemLen : mem.length ≤ 4294967296)
    (h : memStoreLE mem addr .dword val = .ok mem') :
    ∃ memMid,
      memStoreLE mem addr .word (lo32 val).toUInt64 = .ok memMid ∧
      memStoreLE memMid (addr + 4) .word (hi32 val).toUInt64 = .ok mem' := by
  unfold memStoreLE at h; dsimp only at h; simp only [MemWidth.bytes] at h
  have hAlign : (addr.toNat % 8 != 0) = false := by
    cases h1 : (addr.toNat % 8 != 0) with | true => simp [h1] at h | false => rfl
  simp only [hAlign, Bool.false_eq_true, ↓reduceIte] at h
  have hB1 : ¬(8 > mem.length) := by intro hc; simp [hc] at h
  have hB2 : ¬(addr.toNat > mem.length - 8) := by intro hc; simp [hc] at h
  simp [hB1, hB2] at h
  cases h
  have ha8 : addr.toNat % 8 = 0 := by
    simp only [bne_eq_false_iff_eq] at hAlign; exact hAlign
  have hBounds : 8 ≤ mem.length ∧ addr.toNat ≤ mem.length - 8 := by omega
  have hAdd4 : (addr + 4).toNat = addr.toNat + 4 := by
    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
    have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
    rw [h4, h232]; exact Nat.mod_eq_of_lt (by omega)
  have hByteLo : ∀ k < 4, (((lo32 val).toUInt64 >>> UInt64.ofNat (k * 8)) &&& 0xFF).toUInt8 =
      ((val >>> UInt64.ofNat (k * 8)) &&& 0xFF).toUInt8 := by
    intro k hk
    apply UInt8.eq_of_toBitVec_eq; ext i hi
    have hlsb : ∀ u : UInt64, u.toUInt8.toBitVec[i] = u.toBitVec.getLsbD i := by
      intro u; change (u.toBitVec.setWidth 8).getLsbD i = _; simp [hi]
    rw [hlsb, hlsb, UInt64.toBitVec_and, UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and,
      u64_shiftRight_bit, u64_shiftRight_bit]
    congr 1
    have hkm : (UInt64.ofNat (k * 8)).toNat % 64 = k * 8 := by
      change ((k * 8) % 2 ^ 64) % 64 = k * 8; omega
    rw [hkm]
    have hlt32 : i + k * 8 < 32 := by omega
    have hlo : (lo32 val).toUInt64.toBitVec.getLsbD (i + k * 8) = (lo32 val).toBitVec.getLsbD (i + k * 8) := by
      show ((lo32 val).toBitVec.setWidth 64).getLsbD (i + k * 8) = _
      rw [BitVec.getLsbD_setWidth]; simp [show i + k * 8 < 64 by omega]
    rw [hlo, lo32_bit val _ hlt32]
  have hByteHi : ∀ k < 4, (((hi32 val).toUInt64 >>> UInt64.ofNat (k * 8)) &&& 0xFF).toUInt8 =
      ((val >>> UInt64.ofNat ((k + 4) * 8)) &&& 0xFF).toUInt8 := by
    intro k hk
    apply UInt8.eq_of_toBitVec_eq; ext i hi
    have hlsb : ∀ u : UInt64, u.toUInt8.toBitVec[i] = u.toBitVec.getLsbD i := by
      intro u; change (u.toBitVec.setWidth 8).getLsbD i = _; simp [hi]
    rw [hlsb, hlsb, UInt64.toBitVec_and, UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and,
      u64_shiftRight_bit, u64_shiftRight_bit]
    congr 1
    have hkm1 : (UInt64.ofNat (k * 8)).toNat % 64 = k * 8 := by
      change ((k * 8) % 2 ^ 64) % 64 = k * 8; omega
    have hkm2 : (UInt64.ofNat ((k + 4) * 8)).toNat % 64 = (k + 4) * 8 := by
      change (((k + 4) * 8) % 2 ^ 64) % 64 = (k + 4) * 8; omega
    rw [hkm1, hkm2]
    have hhi : (hi32 val).toUInt64.toBitVec.getLsbD (i + k * 8) = (hi32 val).toBitVec.getLsbD (i + k * 8) := by
      show ((hi32 val).toBitVec.setWidth 64).getLsbD (i + k * 8) = _
      rw [BitVec.getLsbD_setWidth]; simp [show i + k * 8 < 64 by omega]
    rw [hhi, hi32_bit val _ (by omega)]; congr 1; omega
  let memMid := memStoreLE.go (lo32 val).toUInt64 4 addr.toNat 0 mem
  have hLenMid : memMid.length = mem.length := by
    dsimp only [memMid]
    unfold memStoreLE.go; simp only [show (0 : Nat) < 4 by omega, ↓reduceIte]
    unfold memStoreLE.go; simp only [show (1 : Nat) < 4 by omega, ↓reduceIte]
    unfold memStoreLE.go; simp only [show (2 : Nat) < 4 by omega, ↓reduceIte]
    unfold memStoreLE.go; simp only [show (3 : Nat) < 4 by omega, ↓reduceIte]
    unfold memStoreLE.go; simp only [show ¬((4 : Nat) < 4) by omega, ↓reduceIte, List.length_set]
  refine ⟨memMid, ?_, ?_⟩
  · unfold memStoreLE; dsimp only; simp only [MemWidth.bytes]
    simp [show addr.toNat % 4 = 0 by omega, show ¬(4 > mem.length) by omega, show ¬(addr.toNat > mem.length - 4) by omega]
    rfl
  · unfold memStoreLE; dsimp only; simp only [MemWidth.bytes, hAdd4, hLenMid]
    simp [show (addr.toNat + 4) % 4 = 0 by omega, show ¬(4 > mem.length) by omega, show ¬(addr.toNat + 4 > mem.length - 4) by omega]
    have ha1 : (0 : Nat) + 1 = 1 := rfl
    have ha2 : (1 : Nat) + 1 = 2 := rfl
    have ha3 : (2 : Nat) + 1 = 3 := rfl
    have ha4 : (3 : Nat) + 1 = 4 := rfl
    have ha5 : (4 : Nat) + 1 = 5 := rfl
    have ha6 : (5 : Nat) + 1 = 6 := rfl
    have ha7 : (6 : Nat) + 1 = 7 := rfl
    have ha8' : (7 : Nat) + 1 = 8 := rfl
    unfold memStoreLE.go; simp only [show (0 : Nat) < 4 by omega, show (0 : Nat) < 8 by omega, ↓reduceIte, ha1]
    unfold memStoreLE.go; simp only [show (1 : Nat) < 4 by omega, show (1 : Nat) < 8 by omega, ↓reduceIte, ha2]
    unfold memStoreLE.go; simp only [show (2 : Nat) < 4 by omega, show (2 : Nat) < 8 by omega, ↓reduceIte, ha3]
    unfold memStoreLE.go; simp only [show (3 : Nat) < 4 by omega, show (3 : Nat) < 8 by omega, ↓reduceIte, ha4]
    unfold memStoreLE.go; simp only [show ¬((4 : Nat) < 4) by omega, show (4 : Nat) < 8 by omega, ↓reduceIte, ha5]
    unfold memStoreLE.go; simp only [show (5 : Nat) < 8 by omega, ↓reduceIte, ha6]
    unfold memStoreLE.go; simp only [show (6 : Nat) < 8 by omega, ↓reduceIte, ha7]
    unfold memStoreLE.go; simp only [show (7 : Nat) < 8 by omega, ↓reduceIte, ha8']
    unfold memStoreLE.go; simp only [show ¬((8 : Nat) < 8) by omega, ↓reduceIte]
    have hMidUnf : memMid =
        (((mem.set (addr.toNat + 0) (((lo32 val).toUInt64 >>> UInt64.ofNat (0 * 8)) &&& 0xFF).toUInt8).set
          (addr.toNat + 1) (((lo32 val).toUInt64 >>> UInt64.ofNat (1 * 8)) &&& 0xFF).toUInt8).set
          (addr.toNat + 2) (((lo32 val).toUInt64 >>> UInt64.ofNat (2 * 8)) &&& 0xFF).toUInt8).set
          (addr.toNat + 3) (((lo32 val).toUInt64 >>> UInt64.ofNat (3 * 8)) &&& 0xFF).toUInt8 := by
      dsimp only [memMid]
      unfold memStoreLE.go; simp only [show (0 : Nat) < 4 by omega, ↓reduceIte, ha1]
      unfold memStoreLE.go; simp only [show (1 : Nat) < 4 by omega, ↓reduceIte, ha2]
      unfold memStoreLE.go; simp only [show (2 : Nat) < 4 by omega, ↓reduceIte, ha3]
      unfold memStoreLE.go; simp only [show (3 : Nat) < 4 by omega, ↓reduceIte, ha4]
      unfold memStoreLE.go; simp only [show ¬((4 : Nat) < 4) by omega, ↓reduceIte]
    rw [hMidUnf, hByteLo 0 (by omega), hByteLo 1 (by omega), hByteLo 2 (by omega), hByteLo 3 (by omega),
      hByteHi 0 (by omega), hByteHi 1 (by omega), hByteHi 2 (by omega), hByteHi 3 (by omega)]

theorem memStoreLE_length {mem mem' : List UInt8} {addr : UInt32} {w : MemWidth} {val : UInt64}
    (h : memStoreLE mem addr w val = .ok mem') : mem'.length = mem.length := by
  have hGo : ∀ n a i cur, (memStoreLE.go val n a i cur).length = cur.length := by
    intro n a i
    induction hrem : n - i generalizing i with
    | zero =>
        intro cur; unfold memStoreLE.go; simp [show ¬(i < n) by omega]
    | succ k ih =>
        intro cur; unfold memStoreLE.go; simp only [show i < n by omega, ↓reduceIte]
        rw [ih (i + 1) (by omega), List.length_set]
  unfold memStoreLE at h; dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact hGo _ _ 0 mem

theorem memLoadLE_raw_masked {mem : List UInt8} {addr : UInt32} {w : MemWidth} {raw : UInt64}
    (h : memLoadLE mem addr w = .ok raw) :
    maskVal w.asIntTy raw = raw := by
  unfold memLoadLE at h; dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      have hge8 : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toUInt64.toBitVec.getLsbD k = false := by
        intro b k hk
        show (b.toBitVec.setWidth 64).getLsbD k = false
        rw [BitVec.getLsbD_setWidth]; by_cases h64 : k < 64
        · simp only [h64, decide_true, Bool.true_and]; exact BitVec.getLsbD_of_ge b.toBitVec k hk
        · simp [h64]
      cases w
      · simp only [MemWidth.bytes, MemWidth.asIntTy, memLoadLE_go_byte]
        apply u64_ext_lsb; intro i hi
        rw [maskVal, IntTy.mask, UInt64.toBitVec_and, BitVec.getLsbD_and, u64_bit_0xFF i hi]
        by_cases h8 : i < 8
        · simp [h8]
        · simp only [h8, decide_false, Bool.and_false]
          exact (hge8 _ i (by omega)).symm
      · simp only [MemWidth.bytes, MemWidth.asIntTy, memLoadLE_go_half]
        apply u64_ext_lsb; intro i hi
        rw [maskVal, IntTy.mask, UInt64.toBitVec_and, BitVec.getLsbD_and, u64_bit_0xFFFF i hi]
        by_cases h16 : i < 16
        · simp [h16]
        · simp only [h16, decide_false, Bool.and_false, UInt64.toBitVec_or, BitVec.getLsbD_or,
            u64_shiftLeft_bit _ _ i hi]
          have hs8 : (8 : UInt64).toNat % 64 = 8 := rfl
          rw [hs8]; simp only [show 8 ≤ i by omega, ↓reduceIte, hge8 _ i (by omega), hge8 _ (i - 8) (by omega)]; rfl
      · simp only [MemWidth.bytes, MemWidth.asIntTy, memLoadLE_go_word]
        apply u64_ext_lsb; intro i hi
        rw [maskVal, IntTy.mask, UInt64.toBitVec_and, BitVec.getLsbD_and]
        have hm32 : ∀ k < 64, (0xFFFFFFFF : UInt64).toBitVec.getLsbD k = decide (k < 32) := by decide
        rw [hm32 i hi]
        by_cases h32 : i < 32
        · simp [h32]
        · simp only [h32, decide_false, Bool.and_false, UInt64.toBitVec_or, BitVec.getLsbD_or,
            u64_shiftLeft_bit _ _ i hi]
          have hs8 : (8 : UInt64).toNat % 64 = 8 := rfl
          have hs16 : (16 : UInt64).toNat % 64 = 16 := rfl
          have hs24 : (24 : UInt64).toNat % 64 = 24 := rfl
          rw [hs8, hs16, hs24]
          simp only [show 8 ≤ i by omega, show 16 ≤ i by omega, show 24 ≤ i by omega, ↓reduceIte,
            hge8 _ i (by omega), hge8 _ (i - 8) (by omega), hge8 _ (i - 16) (by omega), hge8 _ (i - 24) (by omega)]; rfl
      · apply u64_ext_lsb; intro i hi
        rw [maskVal, MemWidth.asIntTy, IntTy.mask, UInt64.toBitVec_and, BitVec.getLsbD_and]
        have h1 : ∀ k < 64, (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k = true := by decide
        rw [h1 i hi, Bool.and_true]

theorem rvLoadResult32_byte_sext (raw : UInt64) :
    sext8 raw.toUInt8 = lo32 (sextToU64 .u8 raw) := by
  have h8bit : ∀ j < 8, raw.toUInt8.toUInt32.toBitVec.getLsbD j = raw.toBitVec.getLsbD j := by
    intro j hj
    show ((raw.toBitVec.setWidth 8).setWidth 32).getLsbD j = raw.toBitVec.getLsbD j
    simp [hj, show j < 32 by omega]
  have h8ge : ∀ j < 32, 8 ≤ j → raw.toUInt8.toUInt32.toBitVec.getLsbD j = false := by
    intro j hj hge
    show ((raw.toBitVec.setWidth 8).setWidth 32).getLsbD j = false
    rw [BitVec.getLsbD_setWidth]; simp [hj, BitVec.getLsbD_of_ge _ j hge]
  have hSign : ((raw.toUInt8.toUInt32 &&& 0x80) != 0) = raw.toBitVec.getLsbD 7 := by
    cases hs : raw.toBitVec.getLsbD 7 with
    | true =>
        have hne : raw.toUInt8.toUInt32 &&& 0x80 ≠ 0 := by
          intro he
          have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD 7) he
          rw [UInt32.toBitVec_and, BitVec.getLsbD_and, h8bit 7 (by omega), hs] at this
          have h1 : (0x80 : UInt32).toBitVec.getLsbD 7 = true := by decide
          have h0 : (0 : UInt32).toBitVec.getLsbD 7 = false := BitVec.getLsbD_zero
          rw [h1, h0] at this; cases this
        simp only [bne, beq_false_of_ne hne]; rfl
    | false =>
        have heq : raw.toUInt8.toUInt32 &&& 0x80 = 0 := by
          apply u32_ext_lsb; intro j hj
          rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
          have h0 : (0 : UInt32).toBitVec.getLsbD j = false := BitVec.getLsbD_zero
          rw [h0]
          by_cases hj7 : j = 7
          · subst hj7; rw [h8bit 7 (by omega), hs]; rfl
          · have hb : ∀ k < 32, k ≠ 7 → (0x80 : UInt32).toBitVec.getLsbD k = false := by decide
            rw [hb j hj hj7]; simp
        simp only [heq]; rfl
  apply u32_ext_lsb; intro i hi
  unfold sext8; dsimp only; rw [hSign, lo32_bit _ i hi, sextToU64_bit_non64 .u8 raw rfl i (by omega)]
  simp only [IntTy.bitWidth]
  cases hs : raw.toBitVec.getLsbD 7 with
  | true =>
      simp only [↓reduceIte, UInt32.toBitVec_or, BitVec.getLsbD_or, u32_bit_0xFFFFFF00 i hi]
      by_cases h8 : i < 8
      · simp only [h8, ↓reduceIte, not_true_eq_false, decide_false, Bool.or_false]; exact h8bit i h8
      · simp [h8]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h8 : i < 8
      · simp only [h8, ↓reduceIte]; exact h8bit i h8
      · simp only [h8, ↓reduceIte]; exact h8ge i hi (by omega)

theorem rvLoadResult32_half_sext (raw : UInt64) :
    sext16 raw.toUInt32 = lo32 (sextToU64 .u16 raw) := by
  have h16bit : ∀ j < 16, (raw.toUInt32 &&& 0xFFFF).toBitVec.getLsbD j = raw.toBitVec.getLsbD j := by
    intro j hj
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
    change ((lo32 raw).toBitVec.getLsbD j && _) = _
    rw [lo32_bit raw j (by omega)]
    have : ∀ k < 16, (0xFFFF : UInt32).toBitVec.getLsbD k = true := by decide
    rw [this j hj, Bool.and_true]
  have h16ge : ∀ j < 32, 16 ≤ j → (raw.toUInt32 &&& 0xFFFF).toBitVec.getLsbD j = false := by
    intro j hj hge
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
    have : ∀ k < 32, 16 ≤ k → (0xFFFF : UInt32).toBitVec.getLsbD k = false := by decide
    rw [this j hj hge, Bool.and_false]
  have hSign : (((raw.toUInt32 &&& 0xFFFF) &&& 0x8000) != 0) = raw.toBitVec.getLsbD 15 := by
    cases hs : raw.toBitVec.getLsbD 15 with
    | true =>
        have hne : (raw.toUInt32 &&& 0xFFFF) &&& 0x8000 ≠ 0 := by
          intro he
          have := congrArg (fun u : UInt32 => u.toBitVec.getLsbD 15) he
          rw [UInt32.toBitVec_and, BitVec.getLsbD_and, h16bit 15 (by omega), hs] at this
          have h1 : (0x8000 : UInt32).toBitVec.getLsbD 15 = true := by decide
          have h0 : (0 : UInt32).toBitVec.getLsbD 15 = false := BitVec.getLsbD_zero
          rw [h1, h0] at this; cases this
        simp [bne, beq_false_of_ne hne]
    | false =>
        have heq : (raw.toUInt32 &&& 0xFFFF) &&& 0x8000 = 0 := by
          apply u32_ext_lsb; intro j hj
          rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
          have h0 : (0 : UInt32).toBitVec.getLsbD j = false := BitVec.getLsbD_zero
          rw [h0]
          by_cases hj15 : j = 15
          · subst hj15; rw [h16bit 15 (by omega), hs]; rfl
          · have hb : ∀ k < 32, k ≠ 15 → (0x8000 : UInt32).toBitVec.getLsbD k = false := by decide
            rw [hb j hj hj15]; simp
        simp [heq]
  apply u32_ext_lsb; intro i hi
  unfold sext16; dsimp only; rw [hSign, lo32_bit _ i hi, sextToU64_bit_non64 .u16 raw rfl i (by omega)]
  simp only [IntTy.bitWidth]
  cases hs : raw.toBitVec.getLsbD 15 with
  | true =>
      simp only [↓reduceIte, UInt32.toBitVec_or, BitVec.getLsbD_or, u32_bit_0xFFFF0000 i hi]
      by_cases h16 : i < 16
      · simp only [h16, ↓reduceIte, not_true_eq_false, decide_false, Bool.or_false]; exact h16bit i h16
      · simp [h16]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h16 : i < 16
      · simp only [h16, ↓reduceIte]; exact h16bit i h16
      · simp only [h16, ↓reduceIte]; exact h16ge i hi (by omega)

theorem rvLoadResult32_byte_zext (raw : UInt64) (hm : maskVal .u8 raw = raw) :
    raw.toUInt8.toUInt32 = lo32 raw := by
  apply u32_ext_lsb; intro i hi
  rw [lo32_bit raw i hi]
  show ((raw.toBitVec.setWidth 8).setWidth 32).getLsbD i = raw.toBitVec.getLsbD i
  rw [BitVec.getLsbD_setWidth]; simp only [hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · rw [BitVec.getLsbD_of_ge _ i (by omega)]
    have hb := congrArg (fun u : UInt64 => u.toBitVec.getLsbD i) hm
    rw [maskVal, IntTy.mask, UInt64.toBitVec_and, BitVec.getLsbD_and, u64_bit_0xFF i (by omega)] at hb
    simp [h8] at hb; exact hb.symm

theorem rvLoadResult32_half_zext (raw : UInt64) (hm : maskVal .u16 raw = raw) :
    raw.toUInt32 &&& 0xFFFF = lo32 raw := by
  apply u32_ext_lsb; intro i hi
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and, lo32_bit raw i hi]
  by_cases h16 : i < 16
  · have : ∀ k < 16, (0xFFFF : UInt32).toBitVec.getLsbD k = true := by decide
    rw [this i h16, Bool.and_true]; exact lo32_bit raw i hi
  · have : ∀ k < 32, ¬(k < 16) → (0xFFFF : UInt32).toBitVec.getLsbD k = false := by decide
    rw [this i hi h16, Bool.and_false]
    have hb := congrArg (fun u : UInt64 => u.toBitVec.getLsbD i) hm
    rw [maskVal, IntTy.mask, UInt64.toBitVec_and, BitVec.getLsbD_and, u64_bit_0xFFFF i (by omega)] at hb
    simp [h16] at hb; exact hb.symm

theorem maskVal_widen_of_le (srcTy dstTy : IntTy) (v : UInt64)
    (hle : srcTy.bitWidth ≤ dstTy.bitWidth) (hm : maskVal srcTy v = v) :
    maskVal dstTy v = v := by
  rw [← hm]; apply u64_ext_lsb; intro i hi
  simp only [maskVal, UInt64.toBitVec_and, BitVec.getLsbD_and, Bool.and_assoc]
  congr 1
  cases srcTy <;> cases dstTy <;> simp [IntTy.bitWidth] at hle
  all_goals
    have h : ∀ k < 64,
        ((0xFF : UInt64).toBitVec.getLsbD k && (0xFF : UInt64).toBitVec.getLsbD k) = (0xFF : UInt64).toBitVec.getLsbD k ∧
        ((0xFF : UInt64).toBitVec.getLsbD k && (0xFFFF : UInt64).toBitVec.getLsbD k) = (0xFF : UInt64).toBitVec.getLsbD k ∧
        ((0xFF : UInt64).toBitVec.getLsbD k && (0xFFFFFFFF : UInt64).toBitVec.getLsbD k) = (0xFF : UInt64).toBitVec.getLsbD k ∧
        ((0xFF : UInt64).toBitVec.getLsbD k && (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k) = (0xFF : UInt64).toBitVec.getLsbD k ∧
        ((0xFFFF : UInt64).toBitVec.getLsbD k && (0xFFFF : UInt64).toBitVec.getLsbD k) = (0xFFFF : UInt64).toBitVec.getLsbD k ∧
        ((0xFFFF : UInt64).toBitVec.getLsbD k && (0xFFFFFFFF : UInt64).toBitVec.getLsbD k) = (0xFFFF : UInt64).toBitVec.getLsbD k ∧
        ((0xFFFF : UInt64).toBitVec.getLsbD k && (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k) = (0xFFFF : UInt64).toBitVec.getLsbD k ∧
        ((0xFFFFFFFF : UInt64).toBitVec.getLsbD k && (0xFFFFFFFF : UInt64).toBitVec.getLsbD k) = (0xFFFFFFFF : UInt64).toBitVec.getLsbD k ∧
        ((0xFFFFFFFF : UInt64).toBitVec.getLsbD k && (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k) = (0xFFFFFFFF : UInt64).toBitVec.getLsbD k ∧
        ((0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k && (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k) = (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k := by decide
    rcases h i hi with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    simp only [IntTy.mask]
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10

/-! ### Block-Level IR Lowering Simulation (`lowerIrBlockSym_sim`) -/

/-- Value-equivalence predicate invariant under future arena extensions and future effect outputs. -/
def SymValEq (nodes : List Sym32) (mb : UInt32) (ps : List UInt64)
    (effPrefix : List (UInt32 × UInt32)) (id : Nat) (expected : UInt32) : Prop :=
  id < nodes.length ∧
  ∀ tail : List (UInt32 × UInt32), evalSym32 nodes mb ps (effPrefix ++ tail) id = expected

theorem symValEq_ext {n1 n2 : List Sym32} (hExt : Sym32ArenaExt n1 n2)
    {mb : UInt32} {ps : List UInt64} {effPrefix : List (UInt32 × UInt32)}
    {id : Nat} {expected : UInt32}
    (h : SymValEq n1 mb ps effPrefix id expected) :
    SymValEq n2 mb ps effPrefix id expected :=
  ⟨Nat.lt_of_lt_of_le h.1 hExt.1, fun tail => by
    rw [evalSym32_ext hExt mb ps (effPrefix ++ tail) id h.1, h.2 tail]⟩

theorem symValEq_append_effs {nodes : List Sym32}
    {mb : UInt32} {ps : List UInt64} {effPrefix newVals : List (UInt32 × UInt32)}
    {id : Nat} {expected : UInt32}
    (h : SymValEq nodes mb ps effPrefix id expected) :
    SymValEq nodes mb ps (effPrefix ++ newVals) id expected :=
  ⟨h.1, fun tail => by rw [List.append_assoc]; exact h.2 (newVals ++ tail)⟩

theorem maskVal_idem (ty : IntTy) (v : UInt64) : maskVal ty (maskVal ty v) = maskVal ty v := by
  unfold maskVal
  apply u64_ext_lsb; intro i _
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, Bool.and_assoc, Bool.and_self]

theorem evalBinOpV2_masked (op : BinOpV2) (opTy : IntTy) (a b : UInt64) :
    maskVal (op.resultTy opTy) (evalBinOpV2 op opTy a b) = evalBinOpV2 op opTy a b := by
  cases op with
  | add | sub | shl | shrU =>
      simp only [BinOpV2.resultTy, BinOpV2.isComparison, Bool.false_eq_true, ↓reduceIte, evalBinOpV2]
      exact maskVal_idem opTy _
  | and | or | xor =>
      simp only [BinOpV2.resultTy, BinOpV2.isComparison, Bool.false_eq_true, ↓reduceIte, evalBinOpV2]
      apply u64_ext_lsb; intro i _
      unfold maskVal
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_xor,
        BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor]
      cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases opTy.mask.toBitVec.getLsbD i <;> rfl
  | shrS =>
      simp only [BinOpV2.resultTy, BinOpV2.isComparison, Bool.false_eq_true, ↓reduceIte, evalBinOpV2, shrSVal]
      split
      · exact maskVal_idem opTy _
      · split <;> exact maskVal_idem opTy _
  | eq | ne | ltU | leU | gtU | geU | ltS | leS | gtS | geS =>
      simp only [BinOpV2.resultTy, BinOpV2.isComparison, ↓reduceIte, evalBinOpV2]
      split <;> decide

theorem maskVal_u64_id (ty : IntTy) (h64 : ty.is64 = true) (v : UInt64) : maskVal ty v = v := by
  cases ty <;> simp [IntTy.is64] at h64
  all_goals
    unfold maskVal; simp only [IntTy.mask]
    apply u64_ext_lsb; intro i hi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
    have h1 : ∀ k < 64, (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k = true := by decide
    rw [h1 i hi, Bool.and_true]

theorem lo32_maskVal_eq_and (ty : IntTy) (v : UInt64) :
    lo32 (maskVal ty v) = lo32 v &&& lo32 ty.mask := by
  apply u32_ext_lsb; intro i hi
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and, lo32_bit _ i hi, lo32_bit _ i hi, lo32_bit _ i hi]
  unfold maskVal; rw [UInt64.toBitVec_and, BitVec.getLsbD_and]

private theorem getElem?_some_lt {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    i < l.length := by
  cases Nat.lt_or_ge i l.length with
  | inl hlt => exact hlt
  | inr hge => rw [List.getElem?_eq_none hge] at h; cases h

theorem maskVal_sextToU64_eq_of_eq_width (w : MemWidth) (dstTy : IntTy) (raw : UInt64)
    (hnd : w ≠ .dword) (heq : w.asIntTy.bitWidth = dstTy.bitWidth) :
    maskVal dstTy (sextToU64 w.asIntTy raw) = maskVal dstTy raw := by
  apply u64_ext_lsb; intro i hi
  unfold maskVal; rw [UInt64.toBitVec_and, UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and]
  have hnw : w.asIntTy.is64 = false := by cases w <;> simp [MemWidth.asIntTy, IntTy.is64] at hnd ⊢
  rw [sextToU64_bit_non64 w.asIntTy raw hnw i hi]
  by_cases hlt : i < w.asIntTy.bitWidth
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hdm : dstTy.mask.toBitVec.getLsbD i = false := by
      cases w <;> cases dstTy <;> simp [MemWidth.asIntTy, IntTy.bitWidth] at hnd heq hlt ⊢
      all_goals
        simp only [IntTy.mask]
        first
        | (rw [u64_bit_0xFF i hi]; simp [show ¬(i < 8) by omega])
        | (rw [u64_bit_0xFFFF i hi]; simp [show ¬(i < 16) by omega])
        | (have : ∀ k < 64, 32 ≤ k → (0xFFFFFFFF : UInt64).toBitVec.getLsbD k = false := by decide
           exact this i hi (by omega))
    rw [hdm, Bool.and_false, Bool.and_false]

theorem sra32_lo32_sextToU64 (w : MemWidth) (raw : UInt64) (hnd : w ≠ .dword) :
    sra32 (lo32 (sextToU64 w.asIntTy raw)) 31 = hi32 (sextToU64 w.asIntTy raw) := by
  have hnw : w.asIntTy.is64 = false := by cases w <;> simp [MemWidth.asIntTy, IntTy.is64] at hnd ⊢
  have hbw : w.asIntTy.bitWidth ≤ 32 := by cases w <;> simp [MemWidth.asIntTy, IntTy.bitWidth] at hnd ⊢
  apply u32_ext_lsb; intro i hi
  rw [sra32_bit _ _ i hi, hi32_bit _ i hi, sextToU64_bit_non64 w.asIntTy raw hnw (i + 32) (by omega)]
  have h31 : ((31 : UInt32) &&& 31).toNat = 31 := rfl
  rw [h31]
  by_cases h0 : i + 31 < 32
  · have hi0 : i = 0 := by omega
    subst hi0
    simp only [h0, ↓reduceIte, Nat.zero_add, lo32_bit _ 31 (by omega),
      sextToU64_bit_non64 w.asIntTy raw hnw 31 (by omega),
      show ¬(32 < w.asIntTy.bitWidth) by omega]
    by_cases h32 : w.asIntTy.bitWidth = 32
    · rw [h32]; simp
    · simp [show ¬(31 < w.asIntTy.bitWidth) by omega]
  · simp only [h0, ↓reduceIte, lo32_bit _ 31 (by omega),
      sextToU64_bit_non64 w.asIntTy raw hnw 31 (by omega),
      show ¬(i + 32 < w.asIntTy.bitWidth) by omega]
    by_cases h32 : w.asIntTy.bitWidth = 32
    · rw [h32]; simp
    · simp [show ¬(31 < w.asIntTy.bitWidth) by omega]

theorem lo32_sextToU64_word (raw : UInt64) : lo32 (sextToU64 .u32 raw) = lo32 raw := by
  apply u32_ext_lsb; intro i hi
  rw [lo32_bit _ i hi, lo32_bit _ i hi, sextToU64_bit_non64 .u32 raw rfl i (by omega)]
  simp [IntTy.bitWidth, hi]

theorem memStoreLE_lo32 (mem : List UInt8) (addr : UInt32) (w : MemWidth) (val : UInt64)
    (hnd : w ≠ .dword) :
    memStoreLE mem addr w (lo32 val).toUInt64 = memStoreLE mem addr w val := by
  have hByte : ∀ k < 4, (((lo32 val).toUInt64 >>> UInt64.ofNat (k * 8)) &&& 0xFF).toUInt8 =
      ((val >>> UInt64.ofNat (k * 8)) &&& 0xFF).toUInt8 := by
    intro k hk
    apply UInt8.eq_of_toBitVec_eq; ext i hi
    have hlsb : ∀ u : UInt64, u.toUInt8.toBitVec[i] = u.toBitVec.getLsbD i := by
      intro u; change (u.toBitVec.setWidth 8).getLsbD i = _; simp [hi]
    rw [hlsb, hlsb, UInt64.toBitVec_and, UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and,
      u64_shiftRight_bit, u64_shiftRight_bit]
    congr 1
    have hkm : (UInt64.ofNat (k * 8)).toNat % 64 = k * 8 := by
      change ((k * 8) % 2 ^ 64) % 64 = k * 8; omega
    rw [hkm]
    have hlo : (lo32 val).toUInt64.toBitVec.getLsbD (i + k * 8) = (lo32 val).toBitVec.getLsbD (i + k * 8) := by
      show ((lo32 val).toBitVec.setWidth 64).getLsbD (i + k * 8) = _
      rw [BitVec.getLsbD_setWidth]; simp [show i + k * 8 < 64 by omega]
    rw [hlo, lo32_bit val _ (by omega)]
  have hGo : ∀ n ≤ 4, ∀ a i cur,
      memStoreLE.go (lo32 val).toUInt64 n a i cur = memStoreLE.go val n a i cur := by
    intro n hn a i
    induction hrem : n - i generalizing i with
    | zero =>
        intro cur; unfold memStoreLE.go
        simp only [show ¬(i < n) by omega, ↓reduceIte]
    | succ d ih =>
        intro cur; unfold memStoreLE.go
        simp only [show i < n by omega, ↓reduceIte]
        rw [hByte i (by omega)]
        exact ih (i + 1) (by omega) _
  unfold memStoreLE; dsimp only
  split
  · rfl
  · split
    · rfl
    · congr 1
      have hle4 : w.bytes ≤ 4 := by cases w <;> simp [MemWidth.bytes] at hnd ⊢
      exact hGo w.bytes hle4 addr.toNat 0 mem

/-- Structural properties of `evalV2Core`: return value is masked, memory length is invariant,
    and remaining fuel never increases. -/
def evalTargetFuncIdx : EvalTarget → Nat
  | .block fi _ _ => fi
  | .instrs fi _ _ _ => fi

private theorem evalV2Core_props_aux (m : ModuleV2) :
    ∀ (fuel : Nat),
      (∀ fi bi rem env mem retVal mem' remFuel,
        evalV2Core m fuel mem (.instrs fi bi rem env) = .ok (retVal, mem', remFuel) →
        (∀ f, m.functions[fi]? = some f → maskVal f.retTy retVal = retVal) ∧
        mem'.length = mem.length ∧ remFuel ≤ fuel) ∧
      (∀ fi bi env mem retVal mem' remFuel,
        evalV2Core m fuel mem (.block fi bi env) = .ok (retVal, mem', remFuel) →
        (∀ f, m.functions[fi]? = some f → maskVal f.retTy retVal = retVal) ∧
        mem'.length = mem.length ∧ remFuel ≤ fuel) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ihF =>
      have hInstrs : ∀ fi bi rem env mem retVal mem' remFuel,
          evalV2Core m fuel mem (.instrs fi bi rem env) = .ok (retVal, mem', remFuel) →
          (∀ f, m.functions[fi]? = some f → maskVal f.retTy retVal = retVal) ∧
          mem'.length = mem.length ∧ remFuel ≤ fuel := by
        intro fi bi rem
        induction rem with
        | nil =>
            intro env mem retVal mem' remFuel hev
            rw [evalV2Core] at hev
            cases hf : m.functions[fi]? with
            | none => simp [hf] at hev
            | some f =>
                simp only [hf] at hev
                cases hb : f.blocks[bi]? with
                | none => simp [hb] at hev
                | some b =>
                    simp only [hb] at hev
                    cases ht : b.term with
                    | trap => simp [ht] at hev
                    | ret val =>
                        simp only [ht] at hev
                        cases hv : env[val]? with
                        | none => simp [hv] at hev
                        | some v =>
                            simp only [hv, Except.ok.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨rfl, rfl, rfl⟩
                            refine ⟨fun f' hf' => ?_, rfl, Nat.le_refl _⟩
                            cases hf'; exact maskVal_idem f.retTy v
                    | jump target args =>
                        simp only [ht] at hev
                        cases fuel with
                        | zero => simp at hev
                        | succ fuel' =>
                            simp only at hev
                            cases htb : f.blocks[target]? with
                            | none => simp [htb] at hev
                            | some tb =>
                                simp only [htb] at hev
                                cases hg : gatherArgs env args with
                                | error e => simp [hg] at hev
                                | ok nextArgs =>
                                    simp only [hg] at hev
                                    cases hbp : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                    | error e => simp [hbp] at hev
                                    | ok nextEnv =>
                                        simp only [hbp] at hev
                                        have hrec := (ihF fuel' (by omega)).2 fi target nextEnv mem retVal mem' remFuel hev
                                        exact ⟨fun f' hf' => hrec.1 f' (by rw [hf]; exact hf'), hrec.2.1, Nat.le_trans hrec.2.2 (by omega)⟩
                    | brIf cond tt ta et ea =>
                        simp only [ht] at hev
                        cases fuel with
                        | zero => simp at hev
                        | succ fuel' =>
                            simp only at hev
                            cases hc : env[cond]? with
                            | none => simp [hc] at hev
                            | some cv =>
                                simp only [hc] at hev
                                cases hcond : (cv != 0) with
                                | true =>
                                    simp only [hcond, ↓reduceIte] at hev
                                    cases htb : f.blocks[tt]? with
                                    | none => simp [htb] at hev
                                    | some tb =>
                                        simp only [htb] at hev
                                        cases hg : gatherArgs env ta with
                                        | error e => simp [hg] at hev
                                        | ok nextArgs =>
                                            simp only [hg] at hev
                                            cases hbp : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                            | error e => simp [hbp] at hev
                                            | ok nextEnv =>
                                                simp only [hbp] at hev
                                                have hrec := (ihF fuel' (by omega)).2 fi tt nextEnv mem retVal mem' remFuel hev
                                                exact ⟨fun f' hf' => hrec.1 f' (by rw [hf]; exact hf'), hrec.2.1, Nat.le_trans hrec.2.2 (by omega)⟩
                                | false =>
                                    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hev
                                    cases htb : f.blocks[et]? with
                                    | none => simp [htb] at hev
                                    | some tb =>
                                        simp only [htb] at hev
                                        cases hg : gatherArgs env ea with
                                        | error e => simp [hg] at hev
                                        | ok nextArgs =>
                                            simp only [hg] at hev
                                            cases hbp : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                            | error e => simp [hbp] at hev
                                            | ok nextEnv =>
                                                simp only [hbp] at hev
                                                have hrec := (ihF fuel' (by omega)).2 fi et nextEnv mem retVal mem' remFuel hev
                                                exact ⟨fun f' hf' => hrec.1 f' (by rw [hf]; exact hf'), hrec.2.1, Nat.le_trans hrec.2.2 (by omega)⟩
        | cons instr rest ihR =>
            intro env mem retVal mem' remFuel hev
            rw [evalV2Core.eq_def] at hev
            cases instr with
            | const dst ty val =>
                simp only at hev
                split at hev
                · exact ihR _ _ _ _ _ hev
                · cases hev
            | copy dst src =>
                simp only at hev
                cases hs : env[src]? with
                | none => simp [hs] at hev
                | some v =>
                    simp only [hs] at hev; split at hev
                    · exact ihR _ _ _ _ _ hev
                    · cases hev
            | binary dst op opTy lhs rhs =>
                simp only at hev
                cases hl : env[lhs]? <;> cases hr : env[rhs]? <;> simp [hl, hr] at hev
                split at hev
                · exact ihR _ _ _ _ _ hev
                · cases hev
            | cast dst op srcTy dstTy src =>
                simp only at hev
                cases hs : env[src]? with
                | none => simp [hs] at hev
                | some sv =>
                    simp only [hs] at hev; split at hev
                    · exact ihR _ _ _ _ _ hev
                    · cases hev
            | load dst width signed dstTy addr =>
                simp only at hev
                cases ha : env[addr]? with
                | none => simp [ha] at hev
                | some av =>
                    simp only [ha] at hev; split at hev
                    · cases hld : memLoadLE mem av.toUInt32 width with
                      | error e => simp [hld] at hev
                      | ok raw => simp only [hld] at hev; exact ihR _ _ _ _ _ hev
                    · cases hev
            | store width addr val =>
                simp only at hev
                cases ha : env[addr]? with
                | none => simp [ha] at hev
                | some av =>
                    cases hv : env[val]? with
                    | none => simp [ha, hv] at hev
                    | some vv =>
                        simp only [ha, hv] at hev
                        cases hst : memStoreLE mem av.toUInt32 width vv with
                        | error e => simp [hst] at hev
                        | ok mem1 =>
                            simp only [hst] at hev
                            have hrec := ihR env mem1 retVal mem' remFuel hev
                            exact ⟨hrec.1, by rw [hrec.2.1, memStoreLE_length hst], hrec.2.2⟩
            | call dst callee args =>
                simp only at hev
                split at hev
                · cases hg : gatherArgs env args with
                  | error e => simp [hg] at hev
                  | ok callArgs =>
                      simp only [hg] at hev
                      cases fuel with
                      | zero => simp at hev
                      | succ fuel' =>
                          simp only at hev
                          cases hcf : m.functions[callee]? with
                          | none => simp [hcf] at hev
                          | some cf =>
                              simp only [hcf] at hev
                              cases hcb : cf.blocks[0]? with
                              | none => simp [hcb] at hev
                              | some cb0 =>
                                  simp only [hcb] at hev
                                  cases hbp : bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                                  | error e => simp [hbp] at hev
                                  | ok cenv =>
                                      simp only [hbp] at hev
                                      cases hcall : evalV2Core m fuel' mem (.block callee 0 cenv) with
                                      | error e => simp [hcall] at hev
                                      | ok res =>
                                          rcases res with ⟨cRet, mem2, remF⟩
                                          simp only [hcall] at hev
                                          have hc := (ihF fuel' (by omega)).2 callee 0 cenv mem cRet mem2 remF hcall
                                          have hrec := (ihF (min remF fuel') (by omega)).1 fi bi rest (env.set dst cRet) mem2 retVal mem' remFuel hev
                                          exact ⟨hrec.1, by rw [hrec.2.1, hc.2.1], by omega⟩
                · cases hev
      refine ⟨hInstrs, fun fi bi env mem retVal mem' remFuel hev => ?_⟩
      rw [evalV2Core] at hev
      cases hf : m.functions[fi]? with
      | none => simp [hf] at hev
      | some f =>
          simp only [hf] at hev
          cases hb : f.blocks[bi]? with
          | none => simp [hb] at hev
          | some b =>
              simp only [hb] at hev
              have hr := hInstrs fi bi b.instrs env mem retVal mem' remFuel hev
              exact ⟨fun f' hf' => hr.1 f' (by rw [hf]; exact hf'), hr.2⟩

theorem evalV2Core_props {m : ModuleV2} {fuel : Nat} {mem : List UInt8} {t : EvalTarget}
    {retVal : UInt64} {mem' : List UInt8} {remFuel : Nat}
    (h : evalV2Core m fuel mem t = .ok (retVal, mem', remFuel)) :
    (∀ f, m.functions[evalTargetFuncIdx t]? = some f → maskVal f.retTy retVal = retVal) ∧
    mem'.length = mem.length ∧ remFuel ≤ fuel := by
  cases t with
  | block fi bi env => exact (evalV2Core_props_aux m fuel).2 fi bi env mem retVal mem' remFuel h
  | instrs fi bi rem env => exact (evalV2Core_props_aux m fuel).1 fi bi rem env mem retVal mem' remFuel h

/-- Specification of `irLowerLoad` against `memLoadLE` and `ExecMachEffects`. -/
theorem irLowerLoad_spec {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2} {nodes : List Sym32} (hWF : Sym32ArenaWF nodes)
    {width : MemWidth} {signed : Bool} {dstTy : IntTy} {aSym : Nat}
    {effects : List MachEffect} {mb : UInt32} {ps : List UInt64}
    {effPrefix : List (UInt32 × UInt32)} {mem : List UInt8} {fuel : Nat}
    {addr : UInt32} {raw : UInt64}
    (hEffLen : effPrefix.length = effects.length)
    (hMemLen : mem.length ≤ 4294967296)
    (hWLe : width.bits ≤ dstTy.bitWidth)
    (hAddr : SymValEq nodes mb ps effPrefix aSym addr)
    (hLoad : memLoadLE mem addr width = .ok raw) :
    let res := irLowerLoad nodes width signed dstTy aSym effects
    let loaded := if signed then maskVal dstTy (sextToU64 width.asIntTy raw) else maskVal dstTy raw
    ∃ (stepEffs : List MachEffect) (stepVals : List (UInt32 × UInt32)),
      Sym32ArenaExt nodes res.1 ∧ Sym32ArenaWF res.1 ∧
      res.2.1 = effects ++ stepEffs ∧
      stepVals.length = stepEffs.length ∧
      (∀ tail, ExecMachEffects fw peakBound m res.1 mb ps ((effPrefix ++ stepVals) ++ tail)
        effects.length stepEffs mem fuel mem fuel) ∧
      SymValEq res.1 mb ps (effPrefix ++ stepVals) res.2.2.1 (lo32 loaded) ∧
      SymValEq res.1 mb ps (effPrefix ++ stepVals) res.2.2.2 (hi32 loaded) := by
  dsimp only [irLowerLoad]
  have ⟨n0, z0, hp0⟩ := pair_exists (c32 nodes 0); rw [hp0]; dsimp only
  have s0 := c32_step hWF 0 hp0
  have hAddr0 := symValEq_ext s0.1 hAddr
  have hAtK : ∀ (sv : UInt32 × UInt32) (tail : List (UInt32 × UInt32)),
      ((effPrefix ++ [sv]) ++ tail)[effects.length]? = some sv := by
    intro sv tail
    rw [List.append_assoc, List.singleton_append, ← hEffLen]
    simp
  cases width with
  | byte =>
      have hRawM := memLoadLE_raw_masked hLoad
      simp only [MemWidth.asIntTy, MemWidth.bits] at hWLe ⊢
      cases hSgn : (signed && decide (dstTy.bitWidth > 8)) with
      | true =>
        simp only [↓reduceIte]
        have ⟨hST, hGT8⟩ : signed = true ∧ dstTy.bitWidth > 8 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hSgn; exact hSgn
        subst hST
        have ⟨n1, rawId, hp1⟩ := pair_exists (arenaIntern32 n0 (.effLo effects.length))
        rw [hp1]; dsimp only
        have s1 : Sym32ArenaExt n0 n1 ∧ Sym32ArenaWF n1 ∧ rawId < n1.length ∧ n1[rawId]? = some (.effLo effects.length) := by
          have h := arenaIntern32_spec s0.2.1 (nd := .effLo effects.length) trivial
          rw [hp1] at h; exact h
        let sv : UInt32 × UInt32 := (rvLoadResult32 .byte true raw, 0)
        have hRawEq : SymValEq n1 mb ps (effPrefix ++ [sv]) rawId (lo32 (sextToU64 .u8 raw)) := by
          refine ⟨s1.2.2.1, fun tail => ?_⟩
          rw [evalSym32_effLo s1.2.2.2, List.getD, hAtK sv tail]
          exact rvLoadResult32_byte_sext raw
        by_cases h64 : dstTy.is64 = true
        · simp only [h64, ↓reduceIte]
          have ⟨n2, c31, hp2⟩ := pair_exists (c32 n1 31); rw [hp2]; dsimp only
          have s2 := c32_step s1.2.1 31 hp2
          have ⟨n3, hiId, hp3⟩ := pair_exists (mkOp32 n2 .sra rawId c31); rw [hp3]; dsimp only
          have s3 := mkOp32_step s2.2.1 .sra (Nat.lt_of_lt_of_le s1.2.2.1 s2.1.1) s2.2.2.1 hp3
          have e03 := sym32ArenaExt_trans s0.1 (sym32ArenaExt_trans s1.1 (sym32ArenaExt_trans s2.1 s3.1))
          have hMaskId := maskVal_u64_id dstTy h64 (sextToU64 .u8 raw)
          refine ⟨[.load32 .byte true aSym], [sv], e03, s3.2.1, rfl, rfl, ?_, ?_, ?_⟩
          · intro tail
            have hA3 := symValEq_append_effs (newVals := [sv]) (symValEq_ext e03 hAddr)
            exact .load32 effects.length .byte true aSym [] mem mem fuel fuel raw hA3.1 (by decide)
              (by rw [hA3.2 tail]; exact hLoad) (hAtK sv tail) (.nil _ _ _)
          · rw [hMaskId]; exact symValEq_ext (sym32ArenaExt_trans s2.1 s3.1) hRawEq
          · rw [hMaskId]
            refine ⟨s3.2.2.1, fun tail => ?_⟩
            rw [s3.2.2.2, evalRvAlu, evalSym32_ext s2.1 mb ps _ rawId s1.2.2.1, hRawEq.2 tail, s2.2.2.2.2]
            exact sra32_lo32_sextToU64 .byte raw (by decide)
        · have h64f : dstTy.is64 = false := Bool.eq_false_iff.mpr h64
          simp only [h64f, Bool.false_eq_true, ↓reduceIte]
          have ⟨n2, loId, hp2⟩ := pair_exists (maskSym32 n1 dstTy rawId); rw [hp2]; dsimp only
          have hMS := maskSym32_spec s1.2.1 dstTy s1.2.2.1
          rw [hp2] at hMS
          have e02 := sym32ArenaExt_trans s0.1 (sym32ArenaExt_trans s1.1 hMS.1)
          refine ⟨[.load32 .byte true aSym], [sv], e02, hMS.2.1, rfl, rfl, ?_, ?_, ?_⟩
          · intro tail
            have hA2 := symValEq_append_effs (newVals := [sv]) (symValEq_ext e02 hAddr)
            exact .load32 effects.length .byte true aSym [] mem mem fuel fuel raw hA2.1 (by decide)
              (by rw [hA2.2 tail]; exact hLoad) (hAtK sv tail) (.nil _ _ _)
          · refine ⟨hMS.2.2.1, fun tail => ?_⟩
            have hm := maskSym32_eval_lo32 s1.2.1 dstTy h64f s1.2.2.1 (hRawEq.2 tail)
            rw [hp2] at hm; exact hm
          · have hHi0 : hi32 (maskVal dstTy (sextToU64 .u8 raw)) = 0 := hi32_maskVal_non64 dstTy _ h64f
            rw [hHi0]
            refine ⟨Nat.lt_of_lt_of_le s0.2.2.1 (sym32ArenaExt_trans s1.1 hMS.1).1, fun tail => ?_⟩
            rw [evalSym32_ext (sym32ArenaExt_trans s1.1 hMS.1) mb ps _ z0 s0.2.2.1, s0.2.2.2.2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨n1, rawId, hp1⟩ := pair_exists (arenaIntern32 n0 (.effLo effects.length))
        rw [hp1]; dsimp only
        have s1 : Sym32ArenaExt n0 n1 ∧ Sym32ArenaWF n1 ∧ rawId < n1.length ∧ n1[rawId]? = some (.effLo effects.length) := by
          have h := arenaIntern32_spec s0.2.1 (nd := .effLo effects.length) trivial
          rw [hp1] at h; exact h
        let sv : UInt32 × UInt32 := (rvLoadResult32 .byte false raw, 0)
        have hLoaded : (if signed then maskVal dstTy (sextToU64 .u8 raw) else maskVal dstTy raw) = raw := by
          cases signed with
          | false => exact maskVal_widen_of_le .u8 dstTy raw hWLe hRawM
          | true =>
              simp only [↓reduceIte]
              have hbw8 : dstTy.bitWidth = 8 := by
                simp only [Bool.true_and, decide_eq_false_iff_not] at hSgn; omega
              have hEqW := maskVal_sextToU64_eq_of_eq_width .byte dstTy raw (by decide)
                (by simpa [MemWidth.asIntTy, IntTy.bitWidth] using hbw8.symm)
              rw [show IntTy.u8 = MemWidth.byte.asIntTy from rfl, hEqW]
              exact maskVal_widen_of_le .u8 dstTy raw hWLe hRawM
        have e01 := sym32ArenaExt_trans s0.1 s1.1
        refine ⟨[.load32 .byte false aSym], [sv], e01, s1.2.1, rfl, rfl, ?_, ?_, ?_⟩
        · intro tail
          have hA1 := symValEq_append_effs (newVals := [sv]) (symValEq_ext e01 hAddr)
          exact .load32 effects.length .byte false aSym [] mem mem fuel fuel raw hA1.1 (by decide)
            (by rw [hA1.2 tail]; exact hLoad) (hAtK sv tail) (.nil _ _ _)
        · rw [hLoaded]
          refine ⟨s1.2.2.1, fun tail => ?_⟩
          rw [evalSym32_effLo s1.2.2.2, List.getD, hAtK sv tail]
          exact rvLoadResult32_byte_zext raw hRawM
        · rw [hLoaded, hi32_eq_zero_of_masked_non64 (ty := .u8) rfl hRawM]
          refine ⟨Nat.lt_of_lt_of_le s0.2.2.1 s1.1.1, fun tail => ?_⟩
          rw [evalSym32_ext s1.1 mb ps _ z0 s0.2.2.1, s0.2.2.2.2]
  | half =>
      have hRawM := memLoadLE_raw_masked hLoad
      simp only [MemWidth.asIntTy, MemWidth.bits] at hWLe ⊢
      cases hSgn : (signed && decide (dstTy.bitWidth > 16)) with
      | true =>
        simp only [↓reduceIte]
        have ⟨hST, hGT16⟩ : signed = true ∧ dstTy.bitWidth > 16 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hSgn; exact hSgn
        subst hST
        have ⟨n1, rawId, hp1⟩ := pair_exists (arenaIntern32 n0 (.effLo effects.length))
        rw [hp1]; dsimp only
        have s1 : Sym32ArenaExt n0 n1 ∧ Sym32ArenaWF n1 ∧ rawId < n1.length ∧ n1[rawId]? = some (.effLo effects.length) := by
          have h := arenaIntern32_spec s0.2.1 (nd := .effLo effects.length) trivial
          rw [hp1] at h; exact h
        let sv : UInt32 × UInt32 := (rvLoadResult32 .half true raw, 0)
        have hRawEq : SymValEq n1 mb ps (effPrefix ++ [sv]) rawId (lo32 (sextToU64 .u16 raw)) := by
          refine ⟨s1.2.2.1, fun tail => ?_⟩
          rw [evalSym32_effLo s1.2.2.2, List.getD, hAtK sv tail]
          exact rvLoadResult32_half_sext raw
        by_cases h64 : dstTy.is64 = true
        · simp only [h64, ↓reduceIte]
          have ⟨n2, c31, hp2⟩ := pair_exists (c32 n1 31); rw [hp2]; dsimp only
          have s2 := c32_step s1.2.1 31 hp2
          have ⟨n3, hiId, hp3⟩ := pair_exists (mkOp32 n2 .sra rawId c31); rw [hp3]; dsimp only
          have s3 := mkOp32_step s2.2.1 .sra (Nat.lt_of_lt_of_le s1.2.2.1 s2.1.1) s2.2.2.1 hp3
          have e03 := sym32ArenaExt_trans s0.1 (sym32ArenaExt_trans s1.1 (sym32ArenaExt_trans s2.1 s3.1))
          have hMaskId := maskVal_u64_id dstTy h64 (sextToU64 .u16 raw)
          refine ⟨[.load32 .half true aSym], [sv], e03, s3.2.1, rfl, rfl, ?_, ?_, ?_⟩
          · intro tail
            have hA3 := symValEq_append_effs (newVals := [sv]) (symValEq_ext e03 hAddr)
            exact .load32 effects.length .half true aSym [] mem mem fuel fuel raw hA3.1 (by decide)
              (by rw [hA3.2 tail]; exact hLoad) (hAtK sv tail) (.nil _ _ _)
          · rw [hMaskId]; exact symValEq_ext (sym32ArenaExt_trans s2.1 s3.1) hRawEq
          · rw [hMaskId]
            refine ⟨s3.2.2.1, fun tail => ?_⟩
            rw [s3.2.2.2, evalRvAlu, evalSym32_ext s2.1 mb ps _ rawId s1.2.2.1, hRawEq.2 tail, s2.2.2.2.2]
            exact sra32_lo32_sextToU64 .half raw (by decide)
        · have h64f : dstTy.is64 = false := Bool.eq_false_iff.mpr h64
          simp only [h64f, Bool.false_eq_true, ↓reduceIte]
          have hLo32Eq : lo32 (maskVal dstTy (sextToU64 .u16 raw)) = lo32 (sextToU64 .u16 raw) := by
            rw [lo32_maskVal_eq_and]
            have hM32 : lo32 dstTy.mask = 0xFFFFFFFF := by
              cases dstTy <;> simp [IntTy.is64, IntTy.bitWidth, IntTy.mask] at h64f hGT16 ⊢ <;> rfl
            rw [hM32, u32_and_allOnes]
          have e01 := sym32ArenaExt_trans s0.1 s1.1
          refine ⟨[.load32 .half true aSym], [sv], e01, s1.2.1, rfl, rfl, ?_, ?_, ?_⟩
          · intro tail
            have hA1 := symValEq_append_effs (newVals := [sv]) (symValEq_ext e01 hAddr)
            exact .load32 effects.length .half true aSym [] mem mem fuel fuel raw hA1.1 (by decide)
              (by rw [hA1.2 tail]; exact hLoad) (hAtK sv tail) (.nil _ _ _)
          · rw [hLo32Eq]; exact hRawEq
          · rw [hi32_maskVal_non64 dstTy _ h64f]
            refine ⟨Nat.lt_of_lt_of_le s0.2.2.1 s1.1.1, fun tail => ?_⟩
            rw [evalSym32_ext s1.1 mb ps _ z0 s0.2.2.1, s0.2.2.2.2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨n1, rawId, hp1⟩ := pair_exists (arenaIntern32 n0 (.effLo effects.length))
        rw [hp1]; dsimp only
        have s1 : Sym32ArenaExt n0 n1 ∧ Sym32ArenaWF n1 ∧ rawId < n1.length ∧ n1[rawId]? = some (.effLo effects.length) := by
          have h := arenaIntern32_spec s0.2.1 (nd := .effLo effects.length) trivial
          rw [hp1] at h; exact h
        let sv : UInt32 × UInt32 := (rvLoadResult32 .half false raw, 0)
        have hLoaded : (if signed then maskVal dstTy (sextToU64 .u16 raw) else maskVal dstTy raw) = raw := by
          cases signed with
          | false => exact maskVal_widen_of_le .u16 dstTy raw hWLe hRawM
          | true =>
              simp only [↓reduceIte]
              have hbw16 : dstTy.bitWidth = 16 := by
                simp only [Bool.true_and, decide_eq_false_iff_not] at hSgn; omega
              have hEqW := maskVal_sextToU64_eq_of_eq_width .half dstTy raw (by decide)
                (by simpa [MemWidth.asIntTy, IntTy.bitWidth] using hbw16.symm)
              rw [show IntTy.u16 = MemWidth.half.asIntTy from rfl, hEqW]
              exact maskVal_widen_of_le .u16 dstTy raw hWLe hRawM
        have e01 := sym32ArenaExt_trans s0.1 s1.1
        refine ⟨[.load32 .half false aSym], [sv], e01, s1.2.1, rfl, rfl, ?_, ?_, ?_⟩
        · intro tail
          have hA1 := symValEq_append_effs (newVals := [sv]) (symValEq_ext e01 hAddr)
          exact .load32 effects.length .half false aSym [] mem mem fuel fuel raw hA1.1 (by decide)
            (by rw [hA1.2 tail]; exact hLoad) (hAtK sv tail) (.nil _ _ _)
        · rw [hLoaded]
          refine ⟨s1.2.2.1, fun tail => ?_⟩
          rw [evalSym32_effLo s1.2.2.2, List.getD, hAtK sv tail]
          exact rvLoadResult32_half_zext raw hRawM
        · rw [hLoaded, hi32_eq_zero_of_masked_non64 (ty := .u16) rfl hRawM]
          refine ⟨Nat.lt_of_lt_of_le s0.2.2.1 s1.1.1, fun tail => ?_⟩
          rw [evalSym32_ext s1.1 mb ps _ z0 s0.2.2.1, s0.2.2.2.2]
  | word =>
      have hRawM := memLoadLE_raw_masked hLoad
      simp only [MemWidth.asIntTy, MemWidth.bits] at hWLe ⊢
      have ⟨n1, rawId, hp1⟩ := pair_exists (arenaIntern32 n0 (.effLo effects.length))
      rw [hp1]; dsimp only
      have s1 : Sym32ArenaExt n0 n1 ∧ Sym32ArenaWF n1 ∧ rawId < n1.length ∧ n1[rawId]? = some (.effLo effects.length) := by
        have h := arenaIntern32_spec s0.2.1 (nd := .effLo effects.length) trivial
        rw [hp1] at h; exact h
      let sv : UInt32 × UInt32 := (rvLoadResult32 .word false raw, 0)
      have hRawEq : SymValEq n1 mb ps (effPrefix ++ [sv]) rawId (lo32 raw) := by
        refine ⟨s1.2.2.1, fun tail => ?_⟩
        rw [evalSym32_effLo s1.2.2.2, List.getD, hAtK sv tail]; rfl
      cases hSgn : (signed && dstTy.is64) with
      | true =>
        simp only [↓reduceIte]
        have ⟨hST, h64⟩ : signed = true ∧ dstTy.is64 = true := Bool.and_eq_true _ _ |>.mp hSgn
        subst hST
        have ⟨n2, c31, hp2⟩ := pair_exists (c32 n1 31); rw [hp2]; dsimp only
        have s2 := c32_step s1.2.1 31 hp2
        have ⟨n3, hiId, hp3⟩ := pair_exists (mkOp32 n2 .sra rawId c31); rw [hp3]; dsimp only
        have s3 := mkOp32_step s2.2.1 .sra (Nat.lt_of_lt_of_le s1.2.2.1 s2.1.1) s2.2.2.1 hp3
        have e03 := sym32ArenaExt_trans s0.1 (sym32ArenaExt_trans s1.1 (sym32ArenaExt_trans s2.1 s3.1))
        have hMaskId := maskVal_u64_id dstTy h64 (sextToU64 .u32 raw)
        refine ⟨[.load32 .word false aSym], [sv], e03, s3.2.1, rfl, rfl, ?_, ?_, ?_⟩
        · intro tail
          have hA3 := symValEq_append_effs (newVals := [sv]) (symValEq_ext e03 hAddr)
          exact .load32 effects.length .word false aSym [] mem mem fuel fuel raw hA3.1 (by decide)
            (by rw [hA3.2 tail]; exact hLoad) (hAtK sv tail) (.nil _ _ _)
        · simp only [↓reduceIte]; rw [hMaskId, lo32_sextToU64_word]; exact symValEq_ext (sym32ArenaExt_trans s2.1 s3.1) hRawEq
        · simp only [↓reduceIte]; rw [hMaskId]
          refine ⟨s3.2.2.1, fun tail => ?_⟩
          rw [s3.2.2.2, evalRvAlu, evalSym32_ext s2.1 mb ps _ rawId s1.2.2.1, hRawEq.2 tail, s2.2.2.2.2,
            ← lo32_sextToU64_word raw]
          exact sra32_lo32_sextToU64 .word raw (by decide)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hLoaded : (if signed then maskVal dstTy (sextToU64 .u32 raw) else maskVal dstTy raw) = raw := by
          cases signed with
          | false => exact maskVal_widen_of_le .u32 dstTy raw hWLe hRawM
          | true =>
              simp only [↓reduceIte]
              have h64f : dstTy.is64 = false := by simpa using hSgn
              have hbw32 : dstTy.bitWidth = 32 := by
                cases dstTy <;> simp [IntTy.is64, IntTy.bitWidth] at h64f hWLe ⊢
              have hEqW := maskVal_sextToU64_eq_of_eq_width .word dstTy raw (by decide)
                (by simpa [MemWidth.asIntTy, IntTy.bitWidth] using hbw32.symm)
              rw [show IntTy.u32 = MemWidth.word.asIntTy from rfl, hEqW]
              exact maskVal_widen_of_le .u32 dstTy raw hWLe hRawM
        have e01 := sym32ArenaExt_trans s0.1 s1.1
        refine ⟨[.load32 .word false aSym], [sv], e01, s1.2.1, rfl, rfl, ?_, ?_, ?_⟩
        · intro tail
          have hA1 := symValEq_append_effs (newVals := [sv]) (symValEq_ext e01 hAddr)
          exact .load32 effects.length .word false aSym [] mem mem fuel fuel raw hA1.1 (by decide)
            (by rw [hA1.2 tail]; exact hLoad) (hAtK sv tail) (.nil _ _ _)
        · rw [hLoaded]; exact hRawEq
        · rw [hLoaded, hi32_eq_zero_of_masked_non64 (ty := .u32) rfl hRawM]
          refine ⟨Nat.lt_of_lt_of_le s0.2.2.1 s1.1.1, fun tail => ?_⟩
          rw [evalSym32_ext s1.1 mb ps _ z0 s0.2.2.1, s0.2.2.2.2]
  | dword =>
      simp only [MemWidth.asIntTy, MemWidth.bits] at hWLe ⊢
      have h64 : dstTy.is64 = true := by cases dstTy <;> simp [IntTy.is64, IntTy.bitWidth] at hWLe ⊢
      have hLoaded : (if signed then maskVal dstTy (sextToU64 .u64 raw) else maskVal dstTy raw) = raw := by
        cases signed with
        | false => exact maskVal_u64_id dstTy h64 raw
        | true =>
            simp only [↓reduceIte]
            have hSext64 : sextToU64 .u64 raw = raw := by
              unfold sextToU64; simp only [IntTy.mask]
              have hm : raw &&& 0xFFFFFFFFFFFFFFFF = raw := maskVal_u64_id .u64 rfl raw
              have hnot : ~~~(0xFFFFFFFFFFFFFFFF : UInt64) = 0 := by decide
              simp only [hm, hnot]; split <;> simp
            rw [hSext64]; exact maskVal_u64_id dstTy h64 raw
      rcases memLoadLE_dword_split hMemLen hLoad with ⟨rawLo, rawHi, hLoLd, hHiLd, hLoEq, hHiEq⟩
      have ⟨n1, c4, hp1⟩ := pair_exists (c32 n0 4); rw [hp1]; dsimp only
      have s1 := c32_step s0.2.1 4 hp1
      have ⟨n2, addrHi, hp2⟩ := pair_exists (mkOp32 n1 .add aSym c4); rw [hp2]; dsimp only
      have s2 := mkOp32_step s1.2.1 .add (Nat.lt_of_lt_of_le hAddr0.1 s1.1.1) s1.2.2.1 hp2
      have ⟨n3, loId, hp3⟩ := pair_exists (arenaIntern32 n2 (.effLo effects.length))
      rw [hp3]; dsimp only
      have s3 : Sym32ArenaExt n2 n3 ∧ Sym32ArenaWF n3 ∧ loId < n3.length ∧ n3[loId]? = some (.effLo effects.length) := by
        have h := arenaIntern32_spec s2.2.1 (nd := .effLo effects.length) trivial
        rw [hp3] at h; exact h
      have hLen1 : (effects ++ [MachEffect.load32 .word false aSym]).length = effects.length + 1 := by simp
      have ⟨n4, hiId, hp4⟩ := pair_exists (arenaIntern32 n3 (.effLo (effects ++ [MachEffect.load32 .word false aSym]).length))
      rw [hp4]; dsimp only
      have s4 : Sym32ArenaExt n3 n4 ∧ Sym32ArenaWF n4 ∧ hiId < n4.length ∧
          n4[hiId]? = some (.effLo (effects.length + 1)) := by
        have h := arenaIntern32_spec s3.2.1 (nd := .effLo (effects ++ [MachEffect.load32 .word false aSym]).length) trivial
        rw [hp4, hLen1] at h; exact h
      have e04 := sym32ArenaExt_trans s0.1 (sym32ArenaExt_trans s1.1 (sym32ArenaExt_trans s2.1 (sym32ArenaExt_trans s3.1 s4.1)))
      let sv0 : UInt32 × UInt32 := (rvLoadResult32 .word false rawLo, 0)
      let sv1 : UInt32 × UInt32 := (rvLoadResult32 .word false rawHi, 0)
      have hAt0 : ∀ tail, ((effPrefix ++ [sv0, sv1]) ++ tail)[effects.length]? = some sv0 := by
        intro tail; rw [List.append_assoc, ← hEffLen]; simp
      have hAt1 : ∀ tail, ((effPrefix ++ [sv0, sv1]) ++ tail)[effects.length + 1]? = some sv1 := by
        intro tail; rw [List.append_assoc, ← hEffLen]; simp
      refine ⟨[.load32 .word false aSym, .load32 .word false addrHi], [sv0, sv1],
        e04, s4.2.1, by simp [List.append_assoc], rfl, ?_, ?_, ?_⟩
      · intro tail
        have hA4 := symValEq_append_effs (newVals := [sv0, sv1]) (symValEq_ext e04 hAddr)
        have hAddrHi4 : evalSym32 n4 mb ps ((effPrefix ++ [sv0, sv1]) ++ tail) addrHi = addr + 4 := by
          rw [evalSym32_ext (sym32ArenaExt_trans s3.1 s4.1) mb ps _ addrHi s2.2.2.1, s2.2.2.2, evalRvAlu,
            evalSym32_ext s1.1 mb ps _ aSym hAddr0.1,
            (symValEq_append_effs (newVals := [sv0, sv1]) hAddr0).2 tail, s1.2.2.2.2]
        exact .load32 effects.length .word false aSym [.load32 .word false addrHi] mem mem fuel fuel rawLo
          hA4.1 (by decide) (by rw [hA4.2 tail]; exact hLoLd) (hAt0 tail)
          (.load32 (effects.length + 1) .word false addrHi [] mem mem fuel fuel rawHi
            (Nat.lt_of_lt_of_le s2.2.2.1 (sym32ArenaExt_trans s3.1 s4.1).1) (by decide)
            (by rw [hAddrHi4]; exact hHiLd) (hAt1 tail) (.nil _ _ _))
      · rw [hLoaded, hLoEq]
        refine ⟨Nat.lt_of_lt_of_le s3.2.2.1 s4.1.1, fun tail => ?_⟩
        rw [evalSym32_ext s4.1 mb ps _ loId s3.2.2.1, evalSym32_effLo s3.2.2.2, List.getD, hAt0 tail]; rfl
      · rw [hLoaded, hHiEq]
        refine ⟨s4.2.2.1, fun tail => ?_⟩
        rw [evalSym32_effLo s4.2.2.2, List.getD, hAt1 tail]; rfl

/-- Symbolic-to-concrete SSA environment invariant within a basic block. -/
structure SymEnvRel (f : FunctionV2) (nodes : List Sym32) (mb : UInt32) (ps : List UInt64)
    (effPrefix : List (UInt32 × UInt32)) (vlo vhi : List Nat) (vdef defB : List Bool)
    (env : List UInt64) : Prop where
  lenLo  : vlo.length = f.valueTypes.length
  lenHi  : vhi.length = f.valueTypes.length
  lenDef : vdef.length = f.valueTypes.length
  lenEnv : env.length = f.valueTypes.length
  defEq  : vdef = defB
  vals   : ∀ (v : Nat), defB[v]? = some true →
    ∃ ty val lo hi,
      f.valueTypes[v]? = some ty ∧
      env[v]? = some val ∧
      vlo[v]? = some lo ∧
      vhi[v]? = some hi ∧
      maskVal ty val = val ∧
      SymValEq nodes mb ps effPrefix lo (lo32 val) ∧
      SymValEq nodes mb ps effPrefix hi (hi32 val)

theorem symEnvRel_ext {f : FunctionV2} {n1 n2 : List Sym32} (hExt : Sym32ArenaExt n1 n2)
    {mb : UInt32} {ps : List UInt64} {effPrefix : List (UInt32 × UInt32)}
    {vlo vhi : List Nat} {vdef defB : List Bool} {env : List UInt64}
    (h : SymEnvRel f n1 mb ps effPrefix vlo vhi vdef defB env) :
    SymEnvRel f n2 mb ps effPrefix vlo vhi vdef defB env :=
  { lenLo := h.lenLo, lenHi := h.lenHi, lenDef := h.lenDef, lenEnv := h.lenEnv, defEq := h.defEq
    vals := fun v hv => by
      rcases h.vals v hv with ⟨ty, val, lo, hi, hty, henv, hlo, hhi, hm, hslo, hshi⟩
      exact ⟨ty, val, lo, hi, hty, henv, hlo, hhi, hm, symValEq_ext hExt hslo, symValEq_ext hExt hshi⟩ }

theorem symEnvRel_append_effs {f : FunctionV2} {nodes : List Sym32}
    {mb : UInt32} {ps : List UInt64} {effPrefix newVals : List (UInt32 × UInt32)}
    {vlo vhi : List Nat} {vdef defB : List Bool} {env : List UInt64}
    (h : SymEnvRel f nodes mb ps effPrefix vlo vhi vdef defB env) :
    SymEnvRel f nodes mb ps (effPrefix ++ newVals) vlo vhi vdef defB env :=
  { lenLo := h.lenLo, lenHi := h.lenHi, lenDef := h.lenDef, lenEnv := h.lenEnv, defEq := h.defEq
    vals := fun v hv => by
      rcases h.vals v hv with ⟨ty, val, lo, hi, hty, henv, hlo, hhi, hm, hslo, hshi⟩
      exact ⟨ty, val, lo, hi, hty, henv, hlo, hhi, hm, symValEq_append_effs hslo, symValEq_append_effs hshi⟩ }

theorem symEnvRel_set {f : FunctionV2} {nodes : List Sym32}
    {mb : UInt32} {ps : List UInt64} {effPrefix : List (UInt32 × UInt32)}
    {vlo vhi : List Nat} {vdef defB : List Bool} {env : List UInt64}
    (h : SymEnvRel f nodes mb ps effPrefix vlo vhi vdef defB env)
    {dst lo hi : Nat} {ty : IntTy} {val : UInt64}
    (hdst : dst < f.valueTypes.length)
    (hty : f.valueTypes[dst]? = some ty)
    (hm : maskVal ty val = val)
    (hslo : SymValEq nodes mb ps effPrefix lo (lo32 val))
    (hshi : SymValEq nodes mb ps effPrefix hi (hi32 val)) :
    SymEnvRel f nodes mb ps effPrefix (vlo.set dst lo) (vhi.set dst hi)
      (vdef.set dst true) (defB.set dst true) (env.set dst val) := by
  have hLenB : defB.length = f.valueTypes.length := by rw [← h.defEq, h.lenDef]
  refine
    { lenLo := by simp [h.lenLo]
      lenHi := by simp [h.lenHi]
      lenDef := by simp [h.lenDef]
      lenEnv := by simp [h.lenEnv]
      defEq := by rw [h.defEq]
      vals := fun v hv => ?_ }
  by_cases heq : v = dst
  · subst heq
    have hE := h.lenEnv; have hL := h.lenLo; have hH := h.lenHi
    refine ⟨ty, val, lo, hi, hty, ?_, ?_, ?_, hm, hslo, hshi⟩
    · rw [List.getElem?_set_self (by omega)]
    · rw [List.getElem?_set_self (by omega)]
    · rw [List.getElem?_set_self (by omega)]
  · rw [List.getElem?_set_ne (Ne.symm heq)] at hv
    rcases h.vals v hv with ⟨ty', val', lo', hi', hty', henv', hlo', hhi', hm', hslo', hshi'⟩
    refine ⟨ty', val', lo', hi', hty', ?_, ?_, ?_, hm', hslo', hshi'⟩
    · rw [List.getElem?_set_ne (Ne.symm heq)]; exact henv'
    · rw [List.getElem?_set_ne (Ne.symm heq)]; exact hlo'
    · rw [List.getElem?_set_ne (Ne.symm heq)]; exact hhi'

/-- Parameter binding simulation for `bindIrBlockParams` vs `bindParams`. -/
private theorem bindIrBlockParams_go_sim (f : FunctionV2) (mb : UInt32) (psAll : List UInt64) :
    ∀ (params : List Nat) (vals : List UInt64) (idx : Nat)
      (nodes nEnd : List Sym32) (vlo vhi vloEnd vhiEnd : List Nat)
      (vdef defG defB defGEnd defBEnd vdefEnd : List Bool) (env envEnd : List UInt64),
      Sym32ArenaWF nodes →
      SymEnvRel f nodes mb psAll [] vlo vhi vdef defB env →
      vals.length = params.length →
      (∀ j < params.length, psAll[idx + j]? = vals[j]?) →
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy), params[j]? = some p → vals[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v) →
      validateBlockParams f.valueTypes.length params defG defB = some (defGEnd, defBEnd) →
      bindParams.go f.valueTypes params vals env = .ok envEnd →
      bindIrBlockParams f nodes params idx vlo vhi vdef = some (nEnd, vloEnd, vhiEnd, vdefEnd) →
      Sym32ArenaExt nodes nEnd ∧ Sym32ArenaWF nEnd ∧
      SymEnvRel f nEnd mb psAll [] vloEnd vhiEnd vdefEnd defBEnd envEnd := by
  intro params
  induction params with
  | nil =>
      intro vals idx nodes nEnd vlo vhi vloEnd vhiEnd vdef defG defB defGEnd defBEnd vdefEnd env envEnd
        hWF hRel hLen _ _ hVal hBp hIr
      cases vals with
      | nil =>
          simp only [validateBlockParams, Option.some.injEq, Prod.mk.injEq] at hVal
          rcases hVal with ⟨_, rfl⟩
          simp only [bindParams.go, Except.ok.injEq] at hBp; subst hBp
          simp only [bindIrBlockParams, Option.some.injEq, Prod.mk.injEq] at hIr
          rcases hIr with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨sym32ArenaExt_refl nodes, hWF, hRel⟩
      | cons _ _ => simp at hLen
  | cons p rest ih =>
      intro vals idx nodes nEnd vlo vhi vloEnd vhiEnd vdef defG defB defGEnd defBEnd vdefEnd env envEnd
        hWF hRel hLen hSlice hMasked hVal hBp hIr
      cases vals with
      | nil => simp at hLen
      | cons v vs =>
          simp only [validateBlockParams] at hVal
          split at hVal
          · cases hVal
          · cases hdg : defG[p]? with
            | none => simp [hdg] at hVal
            | some b =>
                cases b with
                | true => simp [hdg] at hVal
                | false =>
                    simp only [hdg] at hVal
                    simp only [bindParams.go] at hBp
                    split at hBp
                    · rename_i hpEnv
                      have hpLt : p < f.valueTypes.length := by rw [← hRel.lenEnv]; exact hpEnv
                      cases hty : f.valueTypes[p]? with
                      | none => simp [hty] at hBp
                      | some ty =>
                          simp only [hty] at hBp
                          simp only [bindIrBlockParams, hRel.lenLo, hRel.lenHi, hRel.lenDef, hpLt,
                            decide_true, Bool.and_self, ↓reduceIte, hty] at hIr
                          have ⟨n1, loId, hp1⟩ := pair_exists (arenaIntern32 nodes (.paramLo idx))
                          rw [hp1] at hIr; dsimp only at hIr
                          have s1 : Sym32ArenaExt nodes n1 ∧ Sym32ArenaWF n1 ∧ loId < n1.length ∧ n1[loId]? = some (.paramLo idx) := by
                            have h := arenaIntern32_spec hWF (nd := .paramLo idx) trivial
                            rw [hp1] at h; exact h
                          have hvMask : maskVal ty v = v := hMasked 0 p v ty rfl rfl hty
                          have hAtIdx : psAll[idx]? = some v := by
                            have := hSlice 0 (by simp); simpa using this
                          have hLoEq : SymValEq n1 mb psAll [] loId (lo32 v) := by
                            refine ⟨s1.2.2.1, fun tail => ?_⟩
                            rw [evalSym32_paramLo s1.2.2.2, List.getD, hAtIdx]; rfl
                          have hStep : ∃ n2 hiId,
                              (if ty.is64 then arenaIntern32 n1 (.paramHi idx) else c32 n1 0) = (n2, hiId) ∧
                              Sym32ArenaExt n1 n2 ∧ Sym32ArenaWF n2 ∧
                              SymValEq n2 mb psAll [] hiId (hi32 v) := by
                            cases h64 : ty.is64 with
                            | true =>
                                simp only [↓reduceIte]
                                have ⟨n2, hiId, hp2⟩ := pair_exists (arenaIntern32 n1 (.paramHi idx))
                                have s2 : Sym32ArenaExt n1 n2 ∧ Sym32ArenaWF n2 ∧ hiId < n2.length ∧ n2[hiId]? = some (.paramHi idx) := by
                                  have h := arenaIntern32_spec s1.2.1 (nd := .paramHi idx) trivial
                                  rw [hp2] at h; exact h
                                refine ⟨n2, hiId, hp2, s2.1, s2.2.1, s2.2.2.1, fun tail => ?_⟩
                                rw [evalSym32_paramHi s2.2.2.2, List.getD, hAtIdx]; rfl
                            | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte]
                                have ⟨n2, hiId, hp2⟩ := pair_exists (c32 n1 0)
                                have s2 := c32_step s1.2.1 0 hp2
                                refine ⟨n2, hiId, hp2, s2.1, s2.2.1, s2.2.2.1, fun tail => ?_⟩
                                rw [s2.2.2.2.2, hi32_eq_zero_of_masked_non64 h64 hvMask]
                          rcases hStep with ⟨n2, hiId, hp2, e12, wf2, hHiEq⟩
                          rw [hp2] at hIr; dsimp only at hIr
                          rw [hvMask] at hBp
                          have hRel2 := symEnvRel_set (symEnvRel_ext (sym32ArenaExt_trans s1.1 e12) hRel)
                            hpLt hty hvMask (symValEq_ext e12 hLoEq) hHiEq
                          have hRec := ih vs (idx + 1) n2 nEnd (vlo.set p loId) (vhi.set p hiId)
                            vloEnd vhiEnd (vdef.set p true) (defG.set p true) (defB.set p true)
                            defGEnd defBEnd vdefEnd (env.set p v) envEnd wf2 hRel2
                            (by simp at hLen; omega)
                            (fun j hj => by
                              have := hSlice (j + 1) (by simp; omega)
                              simpa [Nat.add_assoc, Nat.add_comm 1] using this)
                            (fun j p' v' ty' hp' hv' hty' => hMasked (j + 1) p' v' ty' hp' hv' hty')
                            hVal hBp hIr
                          exact ⟨sym32ArenaExt_trans (sym32ArenaExt_trans s1.1 e12) hRec.1, hRec.2.1, hRec.2.2⟩
                    · cases hBp

theorem bindIrBlockParams_sim {f : FunctionV2} {params : List Nat} {vals : List UInt64}
    {defG defG1 defB1 : List Bool} {env0 : List UInt64}
    {n1 : List Sym32} {vlo1 vhi1 : List Nat} {vdef1 : List Bool} {mb : UInt32}
    (hMasked : ∀ (j p : Nat) (v : UInt64) (ty : IntTy), params[j]? = some p → vals[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v)
    (hVal : validateBlockParams f.valueTypes.length params defG (List.replicate f.valueTypes.length false) = some (defG1, defB1))
    (hBp : bindParams f.valueTypes.length f.valueTypes params vals = .ok env0)
    (hIr : bindIrBlockParams f [] params 0
      (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length 0)
      (List.replicate f.valueTypes.length false) = some (n1, vlo1, vhi1, vdef1)) :
    Sym32ArenaWF n1 ∧ SymEnvRel f n1 mb vals [] vlo1 vhi1 vdef1 defB1 env0 := by
  unfold bindParams at hBp
  split at hBp
  · cases hBp
  · rename_i hne
    have hLen : vals.length = params.length := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne; exact hne.symm
    have hInitRel : SymEnvRel f [] mb vals [] (List.replicate f.valueTypes.length 0)
        (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length false)
        (List.replicate f.valueTypes.length false) (List.replicate f.valueTypes.length 0) :=
      { lenLo := by simp, lenHi := by simp, lenDef := by simp, lenEnv := by simp, defEq := rfl
        vals := fun v hv => by
          by_cases hlt : v < f.valueTypes.length
          · simp [hlt] at hv
          · rw [List.getElem?_eq_none (by simp; omega)] at hv; cases hv }
    have hWF0 : Sym32ArenaWF [] := fun i _ _ _ h => by simp at h
    have h := bindIrBlockParams_go_sim f mb vals params vals 0 [] n1
      (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length 0)
      vlo1 vhi1 (List.replicate f.valueTypes.length false) defG
      (List.replicate f.valueTypes.length false) defG1 defB1 vdef1
      (List.replicate f.valueTypes.length 0) env0 hWF0 hInitRel hLen
      (fun j _ => by simp) hMasked hVal hBp hIr
    exact ⟨h.2.1, h.2.2⟩

/-- Helper relating `flattenCallArgs`, `gatherArgs`, `checkCallArgs`, and `flattenU64Args`. -/
private theorem flattenCallArgs_sim {f cf : FunctionV2} {nodes : List Sym32} {mb : UInt32}
    {ps : List UInt64} {effPrefix : List (UInt32 × UInt32)}
    {vlo vhi : List Nat} {vdef defB : List Bool} {env : List UInt64}
    (hRel : SymEnvRel f nodes mb ps effPrefix vlo vhi vdef defB env) :
    ∀ (args cparams : List Nat) (callArgs : List UInt64) (flatArgs : List Nat),
      args.length = cparams.length →
      (args.zip cparams).all (fun (a, p) =>
        match defB[a]?, f.valueTypes[a]?, cf.valueTypes[p]? with
        | some true, some ta, some tp => ta == tp
        | _, _, _ => false) = true →
      gatherArgs env args = .ok callArgs →
      flattenCallArgs f vlo vhi vdef args = some flatArgs →
      callArgs.length = cparams.length ∧
      (∀ a ∈ flatArgs, a < nodes.length) ∧
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy), cparams[j]? = some p → callArgs[j]? = some v → cf.valueTypes[p]? = some ty → maskVal ty v = v) ∧
      (∀ tail, flattenU64Args cf cparams callArgs =
        flatArgs.map (evalSym32 nodes mb ps (effPrefix ++ tail))) := by
  intro args
  induction args with
  | nil =>
      intro cparams callArgs flatArgs hLen _ hG hF
      cases cparams with
      | nil =>
          simp only [gatherArgs, Except.ok.injEq] at hG; subst hG
          simp only [flattenCallArgs, Option.some.injEq] at hF; subst hF
          exact ⟨rfl, (fun _ h => by cases h), (fun _ _ _ _ h => by simp at h), fun _ => rfl⟩
      | cons _ _ => simp at hLen
  | cons a rest ih =>
      intro cparams callArgs flatArgs hLen hAll hG hF
      cases cparams with
      | nil => simp at hLen
      | cons cp crest =>
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
          rcases hAll with ⟨hPair, hAllRest⟩
          cases hda : defB[a]? with
          | none => simp [hda] at hPair
          | some b =>
              cases b with
              | false => simp [hda] at hPair
              | true =>
                  rcases hRel.vals a hda with ⟨ta, va, lo, hi, hta, hva, hlo, hhi, hma, hslo, hshi⟩
                  simp only [hda, hta] at hPair
                  cases htp : cf.valueTypes[cp]? with
                  | none => simp [htp] at hPair
                  | some tp =>
                      simp only [htp, beq_iff_eq] at hPair; subst hPair
                      simp only [gatherArgs, hva] at hG
                      cases hGR : gatherArgs env rest with
                      | error e => simp [hGR] at hG
                      | ok restVals =>
                          simp only [hGR, Except.ok.injEq] at hG; subst hG
                          have hvda : vdef[a]? = some true := by rw [hRel.defEq]; exact hda
                          simp only [flattenCallArgs, hta, hlo, hhi, hvda] at hF
                          cases hFR : flattenCallArgs f vlo vhi vdef rest with
                          | none => simp [hFR] at hF
                          | some flatRest =>
                              simp only [hFR, Option.some.injEq] at hF; subst hF
                              have hRec := ih crest restVals flatRest (by simp at hLen; omega) hAllRest hGR hFR
                              refine ⟨by simp [hRec.1], ?_, ?_, ?_⟩
                              · intro x hx
                                cases h64 : ta.is64 with
                                | true =>
                                    simp only [h64, ↓reduceIte, List.mem_cons] at hx
                                    rcases hx with rfl | rfl | hr
                                    · exact hslo.1
                                    · exact hshi.1
                                    · exact hRec.2.1 x hr
                                | false =>
                                    simp only [h64, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
                                    rcases hx with rfl | hr
                                    · exact hslo.1
                                    · exact hRec.2.1 x hr
                              · intro j p v ty hp hv hty
                                cases j with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hv
                                    subst hp; subst hv; rw [htp] at hty; cases hty; exact hma
                                | succ j' => exact hRec.2.2.1 j' p v ty hp hv hty
                              · intro tail
                                simp only [flattenU64Args, htp]
                                cases h64 : ta.is64 with
                                | true =>
                                    simp only [↓reduceIte, List.map_cons, hslo.2 tail, hshi.2 tail, hRec.2.2.2 tail]
                                | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, hslo.2 tail, hRec.2.2.2 tail]

/-- Helper relating `gatherEdgePairs`, `gatherArgs`, and `checkEdgeArgs`. -/
private theorem gatherEdgePairs_sim {f : FunctionV2} {nodes : List Sym32} {mb : UInt32}
    {ps : List UInt64} {effPrefix : List (UInt32 × UInt32)}
    {vlo vhi : List Nat} {vdef defB : List Bool} {env : List UInt64}
    (hRel : SymEnvRel f nodes mb ps effPrefix vlo vhi vdef defB env) :
    ∀ (args tparams : List Nat) (nextArgs : List UInt64) (pairs : List (Nat × Nat)),
      args.length = tparams.length →
      (args.zip tparams).all (fun (a, p) =>
        match defB[a]?, f.valueTypes[a]?, f.valueTypes[p]? with
        | some true, some ta, some tp => ta == tp
        | _, _, _ => false) = true →
      gatherArgs env args = .ok nextArgs →
      gatherEdgePairs vlo vhi vdef args = some pairs →
      nextArgs.length = tparams.length ∧
      pairs.length = nextArgs.length ∧
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy), tparams[j]? = some p → nextArgs[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v) ∧
      (∀ (j : Nat) (v : UInt64) (lo hi : Nat), nextArgs[j]? = some v → pairs[j]? = some (lo, hi) →
        SymValEq nodes mb ps effPrefix lo (lo32 v) ∧ SymValEq nodes mb ps effPrefix hi (hi32 v)) := by
  intro args
  induction args with
  | nil =>
      intro tparams nextArgs pairs hLen _ hG hP
      cases tparams with
      | nil =>
          simp only [gatherArgs, Except.ok.injEq] at hG; subst hG
          simp only [gatherEdgePairs, Option.some.injEq] at hP; subst hP
          exact ⟨rfl, rfl, fun _ _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩
      | cons _ _ => simp at hLen
  | cons a rest ih =>
      intro tparams nextArgs pairs hLen hAll hG hP
      cases tparams with
      | nil => simp at hLen
      | cons tp trest =>
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
          rcases hAll with ⟨hPair, hAllRest⟩
          cases hda : defB[a]? with
          | none => simp [hda] at hPair
          | some b =>
              cases b with
              | false => simp [hda] at hPair
              | true =>
                  rcases hRel.vals a hda with ⟨ta, va, lo, hi, hta, hva, hlo, hhi, hma, hslo, hshi⟩
                  simp only [hda, hta] at hPair
                  cases htp : f.valueTypes[tp]? with
                  | none => simp [htp] at hPair
                  | some tpty =>
                      simp only [htp, beq_iff_eq] at hPair; subst hPair
                      simp only [gatherArgs, hva] at hG
                      cases hGR : gatherArgs env rest with
                      | error e => simp [hGR] at hG
                      | ok restVals =>
                          simp only [hGR, Except.ok.injEq] at hG; subst hG
                          have hvda : vdef[a]? = some true := by rw [hRel.defEq]; exact hda
                          simp only [gatherEdgePairs, hlo, hhi, hvda] at hP
                          cases hPR : gatherEdgePairs vlo vhi vdef rest with
                          | none => simp [hPR] at hP
                          | some pairRest =>
                              simp only [hPR, Option.some.injEq] at hP; subst hP
                              have hRec := ih trest restVals pairRest (by simp at hLen; omega) hAllRest hGR hPR
                              refine ⟨by simp [hRec.1], by simp [hRec.2.1], ?_, ?_⟩
                              · intro j p v ty hp hv hty
                                cases j with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hv
                                    subst hp; subst hv; rw [htp] at hty; cases hty; exact hma
                                | succ j' => exact hRec.2.2.1 j' p v ty hp hv hty
                              · intro j v lo' hi' hv hp
                                cases j with
                                | zero =>
                                    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hv hp
                                    rcases hp with ⟨rfl, rfl⟩; subst hv; exact ⟨hslo, hshi⟩
                                | succ j' => exact hRec.2.2.2 j' v lo' hi' hv hp

private theorem arenaIntern32_ext_pure (n : List Sym32) (nd : Sym32) :
    Sym32ArenaExt n (arenaIntern32 n nd).1 := by
  unfold arenaIntern32
  cases findSym32At n nd 0 with
  | some _ => exact sym32ArenaExt_refl n
  | none => exact ⟨by simp, fun i hi => by simp [List.getElem?_append_left hi]⟩

private theorem c32_ext_pure (n : List Sym32) (v : UInt32) : Sym32ArenaExt n (c32 n v).1 :=
  arenaIntern32_ext_pure n (.const v)

private theorem mkOp32Fuel_ext_pure : ∀ (fuel : Nat) (n : List Sym32) (op : RvAluOp) (lhs rhs : Nat),
    Sym32ArenaExt n (mkOp32Fuel fuel n op lhs rhs).1
  | 0, n, op, lhs, rhs => arenaIntern32_ext_pure n (.op op lhs rhs)
  | fuel + 1, n, op, lhs, rhs => by
      unfold mkOp32Fuel
      cases planOp32 n op lhs rhs with
      | existing _ => exact sym32ArenaExt_refl n
      | const c => exact arenaIntern32_ext_pure n (.const c)
      | reassocMem mb off add =>
          exact sym32ArenaExt_trans (mkOp32Fuel_ext_pure fuel n .add off add)
            (mkOp32Fuel_ext_pure fuel _ .add mb _)
      | reassocConst x sum =>
          exact sym32ArenaExt_trans (arenaIntern32_ext_pure n (.const sum))
            (mkOp32Fuel_ext_pure fuel _ .add x _)
      | node op' nl nr => exact arenaIntern32_ext_pure n (.op op' nl nr)

private theorem mkOp32_ext_pure (n : List Sym32) (op : RvAluOp) (lhs rhs : Nat) :
    Sym32ArenaExt n (mkOp32 n op lhs rhs).1 :=
  mkOp32Fuel_ext_pure _ n op lhs rhs

private theorem maskSym32_ext_pure (n : List Sym32) (ty : IntTy) (x : Nat) :
    Sym32ArenaExt n (maskSym32 n ty x).1 := by
  unfold maskSym32
  cases ty <;> try exact sym32ArenaExt_refl n
  all_goals dsimp only; exact sym32ArenaExt_trans (c32_ext_pure _ _) (mkOp32_ext_pure _ _ _ _)

private theorem sextSym32_ext_pure (n : List Sym32) (ty : IntTy) (x : Nat) :
    Sym32ArenaExt n (sextSym32 n ty x).1 := by
  unfold sextSym32
  cases ty <;> try exact sym32ArenaExt_refl n
  all_goals
    dsimp only
    exact sym32ArenaExt_trans (c32_ext_pure _ _)
      (sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _) (mkOp32_ext_pure _ _ _ _))

private theorem shiftMaskSym32_ext_pure (n : List Sym32) (ty : IntTy) (b : Nat) :
    Sym32ArenaExt n (shiftMaskSym32 n ty b).1 := by
  unfold shiftMaskSym32
  cases ty <;> try exact sym32ArenaExt_refl n
  all_goals dsimp only; exact sym32ArenaExt_trans (c32_ext_pure _ _) (mkOp32_ext_pure _ _ _ _)

private theorem lowerLt64Aux_ext_pure (n : List Sym32) (hiOp : RvAluOp) (one aLo aHi bLo bHi : Nat) :
    Sym32ArenaExt n (lowerLt64Aux n hiOp one aLo aHi bLo bHi).1 := by
  unfold lowerLt64Aux; dsimp only
  exact sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _)
    (sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _)
      (sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _)
        (sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _)
          (sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _)
            (mkOp32_ext_pure _ _ _ _)))))

private theorem lowerBinOpSym64_ext_pure (n : List Sym32) (op : BinOpV2) (aLo aHi bLo bHi : Nat) :
    Sym32ArenaExt n (lowerBinOpSym64 n op aLo aHi bLo bHi).1 := by
  unfold lowerBinOpSym64
  refine sym32ArenaExt_trans (sym32ArenaExt_trans (c32_ext_pure n 0) (c32_ext_pure (c32 n 0).1 1)) ?_
  cases op <;> dsimp only
  case add | sub | eq | ne =>
    exact sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _)
      (sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _)
        (sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _) (mkOp32_ext_pure _ _ _ _)))
  case and | or | xor =>
    exact sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _) (mkOp32_ext_pure _ _ _ _)
  case ltU | gtU | ltS | gtS =>
    exact lowerLt64Aux_ext_pure _ _ _ _ _ _ _
  case leU | geU | leS | geS =>
    exact sym32ArenaExt_trans (c32_ext_pure _ _)
      (sym32ArenaExt_trans (c32_ext_pure _ _)
        (sym32ArenaExt_trans (lowerLt64Aux_ext_pure _ _ _ _ _ _ _) (mkOp32_ext_pure _ _ _ _)))
  case shl | shrU =>
    have s2 := c32_ext_pure (c32 (c32 n 0).1 1).1 26
    have s3 := c32_ext_pure (c32 (c32 (c32 n 0).1 1).1 26).1 31
    have s4 := c32_ext_pure (c32 (c32 (c32 (c32 n 0).1 1).1 26).1 31).1 0xFFFFFFFF
    have hChain : ∀ {a b c : List Sym32}, Sym32ArenaExt a b → Sym32ArenaExt b c → Sym32ArenaExt a c :=
      fun h1 h2 => sym32ArenaExt_trans h1 h2
    refine hChain s2 (hChain s3 (hChain s4 ?_))
    have mStep : ∀ (m : List Sym32) (op : RvAluOp) (x y : Nat), Sym32ArenaExt m (mkOp32 m op x y).1 :=
      mkOp32_ext_pure
    apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _)
    apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _)
    apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _)
    apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _)
    apply hChain (mStep _ _ _ _); exact mStep _ _ _ _
  case shrS =>
    have s2 := c32_ext_pure (c32 (c32 n 0).1 1).1 26
    have s3 := c32_ext_pure (c32 (c32 (c32 n 0).1 1).1 26).1 31
    have s4 := c32_ext_pure (c32 (c32 (c32 (c32 n 0).1 1).1 26).1 31).1 0xFFFFFFFF
    have hChain : ∀ {a b c : List Sym32}, Sym32ArenaExt a b → Sym32ArenaExt b c → Sym32ArenaExt a c :=
      fun h1 h2 => sym32ArenaExt_trans h1 h2
    refine hChain s2 (hChain s3 (hChain s4 ?_))
    have mStep : ∀ (m : List Sym32) (op : RvAluOp) (x y : Nat), Sym32ArenaExt m (mkOp32 m op x y).1 :=
      mkOp32_ext_pure
    apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _)
    apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _)
    apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _)
    apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _)
    apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _); apply hChain (mStep _ _ _ _)
    apply hChain (mStep _ _ _ _); exact mStep _ _ _ _

private theorem lowerBinOpSym_ext_pure (n : List Sym32) (op : BinOpV2) (opTy : IntTy) (aLo aHi bLo bHi : Nat) :
    Sym32ArenaExt n (lowerBinOpSym n op opTy aLo aHi bLo bHi).1 := by
  unfold lowerBinOpSym
  by_cases h64 : opTy.is64 = true
  · simp only [h64, ↓reduceIte]; exact lowerBinOpSym64_ext_pure n op aLo aHi bLo bHi
  · simp only [h64, Bool.false_eq_true, ↓reduceIte]
    refine sym32ArenaExt_trans (sym32ArenaExt_trans (c32_ext_pure n 0) (c32_ext_pure (c32 n 0).1 1)) ?_
    cases op <;> dsimp only
    case add | sub =>
      exact sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _) (maskSym32_ext_pure _ _ _)
    case and | or | xor | ltU | gtU =>
      exact mkOp32_ext_pure _ _ _ _
    case shl =>
      exact sym32ArenaExt_trans (shiftMaskSym32_ext_pure _ _ _)
        (sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _) (maskSym32_ext_pure _ _ _))
    case shrU =>
      exact sym32ArenaExt_trans (shiftMaskSym32_ext_pure _ _ _) (mkOp32_ext_pure _ _ _ _)
    case shrS =>
      exact sym32ArenaExt_trans (sextSym32_ext_pure _ _ _)
        (sym32ArenaExt_trans (shiftMaskSym32_ext_pure _ _ _)
          (sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _) (maskSym32_ext_pure _ _ _)))
    case eq | ne | leU | geU =>
      exact sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _) (mkOp32_ext_pure _ _ _ _)
    case ltS | gtS =>
      exact sym32ArenaExt_trans (sextSym32_ext_pure _ _ _)
        (sym32ArenaExt_trans (sextSym32_ext_pure _ _ _) (mkOp32_ext_pure _ _ _ _))
    case leS | geS =>
      exact sym32ArenaExt_trans (sextSym32_ext_pure _ _ _)
        (sym32ArenaExt_trans (sextSym32_ext_pure _ _ _)
          (sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _) (mkOp32_ext_pure _ _ _ _)))

private theorem lowerCastSym_ext_pure (n : List Sym32) (op : CastOp) (srcTy dstTy : IntTy) (sLo sHi : Nat) :
    Sym32ArenaExt n (lowerCastSym n op srcTy dstTy sLo sHi).1 := by
  unfold lowerCastSym; dsimp only
  refine sym32ArenaExt_trans (c32_ext_pure n 0) ?_
  cases op <;> dsimp only
  · exact sym32ArenaExt_refl _
  · by_cases hd : dstTy.is64 = true
    · simp only [hd, ↓reduceIte]
      exact sym32ArenaExt_trans (sextSym32_ext_pure _ _ _)
        (sym32ArenaExt_trans (c32_ext_pure _ _) (mkOp32_ext_pure _ _ _ _))
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      exact sym32ArenaExt_trans (sextSym32_ext_pure _ _ _) (maskSym32_ext_pure _ _ _)
  · exact maskSym32_ext_pure _ _ _
  · cases dstTy.is64 <;> exact sym32ArenaExt_refl _

private theorem irLowerLoad_ext_pure (n : List Sym32) (w : MemWidth) (signed : Bool) (dstTy : IntTy)
    (addrSym : Nat) (effs : List MachEffect) :
    Sym32ArenaExt n (irLowerLoad n w signed dstTy addrSym effs).1 ∧
    ∃ newEffs, (irLowerLoad n w signed dstTy addrSym effs).2.1 = effs ++ newEffs := by
  unfold irLowerLoad
  cases w <;> dsimp only
  · by_cases h1 : (signed && decide (dstTy.bitWidth > 8)) = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : dstTy.is64 = true
      · simp only [h2, ↓reduceIte]
        exact ⟨sym32ArenaExt_trans (c32_ext_pure _ _)
          (sym32ArenaExt_trans (arenaIntern32_ext_pure _ _)
            (sym32ArenaExt_trans (c32_ext_pure _ _) (mkOp32_ext_pure _ _ _ _))), [_], rfl⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨sym32ArenaExt_trans (c32_ext_pure _ _)
          (sym32ArenaExt_trans (arenaIntern32_ext_pure _ _) (maskSym32_ext_pure _ _ _)), [_], rfl⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      exact ⟨sym32ArenaExt_trans (c32_ext_pure _ _) (arenaIntern32_ext_pure _ _), [_], rfl⟩
  · by_cases h1 : (signed && decide (dstTy.bitWidth > 16)) = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : dstTy.is64 = true
      · simp only [h2, ↓reduceIte]
        exact ⟨sym32ArenaExt_trans (c32_ext_pure _ _)
          (sym32ArenaExt_trans (arenaIntern32_ext_pure _ _)
            (sym32ArenaExt_trans (c32_ext_pure _ _) (mkOp32_ext_pure _ _ _ _))), [_], rfl⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨sym32ArenaExt_trans (c32_ext_pure _ _) (arenaIntern32_ext_pure _ _), [_], rfl⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      exact ⟨sym32ArenaExt_trans (c32_ext_pure _ _) (arenaIntern32_ext_pure _ _), [_], rfl⟩
  · by_cases h2 : (signed && dstTy.is64) = true
    · simp only [h2, ↓reduceIte]
      exact ⟨sym32ArenaExt_trans (c32_ext_pure _ _)
        (sym32ArenaExt_trans (arenaIntern32_ext_pure _ _)
          (sym32ArenaExt_trans (c32_ext_pure _ _) (mkOp32_ext_pure _ _ _ _))), [_], rfl⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨sym32ArenaExt_trans (c32_ext_pure _ _) (arenaIntern32_ext_pure _ _), [_], rfl⟩
  · refine ⟨sym32ArenaExt_trans (c32_ext_pure _ _)
      (sym32ArenaExt_trans (c32_ext_pure _ _)
        (sym32ArenaExt_trans (mkOp32_ext_pure _ _ _ _)
          (sym32ArenaExt_trans (arenaIntern32_ext_pure _ _) (arenaIntern32_ext_pure _ _)))),
      [.load32 .word false addrSym,
       .load32 .word false (mkOp32 (c32 (c32 n 0).1 4).1 .add addrSym (c32 (c32 n 0).1 4).2).2],
      by simp [List.append_assoc]⟩

private theorem irLowerOneInstr_ext_effs {m : ModuleV2} {f : FunctionV2}
    {n n1 : List Sym32} {vlo vhi vlo1 vhi1 : List Nat} {vdef vdef1 : List Bool}
    {effs effs1 : List MachEffect} {instr : InstrV2}
    (h : irLowerOneInstr m f n vlo vhi vdef effs instr = some (n1, vlo1, vhi1, vdef1, effs1)) :
    Sym32ArenaExt n n1 ∧ ∃ newEffs, effs1 = effs ++ newEffs := by
  unfold irLowerOneInstr at h; dsimp only at h
  cases instr with
  | const dst ty val =>
      by_cases hd : (dst < vlo.length && dst < vhi.length && dst < vdef.length) = true
      · simp only [hd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _, _, _, rfl⟩
        exact ⟨sym32ArenaExt_trans (c32_ext_pure _ _) (sym32ArenaExt_trans (c32_ext_pure _ _) (c32_ext_pure _ _)), [], by simp⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | copy dst src =>
      by_cases hd : (dst < vlo.length && dst < vhi.length && dst < vdef.length) = true
      · simp only [hd, ↓reduceIte] at h
        cases hv1 : vlo[src]? <;> cases hv2 : vhi[src]? <;> cases hv3 : vdef[src]? <;> simp [hv1, hv2, hv3] at h
        case some.some.some lo hi b =>
          cases b <;> simp at h
          rcases h with ⟨rfl, _, _, _, rfl⟩
          exact ⟨c32_ext_pure _ _, [], by simp⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | binary dst op opTy lhs rhs =>
      by_cases hd : (dst < vlo.length && dst < vhi.length && dst < vdef.length) = true
      · simp only [hd, ↓reduceIte] at h
        cases h1 : vlo[lhs]? <;> cases h2 : vhi[lhs]? <;> cases h3 : vdef[lhs]? <;>
        cases h4 : vlo[rhs]? <;> cases h5 : vhi[rhs]? <;> cases h6 : vdef[rhs]? <;>
        simp [h1, h2, h3, h4, h5, h6] at h
        case some.some.some.some.some.some alo ahi bl blo bhi br =>
          cases bl <;> cases br <;> simp at h
          rcases h with ⟨rfl, _, _, _, rfl⟩
          exact ⟨sym32ArenaExt_trans (c32_ext_pure _ _) (lowerBinOpSym_ext_pure _ _ _ _ _ _ _), [], by simp⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | cast dst op srcTy dstTy src =>
      by_cases hd : (dst < vlo.length && dst < vhi.length && dst < vdef.length) = true
      · simp only [hd, ↓reduceIte] at h
        cases h1 : vlo[src]? <;> cases h2 : vhi[src]? <;> cases h3 : vdef[src]? <;> simp [h1, h2, h3] at h
        case some.some.some slo shi b =>
          cases b <;> simp at h
          rcases h with ⟨rfl, _, _, _, rfl⟩
          exact ⟨sym32ArenaExt_trans (c32_ext_pure _ _) (lowerCastSym_ext_pure _ _ _ _ _ _), [], by simp⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | load dst w signed dstTy addr =>
      by_cases hd : (dst < vlo.length && dst < vhi.length && dst < vdef.length) = true
      · simp only [hd, ↓reduceIte] at h
        cases h1 : vlo[addr]? <;> cases h2 : vdef[addr]? <;> simp [h1, h2] at h
        case some.some aSym b =>
          cases b <;> simp at h
          rcases h with ⟨rfl, _, _, _, rfl⟩
          have hld := irLowerLoad_ext_pure (c32 n 0).1 w signed dstTy aSym effs
          exact ⟨sym32ArenaExt_trans (c32_ext_pure _ _) hld.1, hld.2⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | store w addr val =>
      cases h1 : vlo[addr]? <;> cases h2 : vdef[addr]? <;>
      cases h3 : vlo[val]? <;> cases h4 : vhi[val]? <;> cases h5 : vdef[val]? <;>
      simp [h1, h2, h3, h4, h5] at h
      case some.some.some.some.some aSym ba vloSym vhiSym bv =>
        cases ba <;> cases bv <;> simp at h
        cases w with
        | byte | half | word =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _, _, _, rfl⟩
            exact ⟨c32_ext_pure _ _, [_], rfl⟩
        | dword =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _, _, _, rfl⟩
            exact ⟨sym32ArenaExt_trans (c32_ext_pure _ _) (sym32ArenaExt_trans (c32_ext_pure _ _) (mkOp32_ext_pure _ _ _ _)),
              [.store32 .word aSym vloSym,
               .store32 .word (mkOp32 (c32 (c32 n 0).1 4).1 .add aSym (c32 (c32 n 0).1 4).2).2 vhiSym],
              by simp⟩
  | call dst callee args =>
      by_cases hd : (dst < vlo.length && dst < vhi.length && dst < vdef.length) = true
      · simp only [hd, ↓reduceIte] at h
        cases h1 : m.functions[callee]? <;> cases h2 : flattenCallArgs f vlo vhi vdef args <;> simp [h1, h2] at h
        rcases h with ⟨rfl, _, _, _, rfl⟩
        exact ⟨sym32ArenaExt_trans (c32_ext_pure _ _) (sym32ArenaExt_trans (arenaIntern32_ext_pure _ _) (arenaIntern32_ext_pure _ _)),
          [_], rfl⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem mkOp32_wf_ext {n : List Sym32} (hWF : Sym32ArenaWF n) (op : RvAluOp)
    {a b : Nat} (ha : a < n.length) (hb : b < n.length) :
    Sym32ArenaExt n (mkOp32 n op a b).1 ∧ Sym32ArenaWF (mkOp32 n op a b).1 ∧
    (mkOp32 n op a b).2 < (mkOp32 n op a b).1.length := by
  have h := mkOp32_spec hWF ha hb (op := op)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem lowerLt64Aux_wf_ext {n : List Sym32} (hWF : Sym32ArenaWF n)
    (hiOp : RvAluOp) {one aLo aHi bLo bHi : Nat}
    (h1 : one < n.length) (hAL : aLo < n.length) (hAH : aHi < n.length)
    (hBL : bLo < n.length) (hBH : bHi < n.length) :
    let res := lowerLt64Aux n hiOp one aLo aHi bLo bHi
    Sym32ArenaExt n res.1 ∧ Sym32ArenaWF res.1 ∧ res.2 < res.1.length := by
  dsimp only [lowerLt64Aux]
  have s1 := mkOp32_wf_ext hWF hiOp hAH hBH
  have s2 := mkOp32_wf_ext s1.2.1 .xor (Nat.lt_of_lt_of_le hAH s1.1.1) (Nat.lt_of_lt_of_le hBH s1.1.1)
  have e02 := sym32ArenaExt_trans s1.1 s2.1
  have s3 := mkOp32_wf_ext s2.2.1 .sltu s2.2.2 (Nat.lt_of_lt_of_le h1 e02.1)
  have e03 := sym32ArenaExt_trans e02 s3.1
  have s4 := mkOp32_wf_ext s3.2.1 .sltu (Nat.lt_of_lt_of_le hAL e03.1) (Nat.lt_of_lt_of_le hBL e03.1)
  have e04 := sym32ArenaExt_trans e03 s4.1
  have s5 := mkOp32_wf_ext s4.2.1 .and (Nat.lt_of_lt_of_le s3.2.2 s4.1.1) s4.2.2
  have s6 := mkOp32_wf_ext s5.2.1 .or (Nat.lt_of_lt_of_le s1.2.2 (sym32ArenaExt_trans s2.1 (sym32ArenaExt_trans s3.1 (sym32ArenaExt_trans s4.1 s5.1))).1) s5.2.2
  exact ⟨sym32ArenaExt_trans e04 (sym32ArenaExt_trans s5.1 s6.1), s6.2.1, s6.2.2⟩

private theorem lowerBinOpSym64_wf_ext {n : List Sym32} (hWF : Sym32ArenaWF n)
    (op : BinOpV2) {aLo aHi bLo bHi : Nat}
    (hAL : aLo < n.length) (hAH : aHi < n.length)
    (hBL : bLo < n.length) (hBH : bHi < n.length) :
    let res := lowerBinOpSym64 n op aLo aHi bLo bHi
    Sym32ArenaExt n res.1 ∧ Sym32ArenaWF res.1 ∧ res.2.1 < res.1.length ∧ res.2.2 < res.1.length := by
  dsimp only [lowerBinOpSym64]
  have s0 := c32_spec hWF 0
  have s1 := c32_spec s0.2.1 1
  have e01 := sym32ArenaExt_trans s0.1 s1.1
  have hL : ∀ {a b : List Sym32}, Sym32ArenaExt a b → ∀ {x}, x < a.length → x < b.length :=
    fun e _ hx => Nat.lt_of_lt_of_le hx e.1
  have aL1 := hL e01 hAL; have aH1 := hL e01 hAH; have bL1 := hL e01 hBL; have bH1 := hL e01 hBH
  have z1 := hL s1.1 s0.2.2.1; have o1 := s1.2.2.1
  cases op <;> dsimp only
  case add =>
    have t2 := mkOp32_wf_ext s1.2.1 .add aL1 bL1
    have t3 := mkOp32_wf_ext t2.2.1 .sltu t2.2.2 (hL t2.1 aL1)
    have t4 := mkOp32_wf_ext t3.2.1 .add (hL (sym32ArenaExt_trans t2.1 t3.1) aH1) (hL (sym32ArenaExt_trans t2.1 t3.1) bH1)
    have t5 := mkOp32_wf_ext t4.2.1 .add t4.2.2 (hL t4.1 t3.2.2)
    have e := sym32ArenaExt_trans t2.1 (sym32ArenaExt_trans t3.1 (sym32ArenaExt_trans t4.1 t5.1))
    exact ⟨sym32ArenaExt_trans e01 e, t5.2.1, hL (sym32ArenaExt_trans t3.1 (sym32ArenaExt_trans t4.1 t5.1)) t2.2.2, t5.2.2⟩
  case sub =>
    have t2 := mkOp32_wf_ext s1.2.1 .sltu aL1 bL1
    have t3 := mkOp32_wf_ext t2.2.1 .sub (hL t2.1 aL1) (hL t2.1 bL1)
    have t4 := mkOp32_wf_ext t3.2.1 .sub (hL (sym32ArenaExt_trans t2.1 t3.1) aH1) (hL (sym32ArenaExt_trans t2.1 t3.1) bH1)
    have t5 := mkOp32_wf_ext t4.2.1 .sub t4.2.2 (hL (sym32ArenaExt_trans t3.1 t4.1) t2.2.2)
    have e := sym32ArenaExt_trans t2.1 (sym32ArenaExt_trans t3.1 (sym32ArenaExt_trans t4.1 t5.1))
    exact ⟨sym32ArenaExt_trans e01 e, t5.2.1, hL (sym32ArenaExt_trans t4.1 t5.1) t3.2.2, t5.2.2⟩
  case and =>
    have t2 := mkOp32_wf_ext s1.2.1 .and aL1 bL1
    have t3 := mkOp32_wf_ext t2.2.1 .and (hL t2.1 aH1) (hL t2.1 bH1)
    exact ⟨sym32ArenaExt_trans e01 (sym32ArenaExt_trans t2.1 t3.1), t3.2.1, hL t3.1 t2.2.2, t3.2.2⟩
  case or =>
    have t2 := mkOp32_wf_ext s1.2.1 .or aL1 bL1
    have t3 := mkOp32_wf_ext t2.2.1 .or (hL t2.1 aH1) (hL t2.1 bH1)
    exact ⟨sym32ArenaExt_trans e01 (sym32ArenaExt_trans t2.1 t3.1), t3.2.1, hL t3.1 t2.2.2, t3.2.2⟩
  case xor =>
    have t2 := mkOp32_wf_ext s1.2.1 .xor aL1 bL1
    have t3 := mkOp32_wf_ext t2.2.1 .xor (hL t2.1 aH1) (hL t2.1 bH1)
    exact ⟨sym32ArenaExt_trans e01 (sym32ArenaExt_trans t2.1 t3.1), t3.2.1, hL t3.1 t2.2.2, t3.2.2⟩
  case eq =>
    have t2 := mkOp32_wf_ext s1.2.1 .xor aL1 bL1
    have t3 := mkOp32_wf_ext t2.2.1 .xor (hL t2.1 aH1) (hL t2.1 bH1)
    have t4 := mkOp32_wf_ext t3.2.1 .or (hL t3.1 t2.2.2) t3.2.2
    have t5 := mkOp32_wf_ext t4.2.1 .sltu t4.2.2 (hL (sym32ArenaExt_trans t2.1 (sym32ArenaExt_trans t3.1 t4.1)) o1)
    have e := sym32ArenaExt_trans t2.1 (sym32ArenaExt_trans t3.1 (sym32ArenaExt_trans t4.1 t5.1))
    exact ⟨sym32ArenaExt_trans e01 e, t5.2.1, t5.2.2, hL e z1⟩
  case ne =>
    have t2 := mkOp32_wf_ext s1.2.1 .xor aL1 bL1
    have t3 := mkOp32_wf_ext t2.2.1 .xor (hL t2.1 aH1) (hL t2.1 bH1)
    have t4 := mkOp32_wf_ext t3.2.1 .or (hL t3.1 t2.2.2) t3.2.2
    have t5 := mkOp32_wf_ext t4.2.1 .sltu (hL (sym32ArenaExt_trans t2.1 (sym32ArenaExt_trans t3.1 t4.1)) z1) t4.2.2
    have e := sym32ArenaExt_trans t2.1 (sym32ArenaExt_trans t3.1 (sym32ArenaExt_trans t4.1 t5.1))
    exact ⟨sym32ArenaExt_trans e01 e, t5.2.1, t5.2.2, hL e z1⟩
  case ltU =>
    have t2 := lowerLt64Aux_wf_ext s1.2.1 .sltu o1 aL1 aH1 bL1 bH1
    exact ⟨sym32ArenaExt_trans e01 t2.1, t2.2.1, t2.2.2, hL t2.1 z1⟩
  case gtU =>
    have t2 := lowerLt64Aux_wf_ext s1.2.1 .sltu o1 bL1 bH1 aL1 aH1
    exact ⟨sym32ArenaExt_trans e01 t2.1, t2.2.1, t2.2.2, hL t2.1 z1⟩
  case ltS =>
    have t2 := lowerLt64Aux_wf_ext s1.2.1 .slt o1 aL1 aH1 bL1 bH1
    exact ⟨sym32ArenaExt_trans e01 t2.1, t2.2.1, t2.2.2, hL t2.1 z1⟩
  case gtS =>
    have t2 := lowerLt64Aux_wf_ext s1.2.1 .slt o1 bL1 bH1 aL1 aH1
    exact ⟨sym32ArenaExt_trans e01 t2.1, t2.2.1, t2.2.2, hL t2.1 z1⟩
  case leU =>
    have t2 := c32_spec s1.2.1 0; have t3 := c32_spec t2.2.1 1
    have e13 := sym32ArenaExt_trans t2.1 t3.1
    have t4 := lowerLt64Aux_wf_ext t3.2.1 .sltu t3.2.2.1 (hL e13 bL1) (hL e13 bH1) (hL e13 aL1) (hL e13 aH1)
    have e14 := sym32ArenaExt_trans e13 t4.1
    have t5 := mkOp32_wf_ext t4.2.1 .xor t4.2.2 (hL e14 o1)
    have e := sym32ArenaExt_trans e14 t5.1
    exact ⟨sym32ArenaExt_trans e01 e, t5.2.1, t5.2.2, hL e z1⟩
  case geU =>
    have t2 := c32_spec s1.2.1 0; have t3 := c32_spec t2.2.1 1
    have e13 := sym32ArenaExt_trans t2.1 t3.1
    have t4 := lowerLt64Aux_wf_ext t3.2.1 .sltu t3.2.2.1 (hL e13 aL1) (hL e13 aH1) (hL e13 bL1) (hL e13 bH1)
    have e14 := sym32ArenaExt_trans e13 t4.1
    have t5 := mkOp32_wf_ext t4.2.1 .xor t4.2.2 (hL e14 o1)
    have e := sym32ArenaExt_trans e14 t5.1
    exact ⟨sym32ArenaExt_trans e01 e, t5.2.1, t5.2.2, hL e z1⟩
  case leS =>
    have t2 := c32_spec s1.2.1 0; have t3 := c32_spec t2.2.1 1
    have e13 := sym32ArenaExt_trans t2.1 t3.1
    have t4 := lowerLt64Aux_wf_ext t3.2.1 .slt t3.2.2.1 (hL e13 bL1) (hL e13 bH1) (hL e13 aL1) (hL e13 aH1)
    have e14 := sym32ArenaExt_trans e13 t4.1
    have t5 := mkOp32_wf_ext t4.2.1 .xor t4.2.2 (hL e14 o1)
    have e := sym32ArenaExt_trans e14 t5.1
    exact ⟨sym32ArenaExt_trans e01 e, t5.2.1, t5.2.2, hL e z1⟩
  case geS =>
    have t2 := c32_spec s1.2.1 0; have t3 := c32_spec t2.2.1 1
    have e13 := sym32ArenaExt_trans t2.1 t3.1
    have t4 := lowerLt64Aux_wf_ext t3.2.1 .slt t3.2.2.1 (hL e13 aL1) (hL e13 aH1) (hL e13 bL1) (hL e13 bH1)
    have e14 := sym32ArenaExt_trans e13 t4.1
    have t5 := mkOp32_wf_ext t4.2.1 .xor t4.2.2 (hL e14 o1)
    have e := sym32ArenaExt_trans e14 t5.1
    exact ⟨sym32ArenaExt_trans e01 e, t5.2.1, t5.2.2, hL e z1⟩
  case shl =>
    have t2 := c32_spec s1.2.1 26
    have t3 := c32_spec t2.2.1 31
    have t4 := c32_spec t3.2.1 0xFFFFFFFF
    have e14 := sym32ArenaExt_trans t2.1 (sym32ArenaExt_trans t3.1 t4.1)
    have t5 := mkOp32_wf_ext t4.2.1 .sll (hL e14 bL1) (hL (sym32ArenaExt_trans t3.1 t4.1) t2.2.2.1)
    have t6 := mkOp32_wf_ext t5.2.1 .sra t5.2.2 (hL (sym32ArenaExt_trans t4.1 t5.1) t3.2.2.1)
    have t7 := mkOp32_wf_ext t6.2.1 .xor t6.2.2 (hL (sym32ArenaExt_trans t5.1 t6.1) t4.2.2.1)
    have e17 := sym32ArenaExt_trans e14 (sym32ArenaExt_trans t5.1 (sym32ArenaExt_trans t6.1 t7.1))
    have t8 := mkOp32_wf_ext t7.2.1 .and (hL e17 bL1) (hL (sym32ArenaExt_trans t4.1 (sym32ArenaExt_trans t5.1 (sym32ArenaExt_trans t6.1 t7.1))) t3.2.2.1)
    have t9 := mkOp32_wf_ext t8.2.1 .xor t8.2.2 (hL (sym32ArenaExt_trans t4.1 (sym32ArenaExt_trans t5.1 (sym32ArenaExt_trans t6.1 (sym32ArenaExt_trans t7.1 t8.1)))) t3.2.2.1)
    have e19 := sym32ArenaExt_trans e17 (sym32ArenaExt_trans t8.1 t9.1)
    have t10 := mkOp32_wf_ext t9.2.1 .sll (hL e19 aL1) (hL t9.1 t8.2.2)
    have e1_10 := sym32ArenaExt_trans e19 t10.1
    have t11 := mkOp32_wf_ext t10.2.1 .sll (hL e1_10 aH1) (hL (sym32ArenaExt_trans t9.1 t10.1) t8.2.2)
    have e1_11 := sym32ArenaExt_trans e1_10 t11.1
    have t12 := mkOp32_wf_ext t11.2.1 .srl (hL e1_11 aL1) (hL e1_11 o1)
    have e1_12 := sym32ArenaExt_trans e1_11 t12.1
    have t13 := mkOp32_wf_ext t12.2.1 .srl t12.2.2 (hL (sym32ArenaExt_trans t10.1 (sym32ArenaExt_trans t11.1 t12.1)) t9.2.2)
    have t14 := mkOp32_wf_ext t13.2.1 .or (hL (sym32ArenaExt_trans t12.1 t13.1) t11.2.2) t13.2.2
    have e1_14 := sym32ArenaExt_trans e1_12 (sym32ArenaExt_trans t13.1 t14.1)
    have t15 := mkOp32_wf_ext t14.2.1 .and (hL (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 t14.1))) t10.2.2)
      (hL (sym32ArenaExt_trans t8.1 (sym32ArenaExt_trans t9.1 (sym32ArenaExt_trans t10.1 (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 t14.1)))))) t7.2.2)
    have t16 := mkOp32_wf_ext t15.2.1 .and (hL (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 (sym32ArenaExt_trans t14.1 t15.1)))) t10.2.2)
      (hL (sym32ArenaExt_trans t7.1 (sym32ArenaExt_trans t8.1 (sym32ArenaExt_trans t9.1 (sym32ArenaExt_trans t10.1 (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 (sym32ArenaExt_trans t14.1 t15.1)))))))) t6.2.2)
    have t17 := mkOp32_wf_ext t16.2.1 .and (hL (sym32ArenaExt_trans t15.1 t16.1) t14.2.2)
      (hL (sym32ArenaExt_trans t8.1 (sym32ArenaExt_trans t9.1 (sym32ArenaExt_trans t10.1 (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 (sym32ArenaExt_trans t14.1 (sym32ArenaExt_trans t15.1 t16.1)))))))) t7.2.2)
    have t18 := mkOp32_wf_ext t17.2.1 .or (hL t17.1 t16.2.2) t17.2.2
    have e := sym32ArenaExt_trans e1_14 (sym32ArenaExt_trans t15.1 (sym32ArenaExt_trans t16.1 (sym32ArenaExt_trans t17.1 t18.1)))
    exact ⟨sym32ArenaExt_trans e01 e, t18.2.1, hL (sym32ArenaExt_trans t16.1 (sym32ArenaExt_trans t17.1 t18.1)) t15.2.2, t18.2.2⟩
  case shrU =>
    have t2 := c32_spec s1.2.1 26
    have t3 := c32_spec t2.2.1 31
    have t4 := c32_spec t3.2.1 0xFFFFFFFF
    have e14 := sym32ArenaExt_trans t2.1 (sym32ArenaExt_trans t3.1 t4.1)
    have t5 := mkOp32_wf_ext t4.2.1 .sll (hL e14 bL1) (hL (sym32ArenaExt_trans t3.1 t4.1) t2.2.2.1)
    have t6 := mkOp32_wf_ext t5.2.1 .sra t5.2.2 (hL (sym32ArenaExt_trans t4.1 t5.1) t3.2.2.1)
    have t7 := mkOp32_wf_ext t6.2.1 .xor t6.2.2 (hL (sym32ArenaExt_trans t5.1 t6.1) t4.2.2.1)
    have e17 := sym32ArenaExt_trans e14 (sym32ArenaExt_trans t5.1 (sym32ArenaExt_trans t6.1 t7.1))
    have t8 := mkOp32_wf_ext t7.2.1 .and (hL e17 bL1) (hL (sym32ArenaExt_trans t4.1 (sym32ArenaExt_trans t5.1 (sym32ArenaExt_trans t6.1 t7.1))) t3.2.2.1)
    have t9 := mkOp32_wf_ext t8.2.1 .xor t8.2.2 (hL (sym32ArenaExt_trans t4.1 (sym32ArenaExt_trans t5.1 (sym32ArenaExt_trans t6.1 (sym32ArenaExt_trans t7.1 t8.1)))) t3.2.2.1)
    have e19 := sym32ArenaExt_trans e17 (sym32ArenaExt_trans t8.1 t9.1)
    have t10 := mkOp32_wf_ext t9.2.1 .srl (hL e19 aH1) (hL t9.1 t8.2.2)
    have e1_10 := sym32ArenaExt_trans e19 t10.1
    have t11 := mkOp32_wf_ext t10.2.1 .srl (hL e1_10 aL1) (hL (sym32ArenaExt_trans t9.1 t10.1) t8.2.2)
    have e1_11 := sym32ArenaExt_trans e1_10 t11.1
    have t12 := mkOp32_wf_ext t11.2.1 .sll (hL e1_11 aH1) (hL e1_11 o1)
    have e1_12 := sym32ArenaExt_trans e1_11 t12.1
    have t13 := mkOp32_wf_ext t12.2.1 .sll t12.2.2 (hL (sym32ArenaExt_trans t10.1 (sym32ArenaExt_trans t11.1 t12.1)) t9.2.2)
    have t14 := mkOp32_wf_ext t13.2.1 .or (hL (sym32ArenaExt_trans t12.1 t13.1) t11.2.2) t13.2.2
    have e1_14 := sym32ArenaExt_trans e1_12 (sym32ArenaExt_trans t13.1 t14.1)
    have t15 := mkOp32_wf_ext t14.2.1 .and (hL (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 t14.1))) t10.2.2)
      (hL (sym32ArenaExt_trans t8.1 (sym32ArenaExt_trans t9.1 (sym32ArenaExt_trans t10.1 (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 t14.1)))))) t7.2.2)
    have t16 := mkOp32_wf_ext t15.2.1 .and (hL (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 (sym32ArenaExt_trans t14.1 t15.1)))) t10.2.2)
      (hL (sym32ArenaExt_trans t7.1 (sym32ArenaExt_trans t8.1 (sym32ArenaExt_trans t9.1 (sym32ArenaExt_trans t10.1 (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 (sym32ArenaExt_trans t14.1 t15.1)))))))) t6.2.2)
    have t17 := mkOp32_wf_ext t16.2.1 .and (hL (sym32ArenaExt_trans t15.1 t16.1) t14.2.2)
      (hL (sym32ArenaExt_trans t8.1 (sym32ArenaExt_trans t9.1 (sym32ArenaExt_trans t10.1 (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 (sym32ArenaExt_trans t14.1 (sym32ArenaExt_trans t15.1 t16.1)))))))) t7.2.2)
    have t18 := mkOp32_wf_ext t17.2.1 .or (hL t17.1 t16.2.2) t17.2.2
    have e := sym32ArenaExt_trans e1_14 (sym32ArenaExt_trans t15.1 (sym32ArenaExt_trans t16.1 (sym32ArenaExt_trans t17.1 t18.1)))
    exact ⟨sym32ArenaExt_trans e01 e, t18.2.1, t18.2.2, hL (sym32ArenaExt_trans t16.1 (sym32ArenaExt_trans t17.1 t18.1)) t15.2.2⟩
  case shrS =>
    have t2 := c32_spec s1.2.1 26
    have t3 := c32_spec t2.2.1 31
    have t4 := c32_spec t3.2.1 0xFFFFFFFF
    have e14 := sym32ArenaExt_trans t2.1 (sym32ArenaExt_trans t3.1 t4.1)
    have t5 := mkOp32_wf_ext t4.2.1 .sll (hL e14 bL1) (hL (sym32ArenaExt_trans t3.1 t4.1) t2.2.2.1)
    have t6 := mkOp32_wf_ext t5.2.1 .sra t5.2.2 (hL (sym32ArenaExt_trans t4.1 t5.1) t3.2.2.1)
    have t7 := mkOp32_wf_ext t6.2.1 .xor t6.2.2 (hL (sym32ArenaExt_trans t5.1 t6.1) t4.2.2.1)
    have e17 := sym32ArenaExt_trans e14 (sym32ArenaExt_trans t5.1 (sym32ArenaExt_trans t6.1 t7.1))
    have t8 := mkOp32_wf_ext t7.2.1 .and (hL e17 bL1) (hL (sym32ArenaExt_trans t4.1 (sym32ArenaExt_trans t5.1 (sym32ArenaExt_trans t6.1 t7.1))) t3.2.2.1)
    have t9 := mkOp32_wf_ext t8.2.1 .xor t8.2.2 (hL (sym32ArenaExt_trans t4.1 (sym32ArenaExt_trans t5.1 (sym32ArenaExt_trans t6.1 (sym32ArenaExt_trans t7.1 t8.1)))) t3.2.2.1)
    have e19 := sym32ArenaExt_trans e17 (sym32ArenaExt_trans t8.1 t9.1)
    have t10 := mkOp32_wf_ext t9.2.1 .sra (hL e19 aH1) (hL (sym32ArenaExt_trans t4.1 (sym32ArenaExt_trans t5.1 (sym32ArenaExt_trans t6.1 (sym32ArenaExt_trans t7.1 (sym32ArenaExt_trans t8.1 t9.1))))) t3.2.2.1)
    have e1_10 := sym32ArenaExt_trans e19 t10.1
    have t11 := mkOp32_wf_ext t10.2.1 .sra (hL e1_10 aH1) (hL (sym32ArenaExt_trans t9.1 t10.1) t8.2.2)
    have e1_11 := sym32ArenaExt_trans e1_10 t11.1
    have t12 := mkOp32_wf_ext t11.2.1 .srl (hL e1_11 aL1) (hL (sym32ArenaExt_trans t9.1 (sym32ArenaExt_trans t10.1 t11.1)) t8.2.2)
    have e1_12 := sym32ArenaExt_trans e1_11 t12.1
    have t13 := mkOp32_wf_ext t12.2.1 .sll (hL e1_12 aH1) (hL e1_12 o1)
    have e1_13 := sym32ArenaExt_trans e1_12 t13.1
    have t14 := mkOp32_wf_ext t13.2.1 .sll t13.2.2 (hL (sym32ArenaExt_trans t10.1 (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 t13.1))) t9.2.2)
    have t15 := mkOp32_wf_ext t14.2.1 .or (hL (sym32ArenaExt_trans t13.1 t14.1) t12.2.2) t14.2.2
    have e1_15 := sym32ArenaExt_trans e1_13 (sym32ArenaExt_trans t14.1 t15.1)
    have t16 := mkOp32_wf_ext t15.2.1 .and (hL (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 (sym32ArenaExt_trans t14.1 t15.1)))) t10.2.2)
      (hL (sym32ArenaExt_trans t7.1 (sym32ArenaExt_trans t8.1 (sym32ArenaExt_trans t9.1 (sym32ArenaExt_trans t10.1 (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 (sym32ArenaExt_trans t14.1 t15.1)))))))) t6.2.2)
    have t17 := mkOp32_wf_ext t16.2.1 .and (hL (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 (sym32ArenaExt_trans t14.1 (sym32ArenaExt_trans t15.1 t16.1)))) t11.2.2)
      (hL (sym32ArenaExt_trans t8.1 (sym32ArenaExt_trans t9.1 (sym32ArenaExt_trans t10.1 (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 (sym32ArenaExt_trans t14.1 (sym32ArenaExt_trans t15.1 t16.1)))))))) t7.2.2)
    have t18 := mkOp32_wf_ext t17.2.1 .or (hL t17.1 t16.2.2) t17.2.2
    have t19 := mkOp32_wf_ext t18.2.1 .and (hL (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 (sym32ArenaExt_trans t14.1 (sym32ArenaExt_trans t15.1 (sym32ArenaExt_trans t16.1 (sym32ArenaExt_trans t17.1 t18.1)))))) t11.2.2)
      (hL (sym32ArenaExt_trans t7.1 (sym32ArenaExt_trans t8.1 (sym32ArenaExt_trans t9.1 (sym32ArenaExt_trans t10.1 (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 (sym32ArenaExt_trans t14.1 (sym32ArenaExt_trans t15.1 (sym32ArenaExt_trans t16.1 (sym32ArenaExt_trans t17.1 t18.1))))))))))) t6.2.2)
    have t20 := mkOp32_wf_ext t19.2.1 .and (hL (sym32ArenaExt_trans t16.1 (sym32ArenaExt_trans t17.1 (sym32ArenaExt_trans t18.1 t19.1))) t15.2.2)
      (hL (sym32ArenaExt_trans t8.1 (sym32ArenaExt_trans t9.1 (sym32ArenaExt_trans t10.1 (sym32ArenaExt_trans t11.1 (sym32ArenaExt_trans t12.1 (sym32ArenaExt_trans t13.1 (sym32ArenaExt_trans t14.1 (sym32ArenaExt_trans t15.1 (sym32ArenaExt_trans t16.1 (sym32ArenaExt_trans t17.1 (sym32ArenaExt_trans t18.1 t19.1))))))))))) t7.2.2)
    have t21 := mkOp32_wf_ext t20.2.1 .or (hL t20.1 t19.2.2) t20.2.2
    have e := sym32ArenaExt_trans e1_15 (sym32ArenaExt_trans t16.1 (sym32ArenaExt_trans t17.1 (sym32ArenaExt_trans t18.1 (sym32ArenaExt_trans t19.1 (sym32ArenaExt_trans t20.1 t21.1)))))
    exact ⟨sym32ArenaExt_trans e01 e, t21.2.1, t21.2.2, hL (sym32ArenaExt_trans t19.1 (sym32ArenaExt_trans t20.1 t21.1)) t18.2.2⟩

private theorem lowerBinOpSym_wf_ext {n : List Sym32} (hWF : Sym32ArenaWF n)
    (op : BinOpV2) (opTy : IntTy) {aLo aHi bLo bHi : Nat}
    (hAL : aLo < n.length) (hAH : aHi < n.length)
    (hBL : bLo < n.length) (hBH : bHi < n.length) :
    let res := lowerBinOpSym n op opTy aLo aHi bLo bHi
    Sym32ArenaExt n res.1 ∧ Sym32ArenaWF res.1 ∧ res.2.1 < res.1.length ∧ res.2.2 < res.1.length := by
  dsimp only [lowerBinOpSym]
  by_cases h64 : opTy.is64 = true
  · simp only [h64, ↓reduceIte]; exact lowerBinOpSym64_wf_ext hWF op hAL hAH hBL hBH
  · simp only [h64, Bool.false_eq_true, ↓reduceIte]
    have s0 := c32_spec hWF 0
    have s1 := c32_spec s0.2.1 1
    have e01 := sym32ArenaExt_trans s0.1 s1.1
    have hL : ∀ {a b : List Sym32}, Sym32ArenaExt a b → ∀ {x}, x < a.length → x < b.length :=
    fun e _ hx => Nat.lt_of_lt_of_le hx e.1
    have aL1 := hL e01 hAL; have bL1 := hL e01 hBL
    have z1 := hL s1.1 s0.2.2.1; have o1 := s1.2.2.1
    have h32 : opTy.is64 = false := Bool.eq_false_iff.mpr (by simpa using h64)
    cases op <;> dsimp only
    case add =>
      have t1 := mkOp32_wf_ext s1.2.1 .add aL1 bL1
      have t2 := maskSym32_spec t1.2.1 opTy t1.2.2
      exact ⟨sym32ArenaExt_trans e01 (sym32ArenaExt_trans t1.1 t2.1), t2.2.1, t2.2.2.1, hL (sym32ArenaExt_trans t1.1 t2.1) z1⟩
    case sub =>
      have t1 := mkOp32_wf_ext s1.2.1 .sub aL1 bL1
      have t2 := maskSym32_spec t1.2.1 opTy t1.2.2
      exact ⟨sym32ArenaExt_trans e01 (sym32ArenaExt_trans t1.1 t2.1), t2.2.1, t2.2.2.1, hL (sym32ArenaExt_trans t1.1 t2.1) z1⟩
    case and =>
      have t1 := mkOp32_wf_ext s1.2.1 .and aL1 bL1
      exact ⟨sym32ArenaExt_trans e01 t1.1, t1.2.1, t1.2.2, hL t1.1 z1⟩
    case or =>
      have t1 := mkOp32_wf_ext s1.2.1 .or aL1 bL1
      exact ⟨sym32ArenaExt_trans e01 t1.1, t1.2.1, t1.2.2, hL t1.1 z1⟩
    case xor =>
      have t1 := mkOp32_wf_ext s1.2.1 .xor aL1 bL1
      exact ⟨sym32ArenaExt_trans e01 t1.1, t1.2.1, t1.2.2, hL t1.1 z1⟩
    case ltU =>
      have t1 := mkOp32_wf_ext s1.2.1 .sltu aL1 bL1
      exact ⟨sym32ArenaExt_trans e01 t1.1, t1.2.1, t1.2.2, hL t1.1 z1⟩
    case gtU =>
      have t1 := mkOp32_wf_ext s1.2.1 .sltu bL1 aL1
      exact ⟨sym32ArenaExt_trans e01 t1.1, t1.2.1, t1.2.2, hL t1.1 z1⟩
    case shl =>
      have t1 := shiftMaskSym32_spec s1.2.1 opTy h32 bL1
      have t2 := mkOp32_wf_ext t1.2.1 .sll (hL t1.1 aL1) t1.2.2.1
      have t3 := maskSym32_spec t2.2.1 opTy t2.2.2
      have e := sym32ArenaExt_trans t1.1 (sym32ArenaExt_trans t2.1 t3.1)
      exact ⟨sym32ArenaExt_trans e01 e, t3.2.1, t3.2.2.1, hL e z1⟩
    case shrU =>
      have t1 := shiftMaskSym32_spec s1.2.1 opTy h32 bL1
      have t2 := mkOp32_wf_ext t1.2.1 .srl (hL t1.1 aL1) t1.2.2.1
      have e := sym32ArenaExt_trans t1.1 t2.1
      exact ⟨sym32ArenaExt_trans e01 e, t2.2.1, t2.2.2, hL e z1⟩
    case shrS =>
      have t1 := sextSym32_spec s1.2.1 opTy aL1
      have t2 := shiftMaskSym32_spec t1.2.1 opTy h32 (hL t1.1 bL1)
      have t3 := mkOp32_wf_ext t2.2.1 .sra (hL t2.1 t1.2.2.1) t2.2.2.1
      have t4 := maskSym32_spec t3.2.1 opTy t3.2.2
      have e := sym32ArenaExt_trans t1.1 (sym32ArenaExt_trans t2.1 (sym32ArenaExt_trans t3.1 t4.1))
      exact ⟨sym32ArenaExt_trans e01 e, t4.2.1, t4.2.2.1, hL e z1⟩
    case eq =>
      have t1 := mkOp32_wf_ext s1.2.1 .xor aL1 bL1
      have t2 := mkOp32_wf_ext t1.2.1 .sltu t1.2.2 (hL t1.1 o1)
      have e := sym32ArenaExt_trans t1.1 t2.1
      exact ⟨sym32ArenaExt_trans e01 e, t2.2.1, t2.2.2, hL e z1⟩
    case ne =>
      have t1 := mkOp32_wf_ext s1.2.1 .xor aL1 bL1
      have t2 := mkOp32_wf_ext t1.2.1 .sltu (hL t1.1 z1) t1.2.2
      have e := sym32ArenaExt_trans t1.1 t2.1
      exact ⟨sym32ArenaExt_trans e01 e, t2.2.1, t2.2.2, hL e z1⟩
    case leU =>
      have t1 := mkOp32_wf_ext s1.2.1 .sltu bL1 aL1
      have t2 := mkOp32_wf_ext t1.2.1 .xor t1.2.2 (hL t1.1 o1)
      have e := sym32ArenaExt_trans t1.1 t2.1
      exact ⟨sym32ArenaExt_trans e01 e, t2.2.1, t2.2.2, hL e z1⟩
    case geU =>
      have t1 := mkOp32_wf_ext s1.2.1 .sltu aL1 bL1
      have t2 := mkOp32_wf_ext t1.2.1 .xor t1.2.2 (hL t1.1 o1)
      have e := sym32ArenaExt_trans t1.1 t2.1
      exact ⟨sym32ArenaExt_trans e01 e, t2.2.1, t2.2.2, hL e z1⟩
    case ltS =>
      have t1 := sextSym32_spec s1.2.1 opTy aL1
      have t2 := sextSym32_spec t1.2.1 opTy (hL t1.1 bL1)
      have t3 := mkOp32_wf_ext t2.2.1 .slt (hL t2.1 t1.2.2.1) t2.2.2.1
      have e := sym32ArenaExt_trans t1.1 (sym32ArenaExt_trans t2.1 t3.1)
      exact ⟨sym32ArenaExt_trans e01 e, t3.2.1, t3.2.2, hL e z1⟩
    case gtS =>
      have t1 := sextSym32_spec s1.2.1 opTy aL1
      have t2 := sextSym32_spec t1.2.1 opTy (hL t1.1 bL1)
      have t3 := mkOp32_wf_ext t2.2.1 .slt t2.2.2.1 (hL t2.1 t1.2.2.1)
      have e := sym32ArenaExt_trans t1.1 (sym32ArenaExt_trans t2.1 t3.1)
      exact ⟨sym32ArenaExt_trans e01 e, t3.2.1, t3.2.2, hL e z1⟩
    case leS =>
      have t1 := sextSym32_spec s1.2.1 opTy aL1
      have t2 := sextSym32_spec t1.2.1 opTy (hL t1.1 bL1)
      have t3 := mkOp32_wf_ext t2.2.1 .slt t2.2.2.1 (hL t2.1 t1.2.2.1)
      have t4 := mkOp32_wf_ext t3.2.1 .xor t3.2.2 (hL (sym32ArenaExt_trans t1.1 (sym32ArenaExt_trans t2.1 t3.1)) o1)
      have e := sym32ArenaExt_trans t1.1 (sym32ArenaExt_trans t2.1 (sym32ArenaExt_trans t3.1 t4.1))
      exact ⟨sym32ArenaExt_trans e01 e, t4.2.1, t4.2.2, hL e z1⟩
    case geS =>
      have t1 := sextSym32_spec s1.2.1 opTy aL1
      have t2 := sextSym32_spec t1.2.1 opTy (hL t1.1 bL1)
      have t3 := mkOp32_wf_ext t2.2.1 .slt (hL t2.1 t1.2.2.1) t2.2.2.1
      have t4 := mkOp32_wf_ext t3.2.1 .xor t3.2.2 (hL (sym32ArenaExt_trans t1.1 (sym32ArenaExt_trans t2.1 t3.1)) o1)
      have e := sym32ArenaExt_trans t1.1 (sym32ArenaExt_trans t2.1 (sym32ArenaExt_trans t3.1 t4.1))
      exact ⟨sym32ArenaExt_trans e01 e, t4.2.1, t4.2.2, hL e z1⟩

private theorem lowerCastSym_wf_ext {n : List Sym32} (hWF : Sym32ArenaWF n)
    (op : CastOp) (srcTy dstTy : IntTy) {sLo sHi : Nat}
    (hSL : sLo < n.length) (hSH : sHi < n.length) :
    let res := lowerCastSym n op srcTy dstTy sLo sHi
    Sym32ArenaExt n res.1 ∧ Sym32ArenaWF res.1 ∧ res.2.1 < res.1.length ∧ res.2.2 < res.1.length := by
  dsimp only [lowerCastSym]
  have s0 := c32_spec hWF 0
  have hL : ∀ {a b : List Sym32}, Sym32ArenaExt a b → ∀ {x}, x < a.length → x < b.length :=
    fun e _ hx => Nat.lt_of_lt_of_le hx e.1
  cases op <;> dsimp only
  · exact ⟨s0.1, s0.2.1, hL s0.1 hSL, s0.2.2.1⟩
  · have t1 := sextSym32_spec s0.2.1 srcTy (hL s0.1 hSL)
    by_cases hd : dstTy.is64 = true
    · simp only [hd, ↓reduceIte]
      have t2 := c32_spec t1.2.1 31
      have t3 := mkOp32_wf_ext t2.2.1 .sra (hL t2.1 t1.2.2.1) t2.2.2.1
      have e := sym32ArenaExt_trans t1.1 (sym32ArenaExt_trans t2.1 t3.1)
      exact ⟨sym32ArenaExt_trans s0.1 e, t3.2.1, hL (sym32ArenaExt_trans t2.1 t3.1) t1.2.2.1, t3.2.2⟩
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have t2 := maskSym32_spec t1.2.1 dstTy t1.2.2.1
      have e := sym32ArenaExt_trans t1.1 t2.1
      exact ⟨sym32ArenaExt_trans s0.1 e, t2.2.1, t2.2.2.1, hL e s0.2.2.1⟩
  · have t1 := maskSym32_spec s0.2.1 dstTy (hL s0.1 hSL)
    exact ⟨sym32ArenaExt_trans s0.1 t1.1, t1.2.1, t1.2.2.1, hL t1.1 s0.2.2.1⟩
  · cases dstTy.is64
    · exact ⟨s0.1, s0.2.1, hL s0.1 hSL, s0.2.2.1⟩
    · exact ⟨s0.1, s0.2.1, hL s0.1 hSL, hL s0.1 hSH⟩

private theorem irLowerLoad_wf_ext {n : List Sym32} (hWF : Sym32ArenaWF n)
    (w : MemWidth) (signed : Bool) (dstTy : IntTy) {addrSym : Nat} (hA : addrSym < n.length)
    (effs : List MachEffect) :
    let res := irLowerLoad n w signed dstTy addrSym effs
    Sym32ArenaExt n res.1 ∧ Sym32ArenaWF res.1 ∧ res.2.2.1 < res.1.length ∧ res.2.2.2 < res.1.length := by
  dsimp only [irLowerLoad]
  have s0 := c32_spec hWF 0
  have hL : ∀ {a b : List Sym32}, Sym32ArenaExt a b → ∀ {x}, x < a.length → x < b.length :=
    fun e _ hx => Nat.lt_of_lt_of_le hx e.1
  cases w <;> dsimp only
  · by_cases h1 : (signed && decide (dstTy.bitWidth > 8)) = true
    · simp only [h1, ↓reduceIte]
      have t1 := arenaIntern32_spec s0.2.1 (nd := .effLo effs.length) trivial
      by_cases h2 : dstTy.is64 = true
      · simp only [h2, ↓reduceIte]
        have t2 := c32_spec t1.2.1 31
        have t3 := mkOp32_wf_ext t2.2.1 .sra (hL t2.1 t1.2.2.1) t2.2.2.1
        exact ⟨sym32ArenaExt_trans s0.1 (sym32ArenaExt_trans t1.1 (sym32ArenaExt_trans t2.1 t3.1)),
          t3.2.1, hL (sym32ArenaExt_trans t2.1 t3.1) t1.2.2.1, t3.2.2⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have t2 := maskSym32_spec t1.2.1 dstTy t1.2.2.1
        exact ⟨sym32ArenaExt_trans s0.1 (sym32ArenaExt_trans t1.1 t2.1),
          t2.2.1, t2.2.2.1, hL t2.1 (hL t1.1 s0.2.2.1)⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have t1 := arenaIntern32_spec s0.2.1 (nd := .effLo effs.length) trivial
      exact ⟨sym32ArenaExt_trans s0.1 t1.1, t1.2.1, t1.2.2.1, hL t1.1 s0.2.2.1⟩
  · by_cases h1 : (signed && decide (dstTy.bitWidth > 16)) = true
    · simp only [h1, ↓reduceIte]
      have t1 := arenaIntern32_spec s0.2.1 (nd := .effLo effs.length) trivial
      by_cases h2 : dstTy.is64 = true
      · simp only [h2, ↓reduceIte]
        have t2 := c32_spec t1.2.1 31
        have t3 := mkOp32_wf_ext t2.2.1 .sra (hL t2.1 t1.2.2.1) t2.2.2.1
        exact ⟨sym32ArenaExt_trans s0.1 (sym32ArenaExt_trans t1.1 (sym32ArenaExt_trans t2.1 t3.1)),
          t3.2.1, hL (sym32ArenaExt_trans t2.1 t3.1) t1.2.2.1, t3.2.2⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨sym32ArenaExt_trans s0.1 t1.1, t1.2.1, t1.2.2.1, hL t1.1 s0.2.2.1⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have t1 := arenaIntern32_spec s0.2.1 (nd := .effLo effs.length) trivial
      exact ⟨sym32ArenaExt_trans s0.1 t1.1, t1.2.1, t1.2.2.1, hL t1.1 s0.2.2.1⟩
  · have t1 := arenaIntern32_spec s0.2.1 (nd := .effLo effs.length) trivial
    by_cases h1 : (signed && dstTy.is64) = true
    · simp only [h1, ↓reduceIte]
      have t2 := c32_spec t1.2.1 31
      have t3 := mkOp32_wf_ext t2.2.1 .sra (hL t2.1 t1.2.2.1) t2.2.2.1
      exact ⟨sym32ArenaExt_trans s0.1 (sym32ArenaExt_trans t1.1 (sym32ArenaExt_trans t2.1 t3.1)),
        t3.2.1, hL (sym32ArenaExt_trans t2.1 t3.1) t1.2.2.1, t3.2.2⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      exact ⟨sym32ArenaExt_trans s0.1 t1.1, t1.2.1, t1.2.2.1, hL t1.1 s0.2.2.1⟩
  · have t1 := c32_spec s0.2.1 4
    have t2 := mkOp32_wf_ext t1.2.1 .add (hL (sym32ArenaExt_trans s0.1 t1.1) hA) t1.2.2.1
    have t3 := arenaIntern32_spec t2.2.1 (nd := .effLo effs.length) trivial
    have t4 := arenaIntern32_spec t3.2.1 (nd := .effLo (effs ++ [MachEffect.load32 .word false addrSym]).length) trivial
    exact ⟨sym32ArenaExt_trans s0.1 (sym32ArenaExt_trans t1.1 (sym32ArenaExt_trans t2.1 (sym32ArenaExt_trans t3.1 t4.1))),
      t4.2.1, hL t4.1 t3.2.2.1, t4.2.2.1⟩

private def SymVecBound (n : List Sym32) (vlo vhi : List Nat) (vdef : List Bool) : Prop :=
  (∀ (i lo : Nat), vlo[i]? = some lo → vdef[i]? = some true → lo < n.length) ∧
  (∀ (i hi : Nat), vhi[i]? = some hi → vdef[i]? = some true → hi < n.length)

private theorem symVecBound_ext {n n' : List Sym32} {vlo vhi : List Nat} {vdef : List Bool}
    (he : Sym32ArenaExt n n') (hb : SymVecBound n vlo vhi vdef) : SymVecBound n' vlo vhi vdef :=
  ⟨fun i lo h1 h3 => Nat.lt_of_lt_of_le (hb.1 i lo h1 h3) he.1,
   fun i hi h2 h3 => Nat.lt_of_lt_of_le (hb.2 i hi h2 h3) he.1⟩

private theorem symVecBound_set {n : List Sym32} {vlo vhi : List Nat} {vdef : List Bool}
    (hb : SymVecBound n vlo vhi vdef) {dst lo hi : Nat} (hl : lo < n.length) (hh : hi < n.length) :
    SymVecBound n (vlo.set dst lo) (vhi.set dst hi) (vdef.set dst true) := by
  constructor
  · intro i lo' h1 h3
    by_cases hiq : i = dst
    · subst hiq
      rw [List.getElem?_set_self (by have := (List.getElem?_eq_some_iff.mp h1).1; simpa using this)] at h1
      cases h1; exact hl
    · rw [List.getElem?_set_ne (Ne.symm hiq)] at h1 h3
      exact hb.1 i lo' h1 h3
  · intro i hi' h2 h3
    by_cases hiq : i = dst
    · subst hiq
      rw [List.getElem?_set_self (by have := (List.getElem?_eq_some_iff.mp h2).1; simpa using this)] at h2
      cases h2; exact hh
    · rw [List.getElem?_set_ne (Ne.symm hiq)] at h2 h3
      exact hb.2 i hi' h2 h3

private theorem bindIrBlockParams_wf_bound {f : FunctionV2} :
    ∀ (params : List Nat) (idx : Nat) {n nEnd : List Sym32} {vlo vhi vloEnd vhiEnd : List Nat} {vdef vdefEnd : List Bool},
      Sym32ArenaWF n → SymVecBound n vlo vhi vdef →
      bindIrBlockParams f n params idx vlo vhi vdef = some (nEnd, vloEnd, vhiEnd, vdefEnd) →
      Sym32ArenaExt n nEnd ∧ Sym32ArenaWF nEnd ∧ SymVecBound nEnd vloEnd vhiEnd vdefEnd
  | [], _, n, nEnd, vlo, vhi, vloEnd, vhiEnd, vdef, vdefEnd, hWF, hB, h => by
      simp only [bindIrBlockParams, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨sym32ArenaExt_refl n, hWF, hB⟩
  | p :: ps, idx, n, nEnd, vlo, vhi, vloEnd, vhiEnd, vdef, vdefEnd, hWF, hB, h => by
      simp only [bindIrBlockParams] at h
      by_cases hd : (p < vlo.length && p < vhi.length && p < vdef.length) = true
      · simp only [hd, ↓reduceIte] at h
        cases hty : f.valueTypes[p]? with
        | none => simp [hty] at h
        | some ty =>
            simp only [hty] at h
            have t1 := arenaIntern32_spec hWF (nd := .paramLo idx) trivial
            by_cases h64 : ty.is64 = true
            · simp only [h64, ↓reduceIte] at h
              have t2 := arenaIntern32_spec t1.2.1 (nd := .paramHi idx) trivial
              have hB' := symVecBound_set (dst := p) (symVecBound_ext (sym32ArenaExt_trans t1.1 t2.1) hB)
                (Nat.lt_of_lt_of_le t1.2.2.1 t2.1.1) t2.2.2.1
              rcases bindIrBlockParams_wf_bound ps (idx + 1) t2.2.1 hB' h with ⟨he, hwf, hb⟩
              exact ⟨sym32ArenaExt_trans t1.1 (sym32ArenaExt_trans t2.1 he), hwf, hb⟩
            · simp only [h64, Bool.false_eq_true, ↓reduceIte] at h
              have t2 := c32_spec t1.2.1 0
              have hB' := symVecBound_set (dst := p) (symVecBound_ext (sym32ArenaExt_trans t1.1 t2.1) hB)
                (Nat.lt_of_lt_of_le t1.2.2.1 t2.1.1) t2.2.2.1
              rcases bindIrBlockParams_wf_bound ps (idx + 1) t2.2.1 hB' h with ⟨he, hwf, hb⟩
              exact ⟨sym32ArenaExt_trans t1.1 (sym32ArenaExt_trans t2.1 he), hwf, hb⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem irLowerOneInstr_wf_bound {m : ModuleV2} {f : FunctionV2}
    {n nEnd : List Sym32} {vlo vhi vloEnd vhiEnd : List Nat} {vdef vdefEnd : List Bool}
    {effs effsEnd : List MachEffect} {instr : InstrV2}
    (hWF : Sym32ArenaWF n) (hB : SymVecBound n vlo vhi vdef)
    (h : irLowerOneInstr m f n vlo vhi vdef effs instr = some (nEnd, vloEnd, vhiEnd, vdefEnd, effsEnd)) :
    Sym32ArenaExt n nEnd ∧ Sym32ArenaWF nEnd ∧ SymVecBound nEnd vloEnd vhiEnd vdefEnd := by
  unfold irLowerOneInstr at h
  have s0 := c32_spec hWF 0
  have hB0 := symVecBound_ext s0.1 hB
  cases instr with
  | const dst ty val =>
      by_cases hd : (dst < vlo.length && dst < vhi.length && dst < vdef.length) = true
      · simp only [hd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        have t1 := c32_spec s0.2.1 (maskVal ty val).toUInt32
        have t2 := c32_spec t1.2.1 (maskVal ty val >>> 32).toUInt32
        have e02 := sym32ArenaExt_trans t1.1 t2.1
        refine ⟨sym32ArenaExt_trans s0.1 e02, t2.2.1, symVecBound_set (symVecBound_ext e02 hB0) (Nat.lt_of_lt_of_le t1.2.2.1 t2.1.1) ?_⟩
        cases ty.is64
        · exact Nat.lt_of_lt_of_le s0.2.2.1 e02.1
        · exact t2.2.2.1
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | copy dst src =>
      by_cases hd : (dst < vlo.length && dst < vhi.length && dst < vdef.length) = true
      · simp only [hd, ↓reduceIte] at h
        cases h1 : vlo[src]? <;> cases h2 : vhi[src]? <;> cases h3 : vdef[src]? <;> simp [h1, h2, h3] at h
        case some.some.some lo hi b =>
          cases b <;> simp at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨s0.1, s0.2.1, symVecBound_set hB0 (hB0.1 src lo h1 h3) (hB0.2 src hi h2 h3)⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | binary dst op opTy lhs rhs =>
      by_cases hd : (dst < vlo.length && dst < vhi.length && dst < vdef.length) = true
      · simp only [hd, ↓reduceIte] at h
        cases h1 : vlo[lhs]? <;> cases h2 : vhi[lhs]? <;> cases h3 : vdef[lhs]? <;>
        cases h4 : vlo[rhs]? <;> cases h5 : vhi[rhs]? <;> cases h6 : vdef[rhs]? <;>
        simp [h1, h2, h3, h4, h5, h6] at h
        case some.some.some.some.some.some alo ahi bl blo bhi br =>
          cases bl <;> cases br <;> simp at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          have tb := lowerBinOpSym_wf_ext s0.2.1 op opTy (hB0.1 lhs alo h1 h3) (hB0.2 lhs ahi h2 h3) (hB0.1 rhs blo h4 h6) (hB0.2 rhs bhi h5 h6)
          exact ⟨sym32ArenaExt_trans s0.1 tb.1, tb.2.1, symVecBound_set (symVecBound_ext tb.1 hB0) tb.2.2.1 tb.2.2.2⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | cast dst op srcTy dstTy src =>
      by_cases hd : (dst < vlo.length && dst < vhi.length && dst < vdef.length) = true
      · simp only [hd, ↓reduceIte] at h
        cases h1 : vlo[src]? <;> cases h2 : vhi[src]? <;> cases h3 : vdef[src]? <;> simp [h1, h2, h3] at h
        case some.some.some slo shi b =>
          cases b <;> simp at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          have tc := lowerCastSym_wf_ext s0.2.1 op srcTy dstTy (hB0.1 src slo h1 h3) (hB0.2 src shi h2 h3)
          exact ⟨sym32ArenaExt_trans s0.1 tc.1, tc.2.1, symVecBound_set (symVecBound_ext tc.1 hB0) tc.2.2.1 tc.2.2.2⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | load dst w signed dstTy addr =>
      by_cases hd : (dst < vlo.length && dst < vhi.length && dst < vdef.length) = true
      · simp only [hd, ↓reduceIte] at h
        cases h1 : vlo[addr]? <;> cases h2 : vdef[addr]? <;> simp [h1, h2] at h
        case some.some aSym b =>
          cases b <;> simp at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          have tl := irLowerLoad_wf_ext s0.2.1 w signed dstTy (hB0.1 addr aSym h1 h2) effs
          exact ⟨sym32ArenaExt_trans s0.1 tl.1, tl.2.1, symVecBound_set (symVecBound_ext tl.1 hB0) tl.2.2.1 tl.2.2.2⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | store w addr val =>
      cases h1 : vlo[addr]? <;> cases h2 : vdef[addr]? <;>
      cases h3 : vlo[val]? <;> cases h4 : vhi[val]? <;> cases h5 : vdef[val]? <;>
      simp [h1, h2, h3, h4, h5] at h
      case some.some.some.some.some aSym ba vloSym vhiSym bv =>
        cases ba <;> cases bv <;> simp at h
        cases w with
        | byte | half | word =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
            exact ⟨s0.1, s0.2.1, hB0⟩
        | dword =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
            have t1 := c32_spec s0.2.1 4
            have t2 := mkOp32_wf_ext t1.2.1 .add (Nat.lt_of_lt_of_le (hB0.1 addr aSym h1 h2) t1.1.1) t1.2.2.1
            exact ⟨sym32ArenaExt_trans s0.1 (sym32ArenaExt_trans t1.1 t2.1), t2.2.1, symVecBound_ext (sym32ArenaExt_trans t1.1 t2.1) hB0⟩
  | call dst callee args =>
      by_cases hd : (dst < vlo.length && dst < vhi.length && dst < vdef.length) = true
      · simp only [hd, ↓reduceIte] at h
        cases h1 : m.functions[callee]? <;> cases h2 : flattenCallArgs f vlo vhi vdef args <;> simp [h1, h2] at h
        case some.some cf flat =>
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          have t1 := arenaIntern32_spec s0.2.1 (nd := .effLo effs.length) trivial
          have t2 := arenaIntern32_spec t1.2.1 (nd := .effHi effs.length) trivial
          have e02 := sym32ArenaExt_trans t1.1 t2.1
          refine ⟨sym32ArenaExt_trans s0.1 e02, t2.2.1, symVecBound_set (symVecBound_ext e02 hB0) (Nat.lt_of_lt_of_le t1.2.2.1 t2.1.1) ?_⟩
          cases cf.retTy.is64
          · exact Nat.lt_of_lt_of_le s0.2.2.1 e02.1
          · exact t2.2.2.1
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem irLowerInstrs_wf_bound {m : ModuleV2} {f : FunctionV2} :
    ∀ (instrs : List InstrV2) {n nEnd : List Sym32} {vlo vhi vloEnd vhiEnd : List Nat}
      {vdef vdefEnd : List Bool} {effs effsEnd : List MachEffect},
      Sym32ArenaWF n → SymVecBound n vlo vhi vdef →
      irLowerInstrs m f n instrs vlo vhi vdef effs = some (nEnd, vloEnd, vhiEnd, vdefEnd, effsEnd) →
      Sym32ArenaExt n nEnd ∧ Sym32ArenaWF nEnd ∧ SymVecBound nEnd vloEnd vhiEnd vdefEnd
  | [], n, nEnd, vlo, vhi, vloEnd, vhiEnd, vdef, vdefEnd, effs, effsEnd, hWF, hB, h => by
      simp only [irLowerInstrs, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨sym32ArenaExt_refl n, hWF, hB⟩
  | i :: rest, n, nEnd, vlo, vhi, vloEnd, vhiEnd, vdef, vdefEnd, effs, effsEnd, hWF, hB, h => by
      simp only [irLowerInstrs] at h
      cases h1 : irLowerOneInstr m f n vlo vhi vdef effs i with
      | none => simp [h1] at h
      | some r1 =>
          rcases r1 with ⟨n1, vlo1, vhi1, vdef1, effs1⟩
          simp only [h1] at h
          rcases irLowerOneInstr_wf_bound hWF hB h1 with ⟨he1, hwf1, hb1⟩
          rcases irLowerInstrs_wf_bound rest hwf1 hb1 h with ⟨he2, hwf2, hb2⟩
          exact ⟨sym32ArenaExt_trans he1 he2, hwf2, hb2⟩

/-- `lowerIrBlockSym` preserves `Sym32ArenaWF`. -/
theorem lowerIrBlockSym_wf {nodes nodesEnd : List Sym32} {m : ModuleV2} {f : FunctionV2}
    {block : BlockV2} {irSym : IrBlockSym}
    (hWF : Sym32ArenaWF nodes)
    (hLower : lowerIrBlockSym nodes m f block = some (nodesEnd, irSym)) :
    Sym32ArenaWF nodesEnd := by
  unfold lowerIrBlockSym at hLower; dsimp only at hLower
  have hB0 : SymVecBound nodes (List.replicate f.valueTypes.length 0)
      (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length false) := by
    constructor
    · intro _ _ _ h3; simp only [List.getElem?_replicate] at h3; split at h3 <;> cases h3
    · intro _ _ _ h3; simp only [List.getElem?_replicate] at h3; split at h3 <;> cases h3
  cases hbp : bindIrBlockParams f nodes block.params 0
      (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length 0)
      (List.replicate f.valueTypes.length false) with
  | none => simp [hbp] at hLower
  | some r1 =>
      rcases r1 with ⟨n1, vlo1, vhi1, vdef1⟩; simp only [hbp] at hLower
      rcases bindIrBlockParams_wf_bound block.params 0 hWF hB0 hbp with ⟨_, hwf1, hb1⟩
      cases hirI : irLowerInstrs m f n1 block.instrs vlo1 vhi1 vdef1 [] with
      | none => simp [hirI] at hLower
      | some r2 =>
          rcases r2 with ⟨n2, vlo2, vhi2, vdef2, effs⟩; simp only [hirI] at hLower
          rcases irLowerInstrs_wf_bound block.instrs hwf1 hb1 hirI with ⟨_, hwf2, hb2⟩
          have s3 := c32_spec hwf2 0
          cases hTerm : block.term with
          | trap => simp [hTerm] at hLower; rcases hLower with ⟨rfl, _⟩; exact s3.2.1
          | ret val =>
              simp [hTerm] at hLower
              split at hLower <;> cases hLower; exact s3.2.1
          | jump target args =>
              simp [hTerm] at hLower
              split at hLower <;> cases hLower; exact s3.2.1
          | brIf cond tt ta et ea =>
              simp only [hTerm] at hLower
              cases hcty : f.valueTypes[cond]? <;> cases hv1 : vlo2[cond]? <;>
              cases hv2 : vhi2[cond]? <;> cases hv3 : vdef2[cond]? <;>
              simp [hcty, hv1, hv2, hv3] at hLower
              case some.some.some.some cty clo chi b =>
                cases b <;> simp at hLower
                cases hg1 : gatherEdgePairs vlo2 vhi2 vdef2 ta <;>
                cases hg2 : gatherEdgePairs vlo2 vhi2 vdef2 ea <;> simp [hg1, hg2] at hLower
                rcases hLower with ⟨rfl, _⟩
                exact (mkOp32_wf_ext s3.2.1 .or (Nat.lt_of_lt_of_le (hb2.1 cond clo hv1 hv3) s3.1.1)
                  (Nat.lt_of_lt_of_le (hb2.2 cond chi hv2 hv3) s3.1.1)).2.1

private theorem irLowerInstrs_ext_effs {m : ModuleV2} {f : FunctionV2} :
    ∀ (instrs : List InstrV2) {n nEnd : List Sym32} {vlo vhi vloEnd vhiEnd : List Nat}
      {vdef vdefEnd : List Bool} {effs effsEnd : List MachEffect},
      irLowerInstrs m f n instrs vlo vhi vdef effs = some (nEnd, vloEnd, vhiEnd, vdefEnd, effsEnd) →
      Sym32ArenaExt n nEnd ∧ ∃ newEffs, effsEnd = effs ++ newEffs
  | [], n, nEnd, vlo, vhi, vloEnd, vhiEnd, vdef, vdefEnd, effs, effsEnd, h => by
      simp only [irLowerInstrs, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _, _, _, rfl⟩
      exact ⟨sym32ArenaExt_refl n, [], by simp⟩
  | i :: rest, n, nEnd, vlo, vhi, vloEnd, vhiEnd, vdef, vdefEnd, effs, effsEnd, h => by
      simp only [irLowerInstrs] at h
      cases h1 : irLowerOneInstr m f n vlo vhi vdef effs i with
      | none => simp [h1] at h
      | some r1 =>
          rcases r1 with ⟨n1, vlo1, vhi1, vdef1, effs1⟩
          simp only [h1] at h
          have he1 := irLowerOneInstr_ext_effs h1
          have he2 := irLowerInstrs_ext_effs rest h
          rcases he1.2 with ⟨ne1, hne1⟩
          rcases he2.2 with ⟨ne2, hne2⟩
          exact ⟨sym32ArenaExt_trans he1.1 he2.1, ne1 ++ ne2, by rw [hne2, hne1, List.append_assoc]⟩

private theorem memLoadLE_err_ne_trapped {mem : List UInt8} {addr : UInt32} {w : MemWidth} {e : EvalErrorV2}
    (h : memLoadLE mem addr w = .error e) : e ≠ .trapped := by
  unfold memLoadLE at h; dsimp only at h
  by_cases h1 : (addr.toNat % w.bytes != 0) = true
  · simp [h1] at h; subst h; decide
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (w.bytes > mem.length || addr.toNat > mem.length - w.bytes) = true
    · simp [h2] at h; subst h; decide
    · simp [h2] at h

private theorem memStoreLE_err_ne_trapped {mem : List UInt8} {addr : UInt32} {w : MemWidth} {val : UInt64} {e : EvalErrorV2}
    (h : memStoreLE mem addr w val = .error e) : e ≠ .trapped := by
  unfold memStoreLE at h; dsimp only at h
  by_cases h1 : (addr.toNat % w.bytes != 0) = true
  · simp [h1] at h; subst h; decide
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (w.bytes > mem.length || addr.toNat > mem.length - w.bytes) = true
    · simp [h2] at h; subst h; decide
    · simp [h2] at h

private theorem gatherArgs_err_ne_trapped {env : List UInt64} :
    ∀ {args : List Nat} {e : EvalErrorV2}, gatherArgs env args = .error e → e ≠ .trapped
  | [], _, h => by simp [gatherArgs] at h
  | a :: as, e, h => by
      unfold gatherArgs at h
      cases ha : env[a]? with
      | none => simp [ha] at h; subst h; decide
      | some v =>
          simp only [ha] at h
          cases ht : gatherArgs env as with
          | error e' => simp [ht] at h; subst h; exact gatherArgs_err_ne_trapped ht
          | ok vs => simp [ht] at h

private theorem bindParams_err_ne_trapped {numVals : Nat} {vts : List IntTy} {params : List Nat} {vals : List UInt64} {e : EvalErrorV2}
    (h : bindParams numVals vts params vals = .error e) : e ≠ .trapped := by
  unfold bindParams at h
  by_cases hl : (params.length != vals.length) = true
  · simp [hl] at h; subst h; decide
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    have hGo : ∀ ps vs acc e', bindParams.go vts ps vs acc = .error e' → e' ≠ .trapped := by
      intro ps; induction ps with
      | nil => intro vs acc e' hg; cases vs <;> simp [bindParams.go] at hg; subst hg; decide
      | cons p ps ih =>
          intro vs acc e' hg; cases vs with
          | nil => simp [bindParams.go] at hg; subst hg; decide
          | cons v vs =>
              unfold bindParams.go at hg
              cases hpt : vts[p]? with
              | none => simp [hpt] at hg; subst hg; decide
              | some ty =>
                  simp only [hpt] at hg
                  by_cases hlt : p < acc.length
                  · simp only [hlt, ↓reduceIte] at hg; exact ih vs _ e' hg
                  · simp only [hlt, ↓reduceIte] at hg; cases hg; decide
    exact hGo params vals _ _ h

private theorem irLowerOneInstr_sim_step {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2} {f : FunctionV2} {fi bi : Nat}
    {instr : InstrV2} {rest : List InstrV2}
    {nodes n1 : List Sym32} {mb : UInt32} {ps : List UInt64}
    {effs effs1 : List MachEffect} {effPrefix : List (UInt32 × UInt32)}
    {vlo vhi vlo1 vhi1 : List Nat} {vdef defG defB defG2 defB2 vdef1 : List Bool}
    {env : List UInt64} {mem0 : List UInt8} {fuel0 : Nat} {res : Except EvalErrorV2 (UInt64 × List UInt8 × Nat)}
    (hWF : Sym32ArenaWF nodes)
    (hEffLen : effPrefix.length = effs.length)
    (hMemLen : mem0.length ≤ 4294967296)
    (hRel : SymEnvRel f nodes mb ps effPrefix vlo vhi vdef defB env)
    (hVal : validateBlockInstrs m f (instr :: rest) defG defB = some (defG2, defB2))
    (hIr : irLowerOneInstr m f nodes vlo vhi vdef effs instr = some (n1, vlo1, vhi1, vdef1, effs1))
    (hEv : evalV2Core m fuel0 mem0 (.instrs fi bi (instr :: rest) env) = res)
    (hRes : (∃ retVal finalMem finalFuel, res = .ok (retVal, finalMem, finalFuel)) ∨ res = .error .trapped)
    (hPeak : evalV2CorePeak fw m fuel0 mem0 (.instrs fi bi (instr :: rest) env) ≤ peakBound) :
    (∃ defG1 defB1 env1 mem1 fuel1 stepEffs stepVals,
      Sym32ArenaExt nodes n1 ∧ Sym32ArenaWF n1 ∧
      effs1 = effs ++ stepEffs ∧
      stepVals.length = stepEffs.length ∧
      mem1.length = mem0.length ∧
      fuel1 ≤ fuel0 ∧
      validateBlockInstrs m f rest defG1 defB1 = some (defG2, defB2) ∧
      evalV2Core m fuel1 mem1 (.instrs fi bi rest env1) = res ∧
      evalV2CorePeak fw m fuel1 mem1 (.instrs fi bi rest env1) ≤ peakBound ∧
      (∀ tail, ExecMachEffects fw peakBound m n1 mb ps ((effPrefix ++ stepVals) ++ tail)
        effs.length stepEffs mem0 fuel0 mem1 fuel1) ∧
      SymEnvRel f n1 mb ps (effPrefix ++ stepVals) vlo1 vhi1 vdef1 defB1 env1)
    ∨
    (∃ stepEffs,
      res = .error .trapped ∧
      Sym32ArenaExt nodes n1 ∧ Sym32ArenaWF n1 ∧
      effs1 = effs ++ stepEffs ∧
      (∀ tail, ExecMachEffectsTrap fw peakBound m n1 mb ps (effPrefix ++ tail)
        effs.length stepEffs mem0 fuel0)) := by
  unfold irLowerOneInstr at hIr
  have ⟨n0, z0, hp0⟩ := pair_exists (c32 nodes 0); rw [hp0] at hIr; dsimp only at hIr
  have s0 := c32_step hWF 0 hp0
  rw [evalV2Core.eq_def] at hEv
  rw [evalV2CorePeak.eq_def] at hPeak
  cases instr with
  | const dst ty val =>
      rw [validateBlockInstrs] at hVal; dsimp only at hVal hIr hEv hPeak
      cases hLenBad : (defG.length != f.valueTypes.length || defB.length != f.valueTypes.length) with
      | true => simp [hLenBad] at hVal
      | false =>
        simp only [hLenBad, Bool.false_eq_true, ↓reduceIte] at hVal
        cases hdg : defG[dst]? with
        | none => simp [hdg] at hVal
        | some b =>
            cases b with
            | true => simp [hdg] at hVal
            | false =>
                simp only [hdg] at hVal
                cases hty : f.valueTypes[dst]? with
                | none => simp [hty] at hVal
                | some dty =>
                    simp only [hty] at hVal
                    split at hVal
                    · rename_i hEqTy
                      have hdty : dty = ty := beq_iff_eq.mp hEqTy; subst hdty
                      have hdst : dst < f.valueTypes.length := getElem?_some_lt hty
                      simp only [hRel.lenLo, hRel.lenHi, hRel.lenDef, hdst, decide_true, Bool.and_self, ↓reduceIte] at hIr
                      have ⟨nA, loId, hpA⟩ := pair_exists (c32 n0 (maskVal dty val).toUInt32); rw [hpA] at hIr; dsimp only at hIr
                      have sA := c32_step s0.2.1 (maskVal dty val).toUInt32 hpA
                      have ⟨nB, hiValId, hpB⟩ := pair_exists (c32 nA (maskVal dty val >>> 32).toUInt32); rw [hpB] at hIr; dsimp only at hIr
                      have sB := c32_step sA.2.1 (maskVal dty val >>> 32).toUInt32 hpB
                      simp only [Option.some.injEq, Prod.mk.injEq] at hIr
                      rcases hIr with ⟨rfl, rfl, rfl, rfl, rfl⟩
                      have hdstEnv : dst < env.length := by rw [hRel.lenEnv]; exact hdst
                      simp only [hdstEnv, ↓reduceIte] at hEv hPeak
                      have e0B := sym32ArenaExt_trans s0.1 (sym32ArenaExt_trans sA.1 sB.1)
                      have hLoEq : SymValEq nB mb ps effPrefix loId (lo32 (maskVal dty val)) :=
                        ⟨Nat.lt_of_lt_of_le sA.2.2.1 sB.1.1, fun tail => by
                          rw [evalSym32_ext sB.1 mb ps _ loId sA.2.2.1, sA.2.2.2.2]; rfl⟩
                      have hHiEq : SymValEq nB mb ps effPrefix (if dty.is64 then hiValId else z0) (hi32 (maskVal dty val)) := by
                        cases h64 : dty.is64 with
                        | true =>
                            simp only [↓reduceIte]
                            exact ⟨sB.2.2.1, fun tail => by rw [sB.2.2.2.2]; rfl⟩
                        | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte]
                            exact ⟨Nat.lt_of_lt_of_le s0.2.2.1 (sym32ArenaExt_trans sA.1 sB.1).1, fun tail => by
                              rw [evalSym32_ext (sym32ArenaExt_trans sA.1 sB.1) mb ps _ z0 s0.2.2.1,
                                s0.2.2.2.2, hi32_maskVal_non64 dty val h64]⟩
                      refine Or.inl ⟨defG.set dst true, defB.set dst true, env.set dst (maskVal dty val),
                        mem0, fuel0, [], [], e0B, sB.2.1, by simp, rfl, rfl, Nat.le_refl _,
                        hVal, hEv, hPeak, fun _ => .nil _ _ _, ?_⟩
                      simpa using symEnvRel_set (symEnvRel_ext e0B hRel) hdst hty (maskVal_idem dty val) hLoEq hHiEq
                    · cases hVal
  | copy dst src =>
      rw [validateBlockInstrs] at hVal; dsimp only at hVal hIr hEv hPeak
      cases hLenBad : (defG.length != f.valueTypes.length || defB.length != f.valueTypes.length) with
      | true => simp [hLenBad] at hVal
      | false =>
        simp only [hLenBad, Bool.false_eq_true, ↓reduceIte] at hVal
        cases hdg : defG[dst]? with
        | none => simp [hdg] at hVal
        | some b =>
            cases b with
            | true => simp [hdg] at hVal
            | false =>
                simp only [hdg] at hVal
                cases hds : defB[src]? with
                | none => simp [hds] at hVal
                | some bs =>
                    cases bs with
                    | false => simp [hds] at hVal
                    | true =>
                        rcases hRel.vals src hds with ⟨sty, sval, slo, shi, hsty, hsval, hsl, hsh, hsm, hslo, hshi⟩
                        simp only [hds, hsty] at hVal
                        cases hdt : f.valueTypes[dst]? with
                        | none => simp [hdt] at hVal
                        | some dty =>
                            simp only [hdt] at hVal
                            split at hVal
                            · rename_i hEqTy
                              have hd : dty = sty := beq_iff_eq.mp hEqTy; subst hd
                              have hdst : dst < f.valueTypes.length := getElem?_some_lt hdt
                              have hvds : vdef[src]? = some true := by rw [hRel.defEq]; exact hds
                              simp only [hRel.lenLo, hRel.lenHi, hRel.lenDef, hdst, decide_true, Bool.and_self,
                                ↓reduceIte, hsl, hsh, hvds, Option.some.injEq, Prod.mk.injEq] at hIr
                              rcases hIr with ⟨rfl, rfl, rfl, rfl, rfl⟩
                              have hdstEnv : dst < env.length := by rw [hRel.lenEnv]; exact hdst
                              simp only [hsval, hdstEnv, ↓reduceIte] at hEv hPeak
                              refine Or.inl ⟨defG.set dst true, defB.set dst true, env.set dst sval,
                                mem0, fuel0, [], [], s0.1, s0.2.1, by simp, rfl, rfl, Nat.le_refl _,
                                hVal, hEv, hPeak, fun _ => .nil _ _ _, ?_⟩
                              simpa using symEnvRel_set (symEnvRel_ext s0.1 hRel) hdst hdt hsm
                                (symValEq_ext s0.1 hslo) (symValEq_ext s0.1 hshi)
                            · cases hVal
  | binary dst op opTy lhs rhs =>
      rw [validateBlockInstrs] at hVal; dsimp only at hVal hIr hEv hPeak
      cases hLenBad : (defG.length != f.valueTypes.length || defB.length != f.valueTypes.length) with
      | true => simp [hLenBad] at hVal
      | false =>
        simp only [hLenBad, Bool.false_eq_true, ↓reduceIte] at hVal
        cases hdg : defG[dst]? with
        | none => simp [hdg] at hVal
        | some b =>
            cases b with
            | true => simp [hdg] at hVal
            | false =>
                simp only [hdg] at hVal
                have hdl : defB[lhs]? = some true := by
                  cases h : defB[lhs]? with
                  | none => simp [h] at hVal
                  | some b => cases b with | false => simp [h] at hVal | true => rfl
                have hdr : defB[rhs]? = some true := by
                  cases h : defB[rhs]? with
                  | none => simp [hdl, h] at hVal
                  | some b => cases b with | false => simp [hdl, h] at hVal | true => rfl
                simp only [hdl, hdr] at hVal
                rcases hRel.vals lhs hdl with ⟨lty, lval, llo, lhi, hlty, hlval, hll, hlh, hlm, hsloL, hshiL⟩
                rcases hRel.vals rhs hdr with ⟨rty, rval, rlo, rhi, hrty, hrval, hrl, hrh, hrm, hsloR, hshiR⟩
                simp only [hlty, hrty] at hVal
                cases hdt : f.valueTypes[dst]? with
                | none => simp [hdt] at hVal
                | some dty =>
                    simp only [hdt] at hVal
                    split at hVal
                    · rename_i hChk
                      simp only [Bool.and_eq_true, beq_iff_eq] at hChk
                      rcases hChk with ⟨⟨hLty, hRty⟩, hDty⟩
                      rw [hLty] at hlm; rw [hRty] at hrm
                      have hdst : dst < f.valueTypes.length := getElem?_some_lt hdt
                      have hvdl : vdef[lhs]? = some true := by rw [hRel.defEq]; exact hdl
                      have hvdr : vdef[rhs]? = some true := by rw [hRel.defEq]; exact hdr
                      simp only [hRel.lenLo, hRel.lenHi, hRel.lenDef, hdst, decide_true, Bool.and_self,
                        ↓reduceIte, hll, hlh, hvdl, hrl, hrh, hvdr] at hIr
                      have ⟨nA, pA, hp1⟩ := pair_exists (lowerBinOpSym n0 op opTy llo lhi rlo rhi)
                      have ⟨loId, hiId, hp2⟩ := pair_exists pA
                      rw [hp2] at hp1
                      rw [hp1] at hIr; simp only [Option.some.injEq, Prod.mk.injEq] at hIr
                      rcases hIr with ⟨rfl, rfl, rfl, rfl, rfl⟩
                      have hdstEnv : dst < env.length := by rw [hRel.lenEnv]; exact hdst
                      simp only [hlval, hrval, hdstEnv, ↓reduceIte] at hEv hPeak
                      have hAL0 := symValEq_ext s0.1 hsloL
                      have hAH0 := symValEq_ext s0.1 hshiL
                      have hBL0 := symValEq_ext s0.1 hsloR
                      have hBH0 := symValEq_ext s0.1 hshiR
                      have hSpec0 := lowerBinOpSym_spec s0.2.1 op opTy hAL0.1 hAH0.1 hBL0.1 hBH0.1 hlm hrm
                        (hAL0.2 []) (hAH0.2 []) (hBL0.2 []) (hBH0.2 [])
                      rw [hp1] at hSpec0
                      have hResMask : maskVal dty (evalBinOpV2 op opTy lval rval) = evalBinOpV2 op opTy lval rval := by
                        rw [hDty]; exact evalBinOpV2_masked op opTy lval rval
                      have e0A := sym32ArenaExt_trans s0.1 hSpec0.1
                      refine Or.inl ⟨defG.set dst true, defB.set dst true, env.set dst (evalBinOpV2 op opTy lval rval),
                        mem0, fuel0, [], [], e0A, hSpec0.2.1, by simp, rfl, rfl, Nat.le_refl _,
                        hVal, hEv, hPeak, fun _ => .nil _ _ _, ?_⟩
                      have hResLo : SymValEq nA mb ps effPrefix loId (lo32 (evalBinOpV2 op opTy lval rval)) :=
                        ⟨hSpec0.2.2.1, fun tail => by
                          have hs := lowerBinOpSym_spec s0.2.1 op opTy hAL0.1 hAH0.1 hBL0.1 hBH0.1 hlm hrm
                            (hAL0.2 tail) (hAH0.2 tail) (hBL0.2 tail) (hBH0.2 tail)
                          rw [hp1] at hs; exact hs.2.2.2.2.1⟩
                      have hResHi : SymValEq nA mb ps effPrefix hiId (hi32 (evalBinOpV2 op opTy lval rval)) :=
                        ⟨hSpec0.2.2.2.1, fun tail => by
                          have hs := lowerBinOpSym_spec s0.2.1 op opTy hAL0.1 hAH0.1 hBL0.1 hBH0.1 hlm hrm
                            (hAL0.2 tail) (hAH0.2 tail) (hBL0.2 tail) (hBH0.2 tail)
                          rw [hp1] at hs; exact hs.2.2.2.2.2⟩
                      simpa using symEnvRel_set (symEnvRel_ext e0A hRel) hdst hdt hResMask hResLo hResHi
                    · cases hVal
  | cast dst op srcTy dstTy src =>
      rw [validateBlockInstrs] at hVal; dsimp only at hVal hIr hEv hPeak
      cases hLenBad : (defG.length != f.valueTypes.length || defB.length != f.valueTypes.length) with
      | true => simp [hLenBad] at hVal
      | false =>
        simp only [hLenBad, Bool.false_eq_true, ↓reduceIte] at hVal
        cases hdg : defG[dst]? with
        | none => simp [hdg] at hVal
        | some b =>
            cases b with
            | true => simp [hdg] at hVal
            | false =>
                simp only [hdg] at hVal
                cases hds : defB[src]? with
                | none => simp [hds] at hVal
                | some bs =>
                    cases bs with
                    | false => simp [hds] at hVal
                    | true =>
                        rcases hRel.vals src hds with ⟨sty, sval, slo, shi, hsty, hsval, hsl, hsh, hsm, hslo, hshi⟩
                        simp only [hds, hsty] at hVal
                        cases hdt : f.valueTypes[dst]? with
                        | none => simp [hdt] at hVal
                        | some dty =>
                            simp only [hdt] at hVal
                            split at hVal
                            · rename_i hChk
                              simp only [Bool.and_eq_true, beq_iff_eq] at hChk
                              rcases hChk with ⟨⟨hValid, hSty⟩, hDty⟩
                              rw [hSty] at hsm
                              have hdst : dst < f.valueTypes.length := getElem?_some_lt hdt
                              have hvds : vdef[src]? = some true := by rw [hRel.defEq]; exact hds
                              simp only [hRel.lenLo, hRel.lenHi, hRel.lenDef, hdst, decide_true, Bool.and_self,
                                ↓reduceIte, hsl, hsh, hvds] at hIr
                              have ⟨nA, pA, hp1⟩ := pair_exists (lowerCastSym n0 op srcTy dstTy slo shi)
                              have ⟨loId, hiId, hp2⟩ := pair_exists pA
                              rw [hp2] at hp1
                              rw [hp1] at hIr; simp only [Option.some.injEq, Prod.mk.injEq] at hIr
                              rcases hIr with ⟨rfl, rfl, rfl, rfl, rfl⟩
                              have hdstEnv : dst < env.length := by rw [hRel.lenEnv]; exact hdst
                              simp only [hsval, hdstEnv, ↓reduceIte] at hEv hPeak
                              have hSL0 := symValEq_ext s0.1 hslo
                              have hSH0 := symValEq_ext s0.1 hshi
                              have hSpec0 := lowerCastSym_spec s0.2.1 op srcTy dstTy hValid hSL0.1 hSH0.1 hsm
                                (hSL0.2 []) (hSH0.2 [])
                              rw [hp1] at hSpec0
                              have hResMask : maskVal dty (evalCastV2 op srcTy dstTy sval) = evalCastV2 op srcTy dstTy sval := by
                                rw [hDty]; cases op <;> simp [evalCastV2, maskVal_idem]
                              have e0A := sym32ArenaExt_trans s0.1 hSpec0.1
                              refine Or.inl ⟨defG.set dst true, defB.set dst true, env.set dst (evalCastV2 op srcTy dstTy sval),
                                mem0, fuel0, [], [], e0A, hSpec0.2.1, by simp, rfl, rfl, Nat.le_refl _,
                                hVal, hEv, hPeak, fun _ => .nil _ _ _, ?_⟩
                              have hResLo : SymValEq nA mb ps effPrefix loId (lo32 (evalCastV2 op srcTy dstTy sval)) :=
                                ⟨hSpec0.2.2.1, fun tail => by
                                  have hs := lowerCastSym_spec s0.2.1 op srcTy dstTy hValid hSL0.1 hSH0.1 hsm
                                    (hSL0.2 tail) (hSH0.2 tail)
                                  rw [hp1] at hs; exact hs.2.2.2.2.1⟩
                              have hResHi : SymValEq nA mb ps effPrefix hiId (hi32 (evalCastV2 op srcTy dstTy sval)) :=
                                ⟨hSpec0.2.2.2.1, fun tail => by
                                  have hs := lowerCastSym_spec s0.2.1 op srcTy dstTy hValid hSL0.1 hSH0.1 hsm
                                    (hSL0.2 tail) (hSH0.2 tail)
                                  rw [hp1] at hs; exact hs.2.2.2.2.2⟩
                              simpa using symEnvRel_set (symEnvRel_ext e0A hRel) hdst hdt hResMask hResLo hResHi
                            · cases hVal
  | load dst width signed dstTy addr =>
      rw [validateBlockInstrs] at hVal; dsimp only at hVal hIr hEv hPeak
      cases hLenBad : (defG.length != f.valueTypes.length || defB.length != f.valueTypes.length) with
      | true => simp [hLenBad] at hVal
      | false =>
        simp only [hLenBad, Bool.false_eq_true, ↓reduceIte] at hVal
        split at hVal
        · cases hVal
        · cases hdg : defG[dst]? with
          | none => simp [hdg] at hVal
          | some b =>
              cases b with
              | true => simp [hdg] at hVal
              | false =>
                  simp only [hdg] at hVal
                  cases hda : defB[addr]? with
                  | none => simp [hda] at hVal
                  | some ba =>
                      cases ba with
                      | false => simp [hda] at hVal
                      | true =>
                          rcases hRel.vals addr hda with ⟨aty, aval, alo, ahi, haty, haval, hal, _, ham, hsloA, _⟩
                          simp only [hda, haty] at hVal
                          cases hdt : f.valueTypes[dst]? with
                          | none => simp [hdt] at hVal
                          | some dty =>
                              simp only [hdt] at hVal
                              split at hVal
                              · rename_i hChk
                                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hChk
                                rcases hChk with ⟨⟨hAty, hWLe⟩, hDty⟩
                                subst hAty; subst hDty
                                have hdst : dst < f.valueTypes.length := getElem?_some_lt hdt
                                have hvda : vdef[addr]? = some true := by rw [hRel.defEq]; exact hda
                                simp only [hRel.lenLo, hRel.lenHi, hRel.lenDef, hdst, decide_true, Bool.and_self,
                                  ↓reduceIte, hal, hvda] at hIr
                                have ⟨nA, effsA, loId, hiId, hpA⟩ : ∃ nA effsA loId hiId,
                                    irLowerLoad n0 width signed dty alo effs = (nA, effsA, loId, hiId) :=
                                  ⟨(irLowerLoad n0 width signed dty alo effs).1,
                                   (irLowerLoad n0 width signed dty alo effs).2.1,
                                   (irLowerLoad n0 width signed dty alo effs).2.2.1,
                                   (irLowerLoad n0 width signed dty alo effs).2.2.2, rfl⟩
                                rw [hpA] at hIr; simp only [Option.some.injEq, Prod.mk.injEq] at hIr
                                rcases hIr with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                have hdstEnv : dst < env.length := by rw [hRel.lenEnv]; exact hdst
                                simp only [haval, hdstEnv, ↓reduceIte] at hEv hPeak
                                cases hld : memLoadLE mem0 aval.toUInt32 width with
                                | error e =>
                                    simp [hld] at hEv
                                    cases hRes with
                                    | inl hOk => rcases hOk with ⟨_, _, _, h⟩; rw [h] at hEv; cases hEv
                                    | inr hTr => rw [hTr] at hEv; cases hEv; exact (memLoadLE_err_ne_trapped hld rfl).elim
                                | ok raw =>
                                    simp only [hld] at hEv hPeak
                                    have hAddr0 : SymValEq n0 mb ps effPrefix alo aval.toUInt32 :=
                                      symValEq_ext s0.1 hsloA
                                    have hSpec := irLowerLoad_spec (fw := fw) (peakBound := peakBound) (m := m) s0.2.1 hEffLen hMemLen hWLe hAddr0 hld (signed := signed) (fuel := fuel0)
                                    rw [hpA] at hSpec
                                    rcases hSpec with ⟨stepEffs, stepVals, e0A, wfA, hEffEq, hLenSV, hExec, hLoEq, hHiEq⟩
                                    let loaded := if signed then maskVal dty (sextToU64 width.asIntTy raw) else maskVal dty raw
                                    have hLoadMask : maskVal dty loaded = loaded := by
                                      dsimp only [loaded]; cases signed <;> exact maskVal_idem dty _
                                    have eTot := sym32ArenaExt_trans s0.1 e0A
                                    refine Or.inl ⟨defG.set dst true, defB.set dst true, env.set dst loaded,
                                      mem0, fuel0, stepEffs, stepVals, eTot, wfA, hEffEq, hLenSV, rfl, Nat.le_refl _,
                                      hVal, hEv, hPeak, hExec, ?_⟩
                                    exact symEnvRel_set (symEnvRel_append_effs (symEnvRel_ext eTot hRel))
                                      hdst hdt hLoadMask hLoEq hHiEq
                              · cases hVal
  | store width addr val =>
      rw [validateBlockInstrs] at hVal; dsimp only at hVal hIr hEv hPeak
      cases hLenBad : (defG.length != f.valueTypes.length || defB.length != f.valueTypes.length) with
      | true => simp [hLenBad] at hVal
      | false =>
        simp only [hLenBad, Bool.false_eq_true, ↓reduceIte] at hVal
        split at hVal
        · cases hVal
        · have hda : defB[addr]? = some true := by
            cases h : defB[addr]? with
            | none => simp [h] at hVal
            | some b => cases b with | false => simp [h] at hVal | true => rfl
          have hdv : defB[val]? = some true := by
            cases h : defB[val]? with
            | none => simp [hda, h] at hVal
            | some b => cases b with | false => simp [hda, h] at hVal | true => rfl
          simp only [hda, hdv] at hVal
          rcases hRel.vals addr hda with ⟨aty, aval, alo, _, haty, haval, hal, _, _, hsloA, _⟩
          rcases hRel.vals val hdv with ⟨vty, vval, vloS, vhiS, hvty, hvval, hvl, hvh, _, hsloV, hshiV⟩
          simp only [haty, hvty] at hVal
          split at hVal
          · have hvda : vdef[addr]? = some true := by rw [hRel.defEq]; exact hda
            have hvdv : vdef[val]? = some true := by rw [hRel.defEq]; exact hdv
            simp only [hal, hvda, hvl, hvh, hvdv] at hIr
            simp only [haval, hvval] at hEv hPeak
            cases hst : memStoreLE mem0 aval.toUInt32 width vval with
            | error e =>
                simp [hst] at hEv
                cases hRes with
                | inl hOk => rcases hOk with ⟨_, _, _, h⟩; rw [h] at hEv; cases hEv
                | inr hTr => rw [hTr] at hEv; cases hEv; exact (memStoreLE_err_ne_trapped hst rfl).elim
            | ok mem1 =>
                simp only [hst] at hEv hPeak
                cases width with
                | dword =>
                    have ⟨nA, c4, hpA⟩ := pair_exists (c32 n0 4); rw [hpA] at hIr; dsimp only at hIr
                    have sA := c32_step s0.2.1 4 hpA
                    have ⟨nB, addrHi, hpB⟩ := pair_exists (mkOp32 nA .add alo c4); rw [hpB] at hIr; dsimp only at hIr
                    have sB := mkOp32_step sA.2.1 .add (Nat.lt_of_lt_of_le (symValEq_ext s0.1 hsloA).1 sA.1.1) sA.2.2.1 hpB
                    simp only [Option.some.injEq, Prod.mk.injEq] at hIr
                    rcases hIr with ⟨rfl, rfl, rfl, rfl, rfl⟩
                    rcases memStoreLE_dword_split hMemLen hst with ⟨memMid, hStLo, hStHi⟩
                    have e0B := sym32ArenaExt_trans s0.1 (sym32ArenaExt_trans sA.1 sB.1)
                    refine Or.inl ⟨defG, defB, env, mem1, fuel0,
                      [.store32 .word alo vloS, .store32 .word addrHi vhiS], [(0, 0), (0, 0)],
                      e0B, sB.2.1, by simp [List.append_assoc], rfl, memStoreLE_length hst, Nat.le_refl _,
                      hVal, hEv, hPeak, ?_, ?_⟩
                    · intro tail
                      have hA := symValEq_append_effs (newVals := [(0, 0), (0, 0)]) (symValEq_ext e0B hsloA)
                      have hVL := symValEq_append_effs (newVals := [(0, 0), (0, 0)]) (symValEq_ext e0B hsloV)
                      have hVH := symValEq_append_effs (newVals := [(0, 0), (0, 0)]) (symValEq_ext e0B hshiV)
                      have hAddrHi : evalSym32 nB mb ps ((effPrefix ++ [(0, 0), (0, 0)]) ++ tail) addrHi = aval.toUInt32 + 4 := by
                        rw [sB.2.2.2, evalRvAlu, evalSym32_ext (sym32ArenaExt_trans s0.1 sA.1) mb ps _ alo hsloA.1,
                          (symValEq_append_effs (newVals := [(0, 0), (0, 0)]) hsloA).2 tail, sA.2.2.2.2]; rfl
                      exact .store32 effs.length .word alo vloS [.store32 .word addrHi vhiS] mem0 memMid mem1 fuel0 fuel0
                        hA.1 hVL.1 (by decide) (by rw [hA.2 tail, hVL.2 tail]; exact hStLo)
                        (.store32 (effs.length + 1) .word addrHi vhiS [] memMid mem1 mem1 fuel0 fuel0
                          sB.2.2.1 hVH.1 (by decide) (by rw [hAddrHi, hVH.2 tail]; exact hStHi) (.nil _ _ _))
                    · exact symEnvRel_append_effs (symEnvRel_ext e0B hRel)
                | byte | half | word =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hIr
                    rcases hIr with ⟨rfl, rfl, rfl, rfl, rfl⟩
                    refine Or.inl ⟨defG, defB, env, mem1, fuel0,
                      [.store32 _ alo vloS], [(0, 0)],
                      s0.1, s0.2.1, rfl, rfl, memStoreLE_length hst, Nat.le_refl _,
                      hVal, hEv, hPeak, ?_, ?_⟩
                    · intro tail
                      have hA := symValEq_append_effs (newVals := [(0, 0)]) (symValEq_ext s0.1 hsloA)
                      have hV := symValEq_append_effs (newVals := [(0, 0)]) (symValEq_ext s0.1 hsloV)
                      exact .store32 effs.length _ alo vloS [] mem0 mem1 mem1 fuel0 fuel0
                        hA.1 hV.1 (by decide) (by rw [hA.2 tail, hV.2 tail, memStoreLE_lo32 _ _ _ _ (by decide)]; exact hst)
                        (.nil _ _ _)
                    · exact symEnvRel_append_effs (symEnvRel_ext s0.1 hRel)
          · cases hVal
  | call dst callee args =>
      rw [validateBlockInstrs] at hVal; dsimp only at hVal hIr hEv hPeak
      cases hLenBad : (defG.length != f.valueTypes.length || defB.length != f.valueTypes.length) with
      | true => simp [hLenBad] at hVal
      | false =>
        simp only [hLenBad, Bool.false_eq_true, ↓reduceIte] at hVal
        cases hdg : defG[dst]? with
        | none => simp [hdg] at hVal
        | some b =>
            cases b with
            | true => simp [hdg] at hVal
            | false =>
                simp only [hdg] at hVal
                split at hVal
                · rename_i hCCA
                  unfold checkCallArgs at hCCA
                  cases hcf : m.functions[callee]? with
                  | none => simp [hcf] at hCCA
                  | some cf =>
                      simp only [hcf] at hCCA
                      cases hdt : f.valueTypes[dst]? with
                      | none => simp [hdt] at hCCA
                      | some dty =>
                          simp only [hdt] at hCCA
                          cases hcb0 : cf.blocks[0]? with
                          | none => simp [hcb0] at hCCA
                          | some cb0 =>
                              simp only [hcb0, Bool.and_eq_true, beq_iff_eq] at hCCA
                              rcases hCCA with ⟨⟨⟨_, hLenArgs⟩, hRetTy⟩, hAllArgs⟩
                              subst hRetTy
                              have hdst : dst < f.valueTypes.length := getElem?_some_lt hdt
                              have hdstEnv : dst < env.length := by rw [hRel.lenEnv]; exact hdst
                              simp only [hdstEnv, ↓reduceIte] at hEv hPeak
                              cases hG : gatherArgs env args with
                              | error e =>
                                  simp [hG] at hEv
                                  cases hRes with
                                  | inl hOk => rcases hOk with ⟨_, _, _, h⟩; rw [h] at hEv; cases hEv
                                  | inr hTr => rw [hTr] at hEv; cases hEv; exact (gatherArgs_err_ne_trapped hG rfl).elim
                              | ok callArgs =>
                                  simp only [hG] at hEv hPeak
                                  cases fuel0 with
                                  | zero =>
                                      simp at hEv
                                      cases hRes with
                                      | inl hOk => rcases hOk with ⟨_, _, _, h⟩; rw [h] at hEv; cases hEv
                                      | inr hTr => rw [hTr] at hEv; cases hEv
                                  | succ fuel' =>
                                      simp only [hcf, hcb0] at hEv hPeak
                                      cases hbp : bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                                      | error e =>
                                          simp [hbp] at hEv
                                          cases hRes with
                                          | inl hOk => rcases hOk with ⟨_, _, _, h⟩; rw [h] at hEv; cases hEv
                                          | inr hTr => rw [hTr] at hEv; cases hEv; exact (bindParams_err_ne_trapped hbp rfl).elim
                                      | ok cenv =>
                                          simp only [hbp] at hEv hPeak
                                          cases hCall : evalV2Core m fuel' mem0 (.block callee 0 cenv) with
                                          | error e =>
                                              simp only [hCall] at hEv
                                              cases hRes with
                                              | inl hOk => rcases hOk with ⟨_, _, _, h⟩; rw [h] at hEv; cases hEv
                                              | inr hTr =>
                                                  rw [hTr] at hEv; cases hEv
                                                  simp only [hCall] at hPeak
                                                  have hCalleePeak : evalFuncV2Peak fw m callee callArgs mem0 (fuel' + 1) ≤ peakBound := by
                                                    unfold evalFuncV2Peak; simp only [hcf, hcb0, hbp]; exact hPeak
                                                  simp only [hRel.lenLo, hRel.lenHi, hRel.lenDef, hdst,
                                                    decide_true, Bool.and_self, ↓reduceIte, hcf] at hIr
                                                  cases hFlat : flattenCallArgs f vlo vhi vdef args with
                                                  | none => simp [hFlat] at hIr
                                                  | some flatArgs =>
                                                      simp only [hFlat] at hIr
                                                      have ⟨nA, effLoId, hpA⟩ := pair_exists (arenaIntern32 n0 (.effLo effs.length))
                                                      rw [hpA] at hIr; dsimp only at hIr
                                                      have sA : Sym32ArenaExt n0 nA ∧ Sym32ArenaWF nA ∧ effLoId < nA.length ∧
                                                          nA[effLoId]? = some (.effLo effs.length) := by
                                                        have h := arenaIntern32_spec s0.2.1 (nd := .effLo effs.length) trivial
                                                        rw [hpA] at h; exact h
                                                      have ⟨nB, effHiId, hpB⟩ := pair_exists (arenaIntern32 nA (.effHi effs.length))
                                                      rw [hpB] at hIr; dsimp only at hIr
                                                      have sB : Sym32ArenaExt nA nB ∧ Sym32ArenaWF nB ∧ effHiId < nB.length ∧
                                                          nB[effHiId]? = some (.effHi effs.length) := by
                                                        have h := arenaIntern32_spec sA.2.1 (nd := .effHi effs.length) trivial
                                                        rw [hpB] at h; exact h
                                                      simp only [Option.some.injEq, Prod.mk.injEq] at hIr
                                                      rcases hIr with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                                      have hFlatSim := flattenCallArgs_sim hRel args cb0.params callArgs flatArgs hLenArgs hAllArgs hG hFlat
                                                      have hEvalFunc : evalFuncV2 m callee callArgs mem0 (fuel' + 1) = .error .trapped := by
                                                        unfold evalFuncV2; simp [hcf, hcb0, hbp, hCall]
                                                      have e0B := sym32ArenaExt_trans s0.1 (sym32ArenaExt_trans sA.1 sB.1)
                                                      refine Or.inr ⟨[.call callee flatArgs], hTr, e0B, sB.2.1, rfl, fun tail => ?_⟩
                                                      refine .callTrap effs.length callee flatArgs [] cf cb0 callArgs
                                                        mem0 (fuel' + 1) fuel'
                                                        (fun a ha => Nat.lt_of_lt_of_le (hFlatSim.2.1 a ha) e0B.1)
                                                        hcf hcb0 hFlatSim.1 hFlatSim.2.2.1 ?_ rfl hEvalFunc hCalleePeak
                                                      rw [hFlatSim.2.2.2 tail]
                                                      apply List.map_congr_left
                                                      intro a ha; exact (evalSym32_ext e0B mb ps _ a (hFlatSim.2.1 a ha)).symm
                                          | ok callRes =>
                                              rcases callRes with ⟨cRet, mem2, remF⟩
                                              simp only [hCall] at hEv hPeak
                                              rcases Nat.max_le.mp hPeak with ⟨hCalleePeakCore, hRestPeak⟩
                                              have hCalleePeak : evalFuncV2Peak fw m callee callArgs mem0 (fuel' + 1) ≤ peakBound := by
                                                unfold evalFuncV2Peak; simp only [hcf, hcb0, hbp]; exact hCalleePeakCore
                                              simp only [hRel.lenLo, hRel.lenHi, hRel.lenDef, hdst,
                                                decide_true, Bool.and_self, ↓reduceIte, hcf] at hIr
                                              cases hFlat : flattenCallArgs f vlo vhi vdef args with
                                              | none => simp [hFlat] at hIr
                                              | some flatArgs =>
                                                  simp only [hFlat] at hIr
                                                  have ⟨nA, effLoId, hpA⟩ := pair_exists (arenaIntern32 n0 (.effLo effs.length))
                                                  rw [hpA] at hIr; dsimp only at hIr
                                                  have sA : Sym32ArenaExt n0 nA ∧ Sym32ArenaWF nA ∧ effLoId < nA.length ∧
                                                      nA[effLoId]? = some (.effLo effs.length) := by
                                                    have h := arenaIntern32_spec s0.2.1 (nd := .effLo effs.length) trivial
                                                    rw [hpA] at h; exact h
                                                  have ⟨nB, effHiId, hpB⟩ := pair_exists (arenaIntern32 nA (.effHi effs.length))
                                                  rw [hpB] at hIr; dsimp only at hIr
                                                  have sB : Sym32ArenaExt nA nB ∧ Sym32ArenaWF nB ∧ effHiId < nB.length ∧
                                                      nB[effHiId]? = some (.effHi effs.length) := by
                                                    have h := arenaIntern32_spec sA.2.1 (nd := .effHi effs.length) trivial
                                                    rw [hpB] at h; exact h
                                                  simp only [Option.some.injEq, Prod.mk.injEq] at hIr
                                                  rcases hIr with ⟨rfl, rfl, rfl, rfl, rfl⟩
                                                  have hFlatSim := flattenCallArgs_sim hRel args cb0.params callArgs flatArgs hLenArgs hAllArgs hG hFlat
                                                  have hCallProps := evalV2Core_props hCall
                                                  have hRetMask : maskVal cf.retTy cRet = cRet := hCallProps.1 cf hcf
                                                  have hEvalFunc : evalFuncV2 m callee callArgs mem0 (fuel' + 1) = .ok (cRet, mem2, remF) := by
                                                    unfold evalFuncV2; simp [hcf, hcb0, hbp, hCall]
                                                  have e0B := sym32ArenaExt_trans s0.1 (sym32ArenaExt_trans sA.1 sB.1)
                                                  let sv : UInt32 × UInt32 := (lo32 cRet, hi32 cRet)
                                                  have hAtK : ∀ tail, ((effPrefix ++ [sv]) ++ tail)[effs.length]? = some sv := by
                                                    intro tail; rw [List.append_assoc, List.singleton_append, ← hEffLen]; simp
                                                  have hLoEq : SymValEq nB mb ps (effPrefix ++ [sv]) effLoId (lo32 cRet) := by
                                                    refine ⟨Nat.lt_of_lt_of_le sA.2.2.1 sB.1.1, fun tail => ?_⟩
                                                    rw [evalSym32_ext sB.1 mb ps _ effLoId sA.2.2.1,
                                                      evalSym32_effLo sA.2.2.2, List.getD, hAtK tail]; rfl
                                                  have hHiEq : SymValEq nB mb ps (effPrefix ++ [sv])
                                                      (if cf.retTy.is64 then effHiId else z0) (hi32 cRet) := by
                                                    cases h64 : cf.retTy.is64 with
                                                    | true =>
                                                        simp only [↓reduceIte]
                                                        refine ⟨sB.2.2.1, fun tail => ?_⟩
                                                        rw [evalSym32_effHi sB.2.2.2, List.getD, hAtK tail]; rfl
                                                    | false =>
                                                        simp only [Bool.false_eq_true, ↓reduceIte]
                                                        refine ⟨Nat.lt_of_lt_of_le s0.2.2.1 (sym32ArenaExt_trans sA.1 sB.1).1, fun tail => ?_⟩
                                                        rw [evalSym32_ext (sym32ArenaExt_trans sA.1 sB.1) mb ps _ z0 s0.2.2.1,
                                                          s0.2.2.2.2, hi32_eq_zero_of_masked_non64 h64 hRetMask]
                                                  refine Or.inl ⟨defG.set dst true, defB.set dst true, env.set dst cRet,
                                                    mem2, min remF fuel', [.call callee flatArgs], [sv],
                                                    e0B, sB.2.1, rfl, rfl, hCallProps.2.1, by omega,
                                                    hVal, hEv, hRestPeak, ?_, ?_⟩
                                                  · intro tail
                                                    refine .call effs.length callee flatArgs [] cf cb0 callArgs cRet
                                                      mem0 mem2 mem2 (fuel' + 1) fuel' remF (min remF fuel')
                                                      (fun a ha => Nat.lt_of_lt_of_le (hFlatSim.2.1 a ha) e0B.1)
                                                      hcf hcb0 hFlatSim.1 hFlatSim.2.2.1 ?_ rfl hEvalFunc hCalleePeak hRetMask (hAtK tail) (.nil _ _ _)
                                                    rw [List.append_assoc, hFlatSim.2.2.2 ([sv] ++ tail)]
                                                    apply List.map_congr_left
                                                    intro a ha; exact (evalSym32_ext e0B mb ps _ a (hFlatSim.2.1 a ha)).symm
                                                  · exact symEnvRel_set (symEnvRel_append_effs (symEnvRel_ext e0B hRel))
                                                      hdst hdt hRetMask hLoEq hHiEq
                · cases hVal

/-- Multi-instruction lowering simulation (`irLowerInstrs` vs `evalV2Core`). -/
theorem irLowerInstrs_sim {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2} {f : FunctionV2} {fi bi : Nat} :
    ∀ (instrs : List InstrV2)
      (nodes nEnd : List Sym32) (mb : UInt32) (ps : List UInt64)
      (effs effsEnd : List MachEffect) (effPrefix : List (UInt32 × UInt32))
      (vlo vhi vloEnd vhiEnd : List Nat) (vdef defG defB defG2 defB2 vdefEnd : List Bool)
      (env : List UInt64) (mem0 finalMem : List UInt8) (fuel0 finalFuel : Nat) (retVal : UInt64),
      Sym32ArenaWF nodes →
      effPrefix.length = effs.length →
      mem0.length ≤ 4294967296 →
      SymEnvRel f nodes mb ps effPrefix vlo vhi vdef defB env →
      validateBlockInstrs m f instrs defG defB = some (defG2, defB2) →
      irLowerInstrs m f nodes instrs vlo vhi vdef effs = some (nEnd, vloEnd, vhiEnd, vdefEnd, effsEnd) →
      evalV2Core m fuel0 mem0 (.instrs fi bi instrs env) = .ok (retVal, finalMem, finalFuel) →
      evalV2CorePeak fw m fuel0 mem0 (.instrs fi bi instrs env) ≤ peakBound →
      ∃ envEnd memEnd fuelEnd newEffs newVals,
        Sym32ArenaExt nodes nEnd ∧ Sym32ArenaWF nEnd ∧
        effsEnd = effs ++ newEffs ∧
        newVals.length = newEffs.length ∧
        memEnd.length = mem0.length ∧
        fuelEnd ≤ fuel0 ∧
        evalV2Core m fuelEnd memEnd (.instrs fi bi [] envEnd) = .ok (retVal, finalMem, finalFuel) ∧
        evalV2CorePeak fw m fuelEnd memEnd (.instrs fi bi [] envEnd) ≤ peakBound ∧
        (∀ tail, ExecMachEffects fw peakBound m nEnd mb ps ((effPrefix ++ newVals) ++ tail)
          effs.length newEffs mem0 fuel0 memEnd fuelEnd) ∧
        SymEnvRel f nEnd mb ps (effPrefix ++ newVals) vloEnd vhiEnd vdefEnd defB2 envEnd := by
  intro instrs
  induction instrs with
  | nil =>
      intro nodes nEnd mb ps effs effsEnd effPrefix vlo vhi vloEnd vhiEnd vdef defG defB defG2 defB2 vdefEnd
        env mem0 finalMem fuel0 finalFuel retVal hWF _ _ hRel hVal hIr hEv hPeak
      simp only [validateBlockInstrs, Option.some.injEq, Prod.mk.injEq] at hVal
      rcases hVal with ⟨_, rfl⟩
      simp only [irLowerInstrs, Option.some.injEq, Prod.mk.injEq] at hIr
      rcases hIr with ⟨rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨env, mem0, fuel0, [], [], sym32ArenaExt_refl nodes, hWF, by simp, rfl, rfl, Nat.le_refl _,
        hEv, hPeak, fun _ => .nil _ _ _, by simpa using hRel⟩
  | cons instr rest ih =>
      intro nodes nEnd mb ps effs effsEnd effPrefix vlo vhi vloEnd vhiEnd vdef defG defB defG2 defB2 vdefEnd
        env mem0 finalMem fuel0 finalFuel retVal hWF hEffLen hMemLen hRel hVal hIr hEv hPeak
      simp only [irLowerInstrs] at hIr
      cases h1 : irLowerOneInstr m f nodes vlo vhi vdef effs instr with
      | none => simp [h1] at hIr
      | some res1 =>
          rcases res1 with ⟨n1, vlo1, vhi1, vdef1, effs1⟩
          simp only [h1] at hIr
          rcases irLowerOneInstr_sim_step hWF hEffLen hMemLen hRel hVal h1 hEv (Or.inl ⟨retVal, finalMem, finalFuel, rfl⟩) hPeak with
            hOk | ⟨_, hTrap, _⟩
          · rcases hOk with
              ⟨defG1, defB1, env1, mem1, fuel1, stepEffs, stepVals,
                e01, wf1, hEff1, hLenSV, hMem1, hF1, hVal1, hEv1, hPeak1, hExec1, hRel1⟩
            rcases ih n1 nEnd mb ps effs1 effsEnd (effPrefix ++ stepVals) vlo1 vhi1 vloEnd vhiEnd
              vdef1 defG1 defB1 defG2 defB2 vdefEnd env1 mem1 finalMem fuel1 finalFuel retVal
              wf1 (by simp [hEff1, hEffLen, hLenSV]) (by omega) hRel1 hVal1 hIr hEv1 hPeak1 with
              ⟨envEnd, memEnd, fuelEnd, restEffs, restVals,
                e1End, wfEnd, hEffEnd, hLenRV, hMemEnd, hFEnd, hEvEnd, hPeakEnd, hExecRest, hRelEnd⟩
            refine ⟨envEnd, memEnd, fuelEnd, stepEffs ++ restEffs, stepVals ++ restVals,
              sym32ArenaExt_trans e01 e1End, wfEnd,
              by rw [hEffEnd, hEff1, List.append_assoc], by simp [hLenSV, hLenRV],
              by omega, by omega, hEvEnd, hPeakEnd, ?_, by simpa [List.append_assoc] using hRelEnd⟩
            intro tail
            have h1Ext := execMachEffects_ext e1End (hExec1 (restVals ++ tail))
            have h1Assoc : (effPrefix ++ stepVals) ++ (restVals ++ tail) =
                (effPrefix ++ (stepVals ++ restVals)) ++ tail := by simp [List.append_assoc]
            rw [h1Assoc] at h1Ext
            have h2Assoc : ((effPrefix ++ stepVals) ++ restVals) ++ tail =
                (effPrefix ++ (stepVals ++ restVals)) ++ tail := by simp [List.append_assoc]
            have hRest := hExecRest tail
            rw [h2Assoc, hEff1, List.length_append] at hRest
            exact execMachEffects_append h1Ext hRest
          · cases hTrap

/-- End-to-end single-block IR lowering simulation (`lowerIrBlockSym` vs `evalV2Core`). -/
theorem lowerIrBlockSym_sim {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2} {f : FunctionV2} {block : BlockV2} {fi bi : Nat}
    {defG defG' : List Bool} {paramVals env0 : List UInt64}
    {nodesEnd : List Sym32} {irSym : IrBlockSym} {mb : UInt32}
    {mem0 finalMem : List UInt8} {fuel0 finalFuel : Nat} {retVal : UInt64}
    (hf : m.functions[fi]? = some f)
    (hb : f.blocks[bi]? = some block)
    (hMemLen : mem0.length ≤ 4294967296)
    (hMasked : ∀ (j p : Nat) (v : UInt64) (ty : IntTy), block.params[j]? = some p → paramVals[j]? = some v →
      f.valueTypes[p]? = some ty → maskVal ty v = v)
    (hVal : validateSingleBlockV2 m f block defG = some defG')
    (hBp : bindParams f.valueTypes.length f.valueTypes block.params paramVals = .ok env0)
    (hLower : lowerIrBlockSym [] m f block = some (nodesEnd, irSym))
    (hEv : evalV2Core m fuel0 mem0 (.block fi bi env0) = .ok (retVal, finalMem, finalFuel))
    (hPeak : evalV2CorePeak fw m fuel0 mem0 (.block fi bi env0) ≤ peakBound) :
    ∃ allEffs memEnd fuelEnd,
      Sym32ArenaWF nodesEnd ∧
      allEffs.length = irSym.effects.length ∧
      memEnd.length = mem0.length ∧
      fuelEnd ≤ fuel0 ∧
      ExecMachEffects fw peakBound m nodesEnd mb paramVals allEffs 0 irSym.effects mem0 fuel0 memEnd fuelEnd ∧
      match block.term with
      | .ret _ =>
          memEnd = finalMem ∧ fuelEnd = finalFuel ∧ maskVal f.retTy retVal = retVal ∧
          irSym.retPair.1 < nodesEnd.length ∧ irSym.retPair.2 < nodesEnd.length ∧
          evalSym32 nodesEnd mb paramVals allEffs irSym.retPair.1 = lo32 retVal ∧
          evalSym32 nodesEnd mb paramVals allEffs irSym.retPair.2 = hi32 retVal
      | .jump target _ =>
          ∃ (tb : BlockV2) (nextArgs nextEnv : List UInt64) (fuelNext : Nat),
            fuelEnd = fuelNext + 1 ∧
            f.blocks[target]? = some tb ∧
            nextArgs.length = tb.params.length ∧
            irSym.edge1Pairs.length = nextArgs.length ∧
            (∀ (j p : Nat) (v : UInt64) (ty : IntTy), tb.params[j]? = some p → nextArgs[j]? = some v →
              f.valueTypes[p]? = some ty → maskVal ty v = v) ∧
            (∀ (j : Nat) (v : UInt64) (lo hi : Nat), nextArgs[j]? = some v → irSym.edge1Pairs[j]? = some (lo, hi) →
              lo < nodesEnd.length ∧ hi < nodesEnd.length ∧
              evalSym32 nodesEnd mb paramVals allEffs lo = lo32 v ∧
              evalSym32 nodesEnd mb paramVals allEffs hi = hi32 v) ∧
            bindParams f.valueTypes.length f.valueTypes tb.params nextArgs = .ok nextEnv ∧
            evalV2Core m fuelNext memEnd (.block fi target nextEnv) = .ok (retVal, finalMem, finalFuel) ∧
            evalV2CorePeak fw m fuelNext memEnd (.block fi target nextEnv) ≤ peakBound
      | .brIf _ tt _ et _ =>
          ∃ (taken : Bool) (tb : BlockV2) (nextArgs nextEnv : List UInt64) (fuelNext : Nat),
            fuelEnd = fuelNext + 1 ∧
            irSym.condSym < nodesEnd.length ∧
            ((evalSym32 nodesEnd mb paramVals allEffs irSym.condSym != 0) = taken) ∧
            f.blocks[if taken then tt else et]? = some tb ∧
            let chosenPairs := if taken then irSym.edge1Pairs else irSym.edge2Pairs
            nextArgs.length = tb.params.length ∧
            chosenPairs.length = nextArgs.length ∧
            (∀ (j p : Nat) (v : UInt64) (ty : IntTy), tb.params[j]? = some p → nextArgs[j]? = some v →
              f.valueTypes[p]? = some ty → maskVal ty v = v) ∧
            (∀ (j : Nat) (v : UInt64) (lo hi : Nat), nextArgs[j]? = some v → chosenPairs[j]? = some (lo, hi) →
              lo < nodesEnd.length ∧ hi < nodesEnd.length ∧
              evalSym32 nodesEnd mb paramVals allEffs lo = lo32 v ∧
              evalSym32 nodesEnd mb paramVals allEffs hi = hi32 v) ∧
            bindParams f.valueTypes.length f.valueTypes tb.params nextArgs = .ok nextEnv ∧
            evalV2Core m fuelNext memEnd (.block fi (if taken then tt else et) nextEnv) = .ok (retVal, finalMem, finalFuel) ∧
            evalV2CorePeak fw m fuelNext memEnd (.block fi (if taken then tt else et) nextEnv) ≤ peakBound
      -- `lowerIrBlockSym` has no trap case, so `hLower` is unsatisfiable there.
      | .trap => False := by
  rw [evalV2Core, hf] at hEv; dsimp only at hEv; rw [hb] at hEv; dsimp only at hEv
  rw [evalV2CorePeak, hf] at hPeak; dsimp only at hPeak; rw [hb] at hPeak; dsimp only at hPeak
  unfold validateSingleBlockV2 at hVal; dsimp only at hVal
  cases hvp : validateBlockParams f.valueTypes.length block.params defG (List.replicate f.valueTypes.length false) with
  | none => simp [hvp] at hVal
  | some p1 =>
      rcases p1 with ⟨defG1, defB1⟩; simp only [hvp] at hVal
      cases hvi : validateBlockInstrs m f block.instrs defG1 defB1 with
      | none => simp [hvi] at hVal
      | some p2 =>
          rcases p2 with ⟨defG2, defB2⟩; simp only [hvi] at hVal
          unfold lowerIrBlockSym at hLower; dsimp only at hLower
          cases hbpIr : bindIrBlockParams f [] block.params 0
              (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length 0)
              (List.replicate f.valueTypes.length false) with
          | none => simp [hbpIr] at hLower
          | some r1 =>
              rcases r1 with ⟨n1, vlo1, vhi1, vdef1⟩; simp only [hbpIr] at hLower
              cases hirI : irLowerInstrs m f n1 block.instrs vlo1 vhi1 vdef1 [] with
              | none => simp [hirI] at hLower
              | some r2 =>
                  rcases r2 with ⟨n2, vlo2, vhi2, vdef2, effs⟩; simp only [hirI] at hLower
                  have ⟨wf1, hRel1⟩ := bindIrBlockParams_sim (mb := mb) hMasked hvp hBp hbpIr
                  rcases irLowerInstrs_sim block.instrs n1 n2 mb paramVals [] effs []
                    vlo1 vhi1 vlo2 vhi2 vdef1 defG1 defB1 defG2 defB2 vdef2 env0 mem0 finalMem fuel0 finalFuel retVal
                    wf1 rfl hMemLen hRel1 hvi hirI hEv hPeak with
                    ⟨envEnd, memEnd, fuelEnd, newEffs, allEffs, _, wf2, hEffsEq, hLenAE, hMemEnd, hFEnd, hEvTerm, hPeakTerm, hExec2, hRel2⟩
                  simp only [List.nil_append] at hEffsEq hExec2 hRel2
                  subst hEffsEq
                  have ⟨n3, z0, hp3⟩ := pair_exists (c32 n2 0); rw [hp3] at hLower; dsimp only at hLower
                  have s3 := c32_step wf2 0 hp3
                  rw [evalV2Core, hf] at hEvTerm; dsimp only at hEvTerm; rw [hb] at hEvTerm; dsimp only at hEvTerm
                  rw [evalV2CorePeak, hf] at hPeakTerm; dsimp only at hPeakTerm; rw [hb] at hPeakTerm; dsimp only at hPeakTerm
                  cases hTerm : block.term with
                  | trap => simp [hTerm] at hEvTerm
                  | ret val =>
                      simp only [hTerm] at hVal hLower hEvTerm
                      split at hVal
                      · rename_i hTok
                        simp only [Bool.and_eq_true, beq_iff_eq] at hTok
                        rcases hTok with ⟨hDefVal, hTyVal⟩
                        rcases hRel2.vals val hDefVal with ⟨vty, vval, lo, hi, hvty, hvval, hlo, hhi, hvm, hslo, hshi⟩
                        rw [hTyVal] at hvty; cases hvty
                        have hvd : vdef2[val]? = some true := by rw [hRel2.defEq]; exact hDefVal
                        simp only [hlo, hhi, hvd, Option.some.injEq, Prod.mk.injEq] at hLower
                        rcases hLower with ⟨rfl, rfl⟩
                        simp only [hvval, Except.ok.injEq, Prod.mk.injEq] at hEvTerm
                        rcases hEvTerm with ⟨rfl, rfl, rfl⟩
                        rw [hvm]
                        refine ⟨allEffs, memEnd, fuelEnd, s3.2.1, hLenAE, hMemEnd, hFEnd,
                          execMachEffects_ext s3.1 (by simpa using hExec2 []),
                          rfl, rfl, hvm,
                          Nat.lt_of_lt_of_le hslo.1 s3.1.1, Nat.lt_of_lt_of_le hshi.1 s3.1.1, ?_, ?_⟩
                        · rw [evalSym32_ext s3.1 mb paramVals allEffs lo hslo.1]; simpa using hslo.2 []
                        · rw [evalSym32_ext s3.1 mb paramVals allEffs hi hshi.1]; simpa using hshi.2 []
                      · cases hVal
                  | jump target args =>
                      simp only [hTerm] at hVal hLower hEvTerm hPeakTerm
                      split at hVal
                      · rename_i hEdgeOk
                        unfold checkEdgeArgs at hEdgeOk
                        cases htb : f.blocks[target]? with
                        | none => simp [htb] at hEdgeOk
                        | some tb =>
                            simp only [htb, Bool.and_eq_true, beq_iff_eq] at hEdgeOk
                            rcases hEdgeOk with ⟨hLenArgs, hAllEdge⟩
                            cases hgP : gatherEdgePairs vlo2 vhi2 vdef2 args with
                            | none => simp [hgP] at hLower
                            | some e1 =>
                                simp only [hgP, Option.some.injEq, Prod.mk.injEq] at hLower
                                rcases hLower with ⟨rfl, rfl⟩
                                cases fuelEnd with
                                | zero => simp at hEvTerm
                                | succ fuelNext =>
                                    simp only [htb] at hEvTerm hPeakTerm
                                    cases hG : gatherArgs envEnd args with
                                    | error e => simp [hG] at hEvTerm
                                    | ok nextArgs =>
                                        simp only [hG] at hEvTerm hPeakTerm
                                        cases hBpN : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                        | error e => simp [hBpN] at hEvTerm
                                        | ok nextEnv =>
                                            simp only [hBpN] at hEvTerm hPeakTerm
                                            have hES := gatherEdgePairs_sim hRel2 args tb.params nextArgs e1 hLenArgs hAllEdge hG hgP
                                            refine ⟨allEffs, memEnd, fuelNext + 1, s3.2.1, hLenAE, hMemEnd, hFEnd,
                                              execMachEffects_ext s3.1 (by simpa using hExec2 []),
                                              tb, nextArgs, nextEnv, fuelNext, rfl, htb, hES.1, hES.2.1, hES.2.2.1, ?_, hBpN, hEvTerm, hPeakTerm⟩
                                            intro j v lo hi hv hp
                                            have ⟨hlo, hhi⟩ := hES.2.2.2 j v lo hi hv hp
                                            exact ⟨Nat.lt_of_lt_of_le hlo.1 s3.1.1, Nat.lt_of_lt_of_le hhi.1 s3.1.1,
                                              by rw [evalSym32_ext s3.1 mb paramVals allEffs lo hlo.1]; simpa using hlo.2 [],
                                              by rw [evalSym32_ext s3.1 mb paramVals allEffs hi hhi.1]; simpa using hhi.2 []⟩
                      · cases hVal
                  | brIf cond tt ta et ea =>
                      simp only [hTerm] at hVal hLower hEvTerm hPeakTerm
                      split at hVal
                      · rename_i hTok
                        simp only [Bool.and_eq_true, beq_iff_eq] at hTok
                        rcases hTok with ⟨⟨hDefC, hThenOk⟩, hElseOk⟩
                        rcases hRel2.vals cond hDefC with ⟨cty, cv, clo, chi, hcty, hcv, hcl, hch, hcm, hsloC, hshiC⟩
                        have hvdc : vdef2[cond]? = some true := by rw [hRel2.defEq]; exact hDefC
                        simp only [hcty, hcl, hch, hvdc] at hLower
                        have ⟨n4, or64, hp4⟩ := pair_exists (mkOp32 n3 .or clo chi)
                        rw [hp4] at hLower; dsimp only at hLower
                        have s4 := mkOp32_step s3.2.1 .or (Nat.lt_of_lt_of_le hsloC.1 s3.1.1) (Nat.lt_of_lt_of_le hshiC.1 s3.1.1) hp4
                        have e24 := sym32ArenaExt_trans s3.1 s4.1
                        cases hg1 : gatherEdgePairs vlo2 vhi2 vdef2 ta with
                        | none => simp [hg1] at hLower
                        | some e1 =>
                            simp only [hg1] at hLower
                            cases hg2 : gatherEdgePairs vlo2 vhi2 vdef2 ea with
                            | none => simp [hg2] at hLower
                            | some e2 =>
                                simp only [hg2, Option.some.injEq, Prod.mk.injEq] at hLower
                                rcases hLower with ⟨rfl, rfl⟩
                                cases fuelEnd with
                                | zero => simp at hEvTerm
                                | succ fuelNext =>
                                    simp only [hcv] at hEvTerm hPeakTerm
                                    have hCondLt : (if cty.is64 then or64 else clo) < n4.length := by
                                      cases cty.is64 with
                                      | true => exact s4.2.2.1
                                      | false => exact Nat.lt_of_lt_of_le hsloC.1 e24.1
                                    have hCondNz : (evalSym32 n4 mb paramVals allEffs (if cty.is64 then or64 else clo) != 0) = (cv != 0) := by
                                      cases h64 : cty.is64 with
                                      | true =>
                                          simp only [↓reduceIte]
                                          rw [s4.2.2.2, evalRvAlu, evalSym32_ext s3.1 mb paramVals allEffs clo hsloC.1,
                                            evalSym32_ext s3.1 mb paramVals allEffs chi hshiC.1]
                                          have hl := hsloC.2 []; have hh := hshiC.2 []
                                          simp only [List.append_nil] at hl hh
                                          rw [hl, hh]
                                          simp only [bne, or_lo_hi_eq_zero_iff cv]
                                      | false =>
                                          simp only [Bool.false_eq_true, ↓reduceIte]
                                          rw [evalSym32_ext e24 mb paramVals allEffs clo hsloC.1]
                                          have hl := hsloC.2 []; simp only [List.append_nil] at hl
                                          rw [hl]
                                          simp only [bne, lo32_eq_zero_iff_non64 h64 hcm]
                                    cases hTaken : (cv != 0) with
                                    | true =>
                                        simp only [hTaken, ↓reduceIte] at hEvTerm hPeakTerm
                                        unfold checkEdgeArgs at hThenOk
                                        cases htb : f.blocks[tt]? with
                                        | none => simp [htb] at hThenOk
                                        | some tb =>
                                            simp only [htb, Bool.and_eq_true, beq_iff_eq] at hThenOk
                                            rcases hThenOk with ⟨hLenArgs, hAllEdge⟩
                                            simp only [htb] at hEvTerm hPeakTerm
                                            cases hG : gatherArgs envEnd ta with
                                            | error e => simp [hG] at hEvTerm
                                            | ok nextArgs =>
                                                simp only [hG] at hEvTerm hPeakTerm
                                                cases hBpN : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                                | error e => simp [hBpN] at hEvTerm
                                                | ok nextEnv =>
                                                    simp only [hBpN] at hEvTerm hPeakTerm
                                                    have hES := gatherEdgePairs_sim hRel2 ta tb.params nextArgs e1 hLenArgs hAllEdge hG hg1
                                                    refine ⟨allEffs, memEnd, fuelNext + 1, s4.2.1, hLenAE, hMemEnd, hFEnd,
                                                      execMachEffects_ext e24 (by simpa using hExec2 []),
                                                      true, tb, nextArgs, nextEnv, fuelNext, rfl, hCondLt,
                                                      by rw [hCondNz, hTaken], htb, hES.1, hES.2.1, hES.2.2.1, ?_, hBpN, hEvTerm, hPeakTerm⟩
                                                    intro j v lo hi hv hp
                                                    have ⟨hlo, hhi⟩ := hES.2.2.2 j v lo hi hv hp
                                                    exact ⟨Nat.lt_of_lt_of_le hlo.1 e24.1, Nat.lt_of_lt_of_le hhi.1 e24.1,
                                                      by rw [evalSym32_ext e24 mb paramVals allEffs lo hlo.1]; simpa using hlo.2 [],
                                                      by rw [evalSym32_ext e24 mb paramVals allEffs hi hhi.1]; simpa using hhi.2 []⟩
                                    | false =>
                                        simp only [hTaken, Bool.false_eq_true, ↓reduceIte] at hEvTerm hPeakTerm
                                        unfold checkEdgeArgs at hElseOk
                                        cases htb : f.blocks[et]? with
                                        | none => simp [htb] at hElseOk
                                        | some tb =>
                                            simp only [htb, Bool.and_eq_true, beq_iff_eq] at hElseOk
                                            rcases hElseOk with ⟨hLenArgs, hAllEdge⟩
                                            simp only [htb] at hEvTerm hPeakTerm
                                            cases hG : gatherArgs envEnd ea with
                                            | error e => simp [hG] at hEvTerm
                                            | ok nextArgs =>
                                                simp only [hG] at hEvTerm hPeakTerm
                                                cases hBpN : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                                | error e => simp [hBpN] at hEvTerm
                                                | ok nextEnv =>
                                                    simp only [hBpN] at hEvTerm hPeakTerm
                                                    have hES := gatherEdgePairs_sim hRel2 ea tb.params nextArgs e2 hLenArgs hAllEdge hG hg2
                                                    refine ⟨allEffs, memEnd, fuelNext + 1, s4.2.1, hLenAE, hMemEnd, hFEnd,
                                                      execMachEffects_ext e24 (by simpa using hExec2 []),
                                                      false, tb, nextArgs, nextEnv, fuelNext, rfl, hCondLt,
                                                      by rw [hCondNz, hTaken], htb, hES.1, hES.2.1, hES.2.2.1, ?_, hBpN, hEvTerm, hPeakTerm⟩
                                                    intro j v lo hi hv hp
                                                    have ⟨hlo, hhi⟩ := hES.2.2.2 j v lo hi hv hp
                                                    exact ⟨Nat.lt_of_lt_of_le hlo.1 e24.1, Nat.lt_of_lt_of_le hhi.1 e24.1,
                                                      by rw [evalSym32_ext e24 mb paramVals allEffs lo hlo.1]; simpa using hlo.2 [],
                                                      by rw [evalSym32_ext e24 mb paramVals allEffs hi hhi.1]; simpa using hhi.2 []⟩
                      · cases hVal

/-- Multi-instruction lowering simulation for trapped runs (`irLowerInstrs` vs `evalV2Core = .error .trapped`). -/
theorem irLowerInstrs_sim_trapped {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2} {f : FunctionV2} {fi bi : Nat} :
    ∀ (instrs : List InstrV2)
      (nodes nEnd : List Sym32) (mb : UInt32) (ps : List UInt64)
      (effs effsEnd : List MachEffect) (effPrefix : List (UInt32 × UInt32))
      (vlo vhi vloEnd vhiEnd : List Nat) (vdef defG defB defG2 defB2 vdefEnd : List Bool)
      (env : List UInt64) (mem0 : List UInt8) (fuel0 : Nat),
      Sym32ArenaWF nodes →
      effPrefix.length = effs.length →
      mem0.length ≤ 4294967296 →
      SymEnvRel f nodes mb ps effPrefix vlo vhi vdef defB env →
      validateBlockInstrs m f instrs defG defB = some (defG2, defB2) →
      irLowerInstrs m f nodes instrs vlo vhi vdef effs = some (nEnd, vloEnd, vhiEnd, vdefEnd, effsEnd) →
      evalV2Core m fuel0 mem0 (.instrs fi bi instrs env) = .error .trapped →
      evalV2CorePeak fw m fuel0 mem0 (.instrs fi bi instrs env) ≤ peakBound →
      (∃ newEffs newVals,
        Sym32ArenaExt nodes nEnd ∧
        effsEnd = effs ++ newEffs ∧
        (∀ tail, ExecMachEffectsTrap fw peakBound m nEnd mb ps ((effPrefix ++ newVals) ++ tail)
          effs.length newEffs mem0 fuel0))
      ∨
      (∃ envEnd memEnd fuelEnd newEffs newVals,
        Sym32ArenaExt nodes nEnd ∧ Sym32ArenaWF nEnd ∧
        effsEnd = effs ++ newEffs ∧
        newVals.length = newEffs.length ∧
        memEnd.length = mem0.length ∧
        fuelEnd ≤ fuel0 ∧
        evalV2Core m fuelEnd memEnd (.instrs fi bi [] envEnd) = .error .trapped ∧
        evalV2CorePeak fw m fuelEnd memEnd (.instrs fi bi [] envEnd) ≤ peakBound ∧
        (∀ tail, ExecMachEffects fw peakBound m nEnd mb ps ((effPrefix ++ newVals) ++ tail)
          effs.length newEffs mem0 fuel0 memEnd fuelEnd) ∧
        SymEnvRel f nEnd mb ps (effPrefix ++ newVals) vloEnd vhiEnd vdefEnd defB2 envEnd) := by
  intro instrs
  induction instrs with
  | nil =>
      intro nodes nEnd mb ps effs effsEnd effPrefix vlo vhi vloEnd vhiEnd vdef defG defB defG2 defB2 vdefEnd
        env mem0 fuel0 hWF _ _ hRel hVal hIr hEv hPeak
      simp only [validateBlockInstrs, Option.some.injEq, Prod.mk.injEq] at hVal
      rcases hVal with ⟨_, rfl⟩
      simp only [irLowerInstrs, Option.some.injEq, Prod.mk.injEq] at hIr
      rcases hIr with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact Or.inr ⟨env, mem0, fuel0, [], [], sym32ArenaExt_refl nodes, hWF, by simp, rfl, rfl, Nat.le_refl _,
        hEv, hPeak, fun _ => .nil _ _ _, by simpa using hRel⟩
  | cons instr rest ih =>
      intro nodes nEnd mb ps effs effsEnd effPrefix vlo vhi vloEnd vhiEnd vdef defG defB defG2 defB2 vdefEnd
        env mem0 fuel0 hWF hEffLen hMemLen hRel hVal hIr hEv hPeak
      simp only [irLowerInstrs] at hIr
      cases h1 : irLowerOneInstr m f nodes vlo vhi vdef effs instr with
      | none => simp [h1] at hIr
      | some res1 =>
          rcases res1 with ⟨n1, vlo1, vhi1, vdef1, effs1⟩
          simp only [h1] at hIr
          rcases irLowerOneInstr_sim_step hWF hEffLen hMemLen hRel hVal h1 hEv (Or.inr rfl) hPeak with
            hOk | hTr
          · rcases hOk with
              ⟨defG1, defB1, env1, mem1, fuel1, stepEffs, stepVals,
                e01, wf1, hEff1, hLenSV, hMem1, hF1, hVal1, hEv1, hPeak1, hExec1, hRel1⟩
            rcases ih n1 nEnd mb ps effs1 effsEnd (effPrefix ++ stepVals) vlo1 vhi1 vloEnd vhiEnd
              vdef1 defG1 defB1 defG2 defB2 vdefEnd env1 mem1 fuel1
              wf1 (by simp [hEff1, hEffLen, hLenSV]) (by omega) hRel1 hVal1 hIr hEv1 hPeak1 with
              hRestTr | hRestOk
            · rcases hRestTr with ⟨restEffs, restVals, e1End, hEffEnd, hTrapRest⟩
              refine Or.inl ⟨stepEffs ++ restEffs, stepVals ++ restVals, sym32ArenaExt_trans e01 e1End,
                by rw [hEffEnd, hEff1, List.append_assoc], fun tail => ?_⟩
              have h1Ext := execMachEffects_ext e1End (hExec1 (restVals ++ tail))
              have h1Assoc : (effPrefix ++ stepVals) ++ (restVals ++ tail) =
                  (effPrefix ++ (stepVals ++ restVals)) ++ tail := by simp [List.append_assoc]
              rw [h1Assoc] at h1Ext
              have h2Assoc : ((effPrefix ++ stepVals) ++ restVals) ++ tail =
                  (effPrefix ++ (stepVals ++ restVals)) ++ tail := by simp [List.append_assoc]
              have hRest := hTrapRest tail
              rw [h2Assoc, hEff1, List.length_append] at hRest
              exact execMachEffectsTrap_prepend_ok h1Ext hRest
            · rcases hRestOk with
                ⟨envEnd, memEnd, fuelEnd, restEffs, restVals,
                  e1End, wfEnd, hEffEnd, hLenRV, hMemEnd, hFEnd, hEvEnd, hPeakEnd, hExecRest, hRelEnd⟩
              refine Or.inr ⟨envEnd, memEnd, fuelEnd, stepEffs ++ restEffs, stepVals ++ restVals,
                sym32ArenaExt_trans e01 e1End, wfEnd,
                by rw [hEffEnd, hEff1, List.append_assoc], by simp [hLenSV, hLenRV],
                by omega, by omega, hEvEnd, hPeakEnd, ?_, by simpa [List.append_assoc] using hRelEnd⟩
              intro tail
              have h1Ext := execMachEffects_ext e1End (hExec1 (restVals ++ tail))
              have h1Assoc : (effPrefix ++ stepVals) ++ (restVals ++ tail) =
                  (effPrefix ++ (stepVals ++ restVals)) ++ tail := by simp [List.append_assoc]
              rw [h1Assoc] at h1Ext
              have h2Assoc : ((effPrefix ++ stepVals) ++ restVals) ++ tail =
                  (effPrefix ++ (stepVals ++ restVals)) ++ tail := by simp [List.append_assoc]
              have hRest := hExecRest tail
              rw [h2Assoc, hEff1, List.length_append] at hRest
              exact execMachEffects_append h1Ext hRest
          · rcases hTr with ⟨stepEffs, _, e01, _, hEff1, hTrap1⟩
            rcases irLowerInstrs_ext_effs rest hIr with ⟨e1End, restEffs, hEffEnd⟩
            refine Or.inl ⟨stepEffs ++ restEffs, [], sym32ArenaExt_trans e01 e1End,
              by rw [hEffEnd, hEff1, List.append_assoc], fun tail => ?_⟩
            simpa using execMachEffectsTrap_append_tail (execMachEffectsTrap_ext e1End (hTrap1 tail))

/-- End-to-end single-block IR lowering simulation for trapped runs (`lowerIrBlockSym` vs `evalV2Core = .error .trapped`). -/
theorem lowerIrBlockSym_sim_trapped {fw : Nat → Nat} {peakBound : Nat} {m : ModuleV2} {f : FunctionV2} {block : BlockV2} {fi bi : Nat}
    {defG defG' : List Bool} {paramVals env0 : List UInt64}
    {nodesEnd : List Sym32} {irSym : IrBlockSym} {mb : UInt32}
    {mem0 : List UInt8} {fuel0 : Nat}
    (hf : m.functions[fi]? = some f)
    (hb : f.blocks[bi]? = some block)
    (hMemLen : mem0.length ≤ 4294967296)
    (hMasked : ∀ (j p : Nat) (v : UInt64) (ty : IntTy), block.params[j]? = some p → paramVals[j]? = some v →
      f.valueTypes[p]? = some ty → maskVal ty v = v)
    (hVal : validateSingleBlockV2 m f block defG = some defG')
    (hBp : bindParams f.valueTypes.length f.valueTypes block.params paramVals = .ok env0)
    (hLower : lowerIrBlockSym [] m f block = some (nodesEnd, irSym))
    (hEv : evalV2Core m fuel0 mem0 (.block fi bi env0) = .error .trapped)
    (hPeak : evalV2CorePeak fw m fuel0 mem0 (.block fi bi env0) ≤ peakBound) :
    (∃ (allEffs : List (UInt32 × UInt32)),
      ExecMachEffectsTrap fw peakBound m nodesEnd mb paramVals allEffs 0 irSym.effects mem0 fuel0)
    ∨
    (∃ allEffs memEnd fuelEnd,
      Sym32ArenaWF nodesEnd ∧
      allEffs.length = irSym.effects.length ∧
      memEnd.length = mem0.length ∧
      fuelEnd ≤ fuel0 ∧
      ExecMachEffects fw peakBound m nodesEnd mb paramVals allEffs 0 irSym.effects mem0 fuel0 memEnd fuelEnd ∧
      match block.term with
      | .trap => True
      | .ret _ => False
      | .jump target _ =>
          ∃ (tb : BlockV2) (nextArgs nextEnv : List UInt64) (fuelNext : Nat),
            fuelEnd = fuelNext + 1 ∧
            f.blocks[target]? = some tb ∧
            nextArgs.length = tb.params.length ∧
            irSym.edge1Pairs.length = nextArgs.length ∧
            (∀ (j p : Nat) (v : UInt64) (ty : IntTy), tb.params[j]? = some p → nextArgs[j]? = some v →
              f.valueTypes[p]? = some ty → maskVal ty v = v) ∧
            (∀ (j : Nat) (v : UInt64) (lo hi : Nat), nextArgs[j]? = some v → irSym.edge1Pairs[j]? = some (lo, hi) →
              lo < nodesEnd.length ∧ hi < nodesEnd.length ∧
              evalSym32 nodesEnd mb paramVals allEffs lo = lo32 v ∧
              evalSym32 nodesEnd mb paramVals allEffs hi = hi32 v) ∧
            bindParams f.valueTypes.length f.valueTypes tb.params nextArgs = .ok nextEnv ∧
            evalV2Core m fuelNext memEnd (.block fi target nextEnv) = .error .trapped ∧
            evalV2CorePeak fw m fuelNext memEnd (.block fi target nextEnv) ≤ peakBound
      | .brIf _ tt _ et _ =>
          ∃ (taken : Bool) (tb : BlockV2) (nextArgs nextEnv : List UInt64) (fuelNext : Nat),
            fuelEnd = fuelNext + 1 ∧
            irSym.condSym < nodesEnd.length ∧
            ((evalSym32 nodesEnd mb paramVals allEffs irSym.condSym != 0) = taken) ∧
            f.blocks[if taken then tt else et]? = some tb ∧
            let chosenPairs := if taken then irSym.edge1Pairs else irSym.edge2Pairs
            nextArgs.length = tb.params.length ∧
            chosenPairs.length = nextArgs.length ∧
            (∀ (j p : Nat) (v : UInt64) (ty : IntTy), tb.params[j]? = some p → nextArgs[j]? = some v →
              f.valueTypes[p]? = some ty → maskVal ty v = v) ∧
            (∀ (j : Nat) (v : UInt64) (lo hi : Nat), nextArgs[j]? = some v → chosenPairs[j]? = some (lo, hi) →
              lo < nodesEnd.length ∧ hi < nodesEnd.length ∧
              evalSym32 nodesEnd mb paramVals allEffs lo = lo32 v ∧
              evalSym32 nodesEnd mb paramVals allEffs hi = hi32 v) ∧
            bindParams f.valueTypes.length f.valueTypes tb.params nextArgs = .ok nextEnv ∧
            evalV2Core m fuelNext memEnd (.block fi (if taken then tt else et) nextEnv) = .error .trapped ∧
            evalV2CorePeak fw m fuelNext memEnd (.block fi (if taken then tt else et) nextEnv) ≤ peakBound) := by
  rw [evalV2Core, hf] at hEv; dsimp only at hEv; rw [hb] at hEv; dsimp only at hEv
  rw [evalV2CorePeak, hf] at hPeak; dsimp only at hPeak; rw [hb] at hPeak; dsimp only at hPeak
  unfold validateSingleBlockV2 at hVal; dsimp only at hVal
  cases hvp : validateBlockParams f.valueTypes.length block.params defG (List.replicate f.valueTypes.length false) with
  | none => simp [hvp] at hVal
  | some p1 =>
      rcases p1 with ⟨defG1, defB1⟩; simp only [hvp] at hVal
      cases hvi : validateBlockInstrs m f block.instrs defG1 defB1 with
      | none => simp [hvi] at hVal
      | some p2 =>
          rcases p2 with ⟨defG2, defB2⟩; simp only [hvi] at hVal
          unfold lowerIrBlockSym at hLower; dsimp only at hLower
          cases hbpIr : bindIrBlockParams f [] block.params 0
              (List.replicate f.valueTypes.length 0) (List.replicate f.valueTypes.length 0)
              (List.replicate f.valueTypes.length false) with
          | none => simp [hbpIr] at hLower
          | some r1 =>
              rcases r1 with ⟨n1, vlo1, vhi1, vdef1⟩; simp only [hbpIr] at hLower
              cases hirI : irLowerInstrs m f n1 block.instrs vlo1 vhi1 vdef1 [] with
              | none => simp [hirI] at hLower
              | some r2 =>
                  rcases r2 with ⟨n2, vlo2, vhi2, vdef2, effs⟩; simp only [hirI] at hLower
                  have ⟨wf1, hRel1⟩ := bindIrBlockParams_sim (mb := mb) hMasked hvp hBp hbpIr
                  have ⟨n3, z0, hp3⟩ := pair_exists (c32 n2 0); rw [hp3] at hLower; dsimp only at hLower
                  have hEffEqLower : irSym.effects = effs := by
                    cases hTerm : block.term with
                    | trap => simp [hTerm] at hLower; rcases hLower with ⟨_, rfl⟩; rfl
                    | ret val => simp [hTerm] at hLower; split at hLower <;> cases hLower; rfl
                    | jump target args => simp [hTerm] at hLower; split at hLower <;> cases hLower; rfl
                    | brIf cond tt ta et ea =>
                        simp [hTerm] at hLower; split at hLower <;> try cases hLower
                        split at hLower <;> cases hLower; rfl
                  have hExtN2End : Sym32ArenaExt n2 nodesEnd := by
                    have hExtN2N3 := c32_ext_pure n2 0
                    rw [hp3] at hExtN2N3
                    cases hTerm : block.term with
                    | trap => simp [hTerm] at hLower; rcases hLower with ⟨rfl, _⟩; exact hExtN2N3
                    | ret val => simp [hTerm] at hLower; split at hLower <;> cases hLower; exact hExtN2N3
                    | jump target args => simp [hTerm] at hLower; split at hLower <;> cases hLower; exact hExtN2N3
                    | brIf cond tt ta et ea =>
                        simp [hTerm] at hLower; split at hLower <;> try cases hLower
                        split at hLower <;> try cases hLower
                        exact sym32ArenaExt_trans hExtN2N3 (mkOp32_ext_pure n3 .or _ _)
                  rcases irLowerInstrs_sim_trapped block.instrs n1 n2 mb paramVals [] effs []
                    vlo1 vhi1 vlo2 vhi2 vdef1 defG1 defB1 defG2 defB2 vdef2 env0 mem0 fuel0
                    wf1 rfl hMemLen hRel1 hvi hirI hEv hPeak with
                    hTr | hOk
                  · rcases hTr with ⟨newEffs, newVals, _, hEffsEq, hTrap⟩
                    simp only [List.nil_append] at hEffsEq hTrap
                    exact Or.inl ⟨newVals, by rw [hEffEqLower, hEffsEq]; simpa using execMachEffectsTrap_ext hExtN2End (hTrap [])⟩
                  · rcases hOk with
                      ⟨envEnd, memEnd, fuelEnd, newEffs, allEffs, _, wf2, hEffsEq, hLenAE, hMemEnd, hFEnd, hEvTerm, hPeakTerm, hExec2, hRel2⟩
                    simp only [List.nil_append] at hEffsEq hExec2 hRel2
                    subst hEffsEq
                    have s3 := c32_step wf2 0 hp3
                    rw [evalV2Core, hf] at hEvTerm; dsimp only at hEvTerm; rw [hb] at hEvTerm; dsimp only at hEvTerm
                    rw [evalV2CorePeak, hf] at hPeakTerm; dsimp only at hPeakTerm; rw [hb] at hPeakTerm; dsimp only at hPeakTerm
                    cases hTerm : block.term with
                    | trap =>
                        simp only [hTerm, Option.some.injEq, Prod.mk.injEq] at hLower
                        rcases hLower with ⟨rfl, rfl⟩
                        exact Or.inr ⟨allEffs, memEnd, fuelEnd, s3.2.1, hLenAE, hMemEnd, hFEnd,
                          execMachEffects_ext s3.1 (by simpa using hExec2 []), trivial⟩
                    | ret val =>
                        simp only [hTerm] at hEvTerm
                        cases hv : envEnd[val]? <;> simp [hv] at hEvTerm
                    | jump target args =>
                        simp only [hTerm] at hVal hLower hEvTerm hPeakTerm
                        cases hgp : gatherEdgePairs vlo2 vhi2 vdef2 args with
                        | none => simp [hgp] at hLower
                        | some e1 =>
                            simp only [hgp, Option.some.injEq, Prod.mk.injEq] at hLower
                            rcases hLower with ⟨rfl, rfl⟩
                            have hCheck : checkEdgeArgs f defB2 target args = true := by
                              cases hc : checkEdgeArgs f defB2 target args with
                              | false => simp [hc] at hVal
                              | true => rfl
                            unfold checkEdgeArgs at hCheck
                            cases htb : f.blocks[target]? with
                            | none => simp [htb] at hCheck
                            | some tb =>
                                simp only [htb, Bool.and_eq_true, beq_iff_eq] at hCheck
                                rcases hCheck with ⟨hLenArgs, hAllEdge⟩
                                cases fuelEnd with
                                | zero => simp at hEvTerm
                                | succ fuelNext =>
                                    simp only [htb] at hEvTerm hPeakTerm
                                    cases hG : gatherArgs envEnd args with
                                    | error e =>
                                        simp [hG] at hEvTerm
                                        exact (gatherArgs_err_ne_trapped hG hEvTerm).elim
                                    | ok nextArgs =>
                                        simp only [hG] at hEvTerm hPeakTerm
                                        cases hBpN : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                        | error e =>
                                            simp [hBpN] at hEvTerm
                                            exact (bindParams_err_ne_trapped hBpN hEvTerm).elim
                                        | ok nextEnv =>
                                            simp only [hBpN] at hEvTerm hPeakTerm
                                            have hES := gatherEdgePairs_sim hRel2 args tb.params nextArgs e1 hLenArgs hAllEdge hG hgp
                                            refine Or.inr ⟨allEffs, memEnd, fuelNext + 1, s3.2.1, hLenAE, hMemEnd, hFEnd,
                                              execMachEffects_ext s3.1 (by simpa using hExec2 []),
                                              tb, nextArgs, nextEnv, fuelNext, rfl, htb, hES.1, hES.2.1, hES.2.2.1, ?_, hBpN, hEvTerm, hPeakTerm⟩
                                            intro j v lo hi hv hp
                                            have ⟨hlo, hhi⟩ := hES.2.2.2 j v lo hi hv hp
                                            exact ⟨Nat.lt_of_lt_of_le hlo.1 s3.1.1, Nat.lt_of_lt_of_le hhi.1 s3.1.1,
                                              by rw [evalSym32_ext s3.1 mb paramVals allEffs lo hlo.1]; simpa using hlo.2 [],
                                              by rw [evalSym32_ext s3.1 mb paramVals allEffs hi hhi.1]; simpa using hhi.2 []⟩
                    | brIf cond tt ta et ea =>
                        simp only [hTerm] at hVal hLower hEvTerm hPeakTerm
                        split at hVal
                        · rename_i hBrOk
                          simp only [Bool.and_eq_true, beq_iff_eq] at hBrOk
                          rcases hBrOk with ⟨⟨hDefCond, hThenOk⟩, hElseOk⟩
                          rcases hRel2.vals cond hDefCond with ⟨cty, cval, clo, chi, hcty, hcval, hclo, hchi, _, hscLo, hscHi⟩
                          have hvdc : vdef2[cond]? = some true := by rw [hRel2.defEq]; exact hDefCond
                          simp only [hcty, hclo, hchi, hvdc] at hLower
                          have ⟨n4, or64, hp4⟩ := pair_exists (mkOp32 n3 .or clo chi); rw [hp4] at hLower; dsimp only at hLower
                          have s4 := mkOp32_step s3.2.1 .or (Nat.lt_of_lt_of_le hscLo.1 s3.1.1) (Nat.lt_of_lt_of_le hscHi.1 s3.1.1) hp4
                          have e24 := sym32ArenaExt_trans s3.1 s4.1
                          cases hg1 : gatherEdgePairs vlo2 vhi2 vdef2 ta with
                          | none => simp [hg1] at hLower
                          | some e1 =>
                              cases hg2 : gatherEdgePairs vlo2 vhi2 vdef2 ea with
                              | none => simp [hg1, hg2] at hLower
                              | some e2 =>
                                  simp only [hg1, hg2, Option.some.injEq, Prod.mk.injEq] at hLower
                                  rcases hLower with ⟨rfl, rfl⟩
                                  have hCondLt : (if cty.is64 then or64 else clo) < n4.length := by
                                    cases cty.is64 <;> simp [s4.2.2.1, Nat.lt_of_lt_of_le hscLo.1 e24.1]
                                  have hCondNz : (evalSym32 n4 mb paramVals allEffs (if cty.is64 then or64 else clo) != 0) = (cval != 0) := by
                                    cases h64 : cty.is64 with
                                    | true =>
                                        simp only [↓reduceIte]
                                        rw [s4.2.2.2, evalRvAlu, evalSym32_ext s3.1 mb paramVals allEffs clo hscLo.1,
                                          evalSym32_ext s3.1 mb paramVals allEffs chi hscHi.1]
                                        have hl := hscLo.2 []; have hh := hscHi.2 []
                                        simp only [List.append_nil] at hl hh
                                        rw [hl, hh]
                                        simp only [bne, or_lo_hi_eq_zero_iff cval]
                                    | false =>
                                        simp only [Bool.false_eq_true, ↓reduceIte]
                                        rw [evalSym32_ext e24 mb paramVals allEffs clo hscLo.1]
                                        have hl := hscLo.2 []; simp only [List.append_nil] at hl
                                        rw [hl]
                                        have hcm' : maskVal cty cval = cval := by
                                          rcases hRel2.vals cond hDefCond with ⟨cty', cval', _, _, hcty', hcval', _, _, hcm'', _, _⟩
                                          rw [hcty] at hcty'; cases hcty'; rw [hcval] at hcval'; cases hcval'; exact hcm''
                                        simp only [bne, lo32_eq_zero_iff_non64 h64 hcm']
                                  cases fuelEnd with
                                  | zero => simp at hEvTerm
                                  | succ fuelNext =>
                                      simp only [hcval] at hEvTerm hPeakTerm
                                      cases hTaken : (cval != 0) with
                                      | true =>
                                          simp only [hTaken, ↓reduceIte] at hEvTerm hPeakTerm
                                          unfold checkEdgeArgs at hThenOk
                                          cases htb : f.blocks[tt]? with
                                          | none => simp [htb] at hThenOk
                                          | some tb =>
                                              simp only [htb, Bool.and_eq_true, beq_iff_eq] at hThenOk
                                              rcases hThenOk with ⟨hLenArgs, hAllEdge⟩
                                              simp only [htb] at hEvTerm hPeakTerm
                                              cases hG : gatherArgs envEnd ta with
                                              | error e => simp [hG] at hEvTerm; exact (gatherArgs_err_ne_trapped hG hEvTerm).elim
                                              | ok nextArgs =>
                                                  simp only [hG] at hEvTerm hPeakTerm
                                                  cases hBpN : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                                  | error e => simp [hBpN] at hEvTerm; exact (bindParams_err_ne_trapped hBpN hEvTerm).elim
                                                  | ok nextEnv =>
                                                      simp only [hBpN] at hEvTerm hPeakTerm
                                                      have hES := gatherEdgePairs_sim hRel2 ta tb.params nextArgs e1 hLenArgs hAllEdge hG hg1
                                                      refine Or.inr ⟨allEffs, memEnd, fuelNext + 1, s4.2.1, hLenAE, hMemEnd, hFEnd,
                                                        execMachEffects_ext e24 (by simpa using hExec2 []),
                                                        true, tb, nextArgs, nextEnv, fuelNext, rfl, hCondLt,
                                                        by rw [hCondNz, hTaken], htb, hES.1, hES.2.1, hES.2.2.1, ?_, hBpN, hEvTerm, hPeakTerm⟩
                                                      intro j v lo hi hv hp
                                                      have ⟨hlo, hhi⟩ := hES.2.2.2 j v lo hi hv hp
                                                      exact ⟨Nat.lt_of_lt_of_le hlo.1 e24.1, Nat.lt_of_lt_of_le hhi.1 e24.1,
                                                        by rw [evalSym32_ext e24 mb paramVals allEffs lo hlo.1]; simpa using hlo.2 [],
                                                        by rw [evalSym32_ext e24 mb paramVals allEffs hi hhi.1]; simpa using hhi.2 []⟩
                                      | false =>
                                          simp only [hTaken, Bool.false_eq_true, ↓reduceIte] at hEvTerm hPeakTerm
                                          unfold checkEdgeArgs at hElseOk
                                          cases htb : f.blocks[et]? with
                                          | none => simp [htb] at hElseOk
                                          | some tb =>
                                              simp only [htb, Bool.and_eq_true, beq_iff_eq] at hElseOk
                                              rcases hElseOk with ⟨hLenArgs, hAllEdge⟩
                                              simp only [htb] at hEvTerm hPeakTerm
                                              cases hG : gatherArgs envEnd ea with
                                              | error e => simp [hG] at hEvTerm; exact (gatherArgs_err_ne_trapped hG hEvTerm).elim
                                              | ok nextArgs =>
                                                  simp only [hG] at hEvTerm hPeakTerm
                                                  cases hBpN : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                                  | error e => simp [hBpN] at hEvTerm; exact (bindParams_err_ne_trapped hBpN hEvTerm).elim
                                                  | ok nextEnv =>
                                                      simp only [hBpN] at hEvTerm hPeakTerm
                                                      have hES := gatherEdgePairs_sim hRel2 ea tb.params nextArgs e2 hLenArgs hAllEdge hG hg2
                                                      refine Or.inr ⟨allEffs, memEnd, fuelNext + 1, s4.2.1, hLenAE, hMemEnd, hFEnd,
                                                        execMachEffects_ext e24 (by simpa using hExec2 []),
                                                        false, tb, nextArgs, nextEnv, fuelNext, rfl, hCondLt,
                                                        by rw [hCondNz, hTaken], htb, hES.1, hES.2.1, hES.2.2.1, ?_, hBpN, hEvTerm, hPeakTerm⟩
                                                      intro j v lo hi hv hp
                                                      have ⟨hlo, hhi⟩ := hES.2.2.2 j v lo hi hv hp
                                                      exact ⟨Nat.lt_of_lt_of_le hlo.1 e24.1, Nat.lt_of_lt_of_le hhi.1 e24.1,
                                                        by rw [evalSym32_ext e24 mb paramVals allEffs lo hlo.1]; simpa using hlo.2 [],
                                                        by rw [evalSym32_ext e24 mb paramVals allEffs hi hhi.1]; simpa using hhi.2 []⟩
                        · cases hVal

end Magnetite.Proofs.Rv32iV2Lowering
