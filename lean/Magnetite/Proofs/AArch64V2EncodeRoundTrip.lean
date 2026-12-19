import Magnetite.AArch64.Encode

/-!
# A64 Instruction Encode/Decode Round-Trip Proofs (`AArch64V2EncodeRoundTrip`)

Proves the exact round-trip bijection between well-formed `A64Instr` AST nodes
and raw little-endian 32-bit machine-code words / byte vectors using pure
kernel-checked `Nat.testBit` arithmetic.
Zero `sorry`, zero `bv_decide`, zero `native_decide`, standard Lean axioms only.
-/

namespace Magnetite.Proofs.AArch64V2EncodeRoundTrip

open Magnetite.AArch64
open Magnetite.AArch64.Encode

/-! ## 1. Core `UInt32` / `Nat.testBit` Helpers -/

theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u16_eq_of_toNat_eq {a b : UInt16} (h : a.toNat = b.toNat) : a = b :=
  UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u32_toNat_lt (a : UInt32) : a.toNat < 4294967296 := a.toBitVec.isLt
theorem u16_toNat_lt (a : UInt16) : a.toNat < 65536 := a.toBitVec.isLt
theorem u8_toNat_lt (a : UInt8) : a.toNat < 256 := a.toBitVec.isLt

theorem u32_eq_of_testBit {a b : UInt32}
    (h : ∀ i, i < 32 → a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  apply u32_eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · exact h i hi
  · have hpow : 4294967296 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u32_toNat_lt a) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u32_toNat_lt b) hpow)]

theorem u32_toNat_ofNat_lt {n : Nat} (h : n < 4294967296) : (UInt32.ofNat n).toNat = n := by
  change n % 4294967296 = n; exact Nat.mod_eq_of_lt h

theorem tb_or (a b : UInt32) (i : Nat) :
    (a ||| b).toNat.testBit i = (a.toNat.testBit i || b.toNat.testBit i) := by
  change (a.toNat ||| b.toNat).testBit i = _; exact Nat.testBit_or a.toNat b.toNat i

theorem tb_and (a b : UInt32) (i : Nat) :
    (a &&& b).toNat.testBit i = (a.toNat.testBit i && b.toNat.testBit i) := by
  change (a.toNat &&& b.toNat).testBit i = _; exact Nat.testBit_and a.toNat b.toNat i

theorem tb_shr (a s : UInt32) (hs : s.toNat < 32) (i : Nat) :
    (a >>> s).toNat.testBit i = a.toNat.testBit (i + s.toNat) := by
  have hmod : s.toBitVec.toNat % 32 = s.toNat := Nat.mod_eq_of_lt hs
  have heq : (a >>> s).toNat = a.toNat >>> s.toNat := by
    change (a.toBitVec >>> (s.toBitVec.toNat % 32)).toNat = a.toNat >>> s.toNat
    rw [hmod]; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [heq, Nat.testBit_shiftRight, Nat.add_comm]

theorem tb_shl (a s : UInt32) (hs : s.toNat < 32) {i : Nat} (hi : i < 32) :
    (a <<< s).toNat.testBit i = (decide (s.toNat ≤ i) && a.toNat.testBit (i - s.toNat)) := by
  have hmod : s.toBitVec.toNat % 32 = s.toNat := Nat.mod_eq_of_lt hs
  have heq : (a <<< s).toNat = (a.toNat <<< s.toNat) % 2 ^ 32 := by
    change (a.toBitVec <<< (s.toBitVec.toNat % 32)).toNat = _
    rw [hmod]; simp [BitVec.toNat_shiftLeft]
  rw [heq, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft]

theorem tb_lt {a : UInt32} {k : Nat} (i : Nat) (hlt : a.toNat < 2 ^ k) (hge : k ≤ i) :
    a.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) hge))

theorem tb_mask_eq (x : UInt32) (k i : Nat) (hk : k < 32) :
    (x &&& UInt32.ofNat (2 ^ k - 1)).toNat.testBit i =
      (decide (i < k) && x.toNat.testBit i) := by
  rw [tb_and]
  have hm : 2 ^ k - 1 < 4294967296 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) hk)
  rw [u32_toNat_ofNat_lt hm, Nat.testBit_two_pow_sub_one, Bool.and_comm]

theorem u32_and_mask_lt (x : UInt32) (k : Nat) (hk : k < 32) :
    (x &&& UInt32.ofNat (2 ^ k - 1)).toNat < 2 ^ k := by
  have hm : 2 ^ k - 1 < 4294967296 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) hk)
  change (x.toNat &&& (UInt32.ofNat (2 ^ k - 1)).toNat) < 2 ^ k
  rw [u32_toNat_ofNat_lt hm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

theorem u32_and_mask_idemp (x : UInt32) (k : Nat) (hk : k < 32) (hx : x.toNat < 2 ^ k) :
    x &&& UInt32.ofNat (2 ^ k - 1) = x := by
  apply u32_eq_of_testBit; intro i _
  rw [tb_mask_eq x k i hk]
  by_cases hik : i < k
  · simp [hik]
  · simp [hik, tb_lt i hx (by omega)]

theorem u16_toUInt32_toNat (x : UInt16) : x.toUInt32.toNat = x.toNat := by
  have hx := u16_toNat_lt x
  change (x.toBitVec.setWidth 32).toNat = x.toBitVec.toNat
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]

theorem u8_toUInt32_toNat (x : UInt8) : x.toUInt32.toNat = x.toNat := by
  have hx := u8_toNat_lt x
  change (x.toBitVec.setWidth 32).toNat = x.toBitVec.toNat
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]

theorem u32_toUInt8_toNat (x : UInt32) : x.toUInt8.toNat = x.toNat % 256 := by
  change (x.toBitVec.setWidth 8).toNat = x.toBitVec.toNat % 256
  simp [BitVec.toNat_setWidth]

theorem u32_toUInt16_toNat (x : UInt32) : x.toUInt16.toNat = x.toNat % 65536 := by
  change (x.toBitVec.setWidth 16).toNat = x.toBitVec.toNat % 65536
  simp [BitVec.toNat_setWidth]

theorem u32_toUInt16_of_lt (x : UInt32) (hx : x.toNat < 65536) : x.toUInt16.toNat = x.toNat := by
  rw [u32_toUInt16_toNat, Nat.mod_eq_of_lt hx]

private theorem tb_byte_u32 (v : UInt32) (j : Nat) :
    (v &&& 0xFF).toUInt8.toUInt32.toNat.testBit j =
      (decide (j < 8) && v.toNat.testBit j) := by
  rw [u8_toUInt32_toNat, u32_toUInt8_toNat]
  rw [Nat.mod_eq_of_lt (show (v &&& (0xFF : UInt32)).toNat < 256 from u32_and_mask_lt v 8 (by decide))]
  exact tb_mask_eq v 8 j (by decide)

/-! ## 2. Little-Endian Byte Conversion & `fetchWordAt` -/

theorem bytes4ToWordLE_wordToBytes4LE (w : UInt32) :
    bytes4ToWordLE (w &&& 0xFF).toUInt8 ((w >>> 8) &&& 0xFF).toUInt8
      ((w >>> 16) &&& 0xFF).toUInt8 ((w >>> 24) &&& 0xFF).toUInt8 = w := by
  apply u32_eq_of_testBit; intro i hi
  simp only [bytes4ToWordLE, tb_or, tb_shl _ 8 (by decide) hi, tb_shl _ 16 (by decide) hi,
    tb_shl _ 24 (by decide) hi, tb_byte_u32]
  have h8 : (8 : UInt32).toNat = 8 := rfl
  have h16 : (16 : UInt32).toNat = 16 := rfl
  have h24 : (24 : UInt32).toNat = 24 := rfl
  rw [h8, h16, h24]
  by_cases c1 : i < 8
  · simp [c1, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
  · by_cases c2 : i < 16
    · simp only [c1, show 8 ≤ i by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
        show i - 8 < 8 by omega, decide_true, decide_false, Bool.false_and, Bool.true_and,
        Bool.false_or, Bool.or_false, tb_shr w 8 (by decide), h8, show i - 8 + 8 = i by omega]
    · by_cases c3 : i < 24
      · simp only [c1, show 8 ≤ i by omega, show 16 ≤ i by omega, show ¬(24 ≤ i) by omega,
          show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega, decide_true, decide_false,
          Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false, tb_shr w 16 (by decide),
          h16, show i - 16 + 16 = i by omega]
      · simp only [c1, show 8 ≤ i by omega, show 16 ≤ i by omega, show 24 ≤ i by omega,
          show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega, show i - 24 < 8 by omega,
          decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false,
          tb_shr w 24 (by decide), h24, show i - 24 + 24 = i by omega]

theorem encodeA64Bytes_length (instrs : List A64Instr) :
    (encodeA64Bytes instrs).length = 4 * instrs.length := by
  induction instrs with
  | nil => rfl
  | cons ins rest ih =>
      simp only [encodeA64Bytes, wordToBytes4LE, List.length_append, List.length_cons, ih]
      change 4 + 4 * rest.length = 4 * (rest.length + 1); omega

theorem fetchWordAt_encodeA64Bytes (instrs : List A64Instr) (i : Nat) (hi : i < instrs.length) :
    fetchWordAt (encodeA64Bytes instrs) (4 * i) = some (encodeA64Instr instrs[i]) := by
  induction instrs generalizing i with
  | nil => cases hi
  | cons ins rest ih =>
      cases i with
      | zero =>
          simp only [encodeA64Bytes, wordToBytes4LE, List.cons_append, List.nil_append,
            fetchWordAt, show (4 * 0) = 0 from rfl, show 0 % 4 = 0 from rfl,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
            List.getElem?_cons_zero, List.getElem?_cons_succ,
            bytes4ToWordLE_wordToBytes4LE, List.getElem_cons_zero]
      | succ j =>
          have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
          have hih := ih j hj
          simp only [fetchWordAt, show (4 * (j + 1)) % 4 = 0 by omega, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte]
          simp only [fetchWordAt, show (4 * j) % 4 = 0 by omega, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte] at hih
          simp only [encodeA64Bytes, wordToBytes4LE, List.cons_append, List.nil_append,
            show 4 * (j + 1) = 4 * j + 4 by omega,
            show 4 * j + 4 + 1 = 4 * j + 1 + 4 by omega,
            show 4 * j + 4 + 2 = 4 * j + 2 + 4 by omega,
            show 4 * j + 4 + 3 = 4 * j + 3 + 4 by omega,
            List.getElem?_cons_succ, List.getElem_cons_succ]
          exact hih

/-! ## 3. Exact `UInt32` Bitfield Helpers (Zero Coercion Friction) -/

private theorem tb_sf (sf : Bool) (i : Nat) :
    (sfBit sf).toNat.testBit i = (sf && decide (i = 31)) := by
  cases sf
  · simp [sfBit]
  · change (2147483648 : Nat).testBit i = decide (i = 31)
    rw [show (2147483648 : Nat) = 2 ^ 31 by decide, Nat.testBit_two_pow]; simp [eq_comm]

private theorem tb_m_2 (x : UInt32) (i : Nat) : (x &&& (0x3 : UInt32)).toNat.testBit i = (decide (i < 2) && x.toNat.testBit i) := tb_mask_eq x 2 i (by decide)
private theorem tb_m_4 (x : UInt32) (i : Nat) : (x &&& (0xF : UInt32)).toNat.testBit i = (decide (i < 4) && x.toNat.testBit i) := tb_mask_eq x 4 i (by decide)
private theorem tb_m_5 (x : UInt32) (i : Nat) : (x &&& (0x1F : UInt32)).toNat.testBit i = (decide (i < 5) && x.toNat.testBit i) := tb_mask_eq x 5 i (by decide)
private theorem tb_m_6 (x : UInt32) (i : Nat) : (x &&& (0x3F : UInt32)).toNat.testBit i = (decide (i < 6) && x.toNat.testBit i) := tb_mask_eq x 6 i (by decide)
private theorem tb_m_12 (x : UInt32) (i : Nat) : (x &&& (0xFFF : UInt32)).toNat.testBit i = (decide (i < 12) && x.toNat.testBit i) := tb_mask_eq x 12 i (by decide)
private theorem tb_m_16 (x : UInt32) (i : Nat) : (x &&& (0xFFFF : UInt32)).toNat.testBit i = (decide (i < 16) && x.toNat.testBit i) := tb_mask_eq x 16 i (by decide)
private theorem tb_m_19 (x : UInt32) (i : Nat) : (x &&& (0x0007FFFF : UInt32)).toNat.testBit i = (decide (i < 19) && x.toNat.testBit i) := tb_mask_eq x 19 i (by decide)

private theorem tb_m_2_21 (x : UInt32) {i : Nat} (hi : i < 32) :
    ((x &&& (0x3 : UInt32)) <<< 21).toNat.testBit i =
      (decide (21 ≤ i ∧ i < 23) && x.toNat.testBit (i - 21)) := by
  rw [tb_shl _ 21 (by decide) hi, show (21 : UInt32).toNat = 21 from rfl, tb_m_2]
  by_cases h1 : 21 ≤ i <;> by_cases h2 : i < 23 <;> simp [h1, h2, show (i - 21 < 2) ↔ (i < 23) by omega]

private theorem tb_m_5_5 (x : UInt32) {i : Nat} (hi : i < 32) :
    ((x &&& (0x1F : UInt32)) <<< 5).toNat.testBit i =
      (decide (5 ≤ i ∧ i < 10) && x.toNat.testBit (i - 5)) := by
  rw [tb_shl _ 5 (by decide) hi, show (5 : UInt32).toNat = 5 from rfl, tb_m_5]
  by_cases h1 : 5 ≤ i <;> by_cases h2 : i < 10 <;> simp [h1, h2, show (i - 5 < 5) ↔ (i < 10) by omega]

private theorem tb_m_5_16 (x : UInt32) {i : Nat} (hi : i < 32) :
    ((x &&& (0x1F : UInt32)) <<< 16).toNat.testBit i =
      (decide (16 ≤ i ∧ i < 21) && x.toNat.testBit (i - 16)) := by
  rw [tb_shl _ 16 (by decide) hi, show (16 : UInt32).toNat = 16 from rfl, tb_m_5]
  by_cases h1 : 16 ≤ i <;> by_cases h2 : i < 21 <;> simp [h1, h2, show (i - 16 < 5) ↔ (i < 21) by omega]

private theorem tb_m_4_12 (x : UInt32) {i : Nat} (hi : i < 32) :
    ((x &&& (0xF : UInt32)) <<< 12).toNat.testBit i =
      (decide (12 ≤ i ∧ i < 16) && x.toNat.testBit (i - 12)) := by
  rw [tb_shl _ 12 (by decide) hi, show (12 : UInt32).toNat = 12 from rfl, tb_m_4]
  by_cases h1 : 12 ≤ i <;> by_cases h2 : i < 16 <;> simp [h1, h2, show (i - 12 < 4) ↔ (i < 16) by omega]

private theorem tb_m_6_10 (x : UInt32) {i : Nat} (hi : i < 32) :
    ((x &&& (0x3F : UInt32)) <<< 10).toNat.testBit i =
      (decide (10 ≤ i ∧ i < 16) && x.toNat.testBit (i - 10)) := by
  rw [tb_shl _ 10 (by decide) hi, show (10 : UInt32).toNat = 10 from rfl, tb_m_6]
  by_cases h1 : 10 ≤ i <;> by_cases h2 : i < 16 <;> simp [h1, h2, show (i - 10 < 6) ↔ (i < 16) by omega]

private theorem tb_m_6_16 (x : UInt32) {i : Nat} (hi : i < 32) :
    ((x &&& (0x3F : UInt32)) <<< 16).toNat.testBit i =
      (decide (16 ≤ i ∧ i < 22) && x.toNat.testBit (i - 16)) := by
  rw [tb_shl _ 16 (by decide) hi, show (16 : UInt32).toNat = 16 from rfl, tb_m_6]
  by_cases h1 : 16 ≤ i <;> by_cases h2 : i < 22 <;> simp [h1, h2, show (i - 16 < 6) ↔ (i < 22) by omega]

private theorem tb_m_12_10 (x : UInt32) {i : Nat} (hi : i < 32) :
    ((x &&& (0xFFF : UInt32)) <<< 10).toNat.testBit i =
      (decide (10 ≤ i ∧ i < 22) && x.toNat.testBit (i - 10)) := by
  rw [tb_shl _ 10 (by decide) hi, show (10 : UInt32).toNat = 10 from rfl, tb_m_12]
  by_cases h1 : 10 ≤ i <;> by_cases h2 : i < 22 <;> simp [h1, h2, show (i - 10 < 12) ↔ (i < 22) by omega]

private theorem tb_m_16_5 (x : UInt16) {i : Nat} (hi : i < 32) :
    (x.toUInt32 <<< 5).toNat.testBit i =
      (decide (5 ≤ i ∧ i < 21) && x.toNat.testBit (i - 5)) := by
  rw [tb_shl _ 5 (by decide) hi, show (5 : UInt32).toNat = 5 from rfl, u16_toUInt32_toNat]
  by_cases h1 : 5 ≤ i
  · by_cases h2 : i < 21
    · simp [h1, h2]
    · simp [h1, h2, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u16_toNat_lt x) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ i - 5)))]
  · simp [h1]

private theorem tb_m_19_5 (x : UInt32) {i : Nat} (hi : i < 32) :
    ((x &&& (0x0007FFFF : UInt32)) <<< 5).toNat.testBit i =
      (decide (5 ≤ i ∧ i < 24) && x.toNat.testBit (i - 5)) := by
  rw [tb_shl _ 5 (by decide) hi, show (5 : UInt32).toNat = 5 from rfl, tb_m_19]
  by_cases h1 : 5 ≤ i <;> by_cases h2 : i < 24 <;> simp [h1, h2, show (i - 5 < 19) ↔ (i < 24) by omega]

private theorem tb_m_26 (x : UInt32) (i : Nat) :
    (x &&& (0x03FFFFFF : UInt32)).toNat.testBit i = (decide (i < 26) && x.toNat.testBit i) :=
  tb_mask_eq x 26 i (by decide)

private theorem nat_eq_of_tb {a b : Nat} (h : ∀ i, a.testBit i = b.testBit i) : a = b :=
  Nat.eq_of_testBit_eq h

private theorem u32_nat_lt_of_lt5 {r : Nat} (hr : r < 32) : (UInt32.ofNat r).toNat = r :=
  u32_toNat_ofNat_lt (Nat.lt_trans hr (by decide))

private theorem u32_nat_lt_of_lt6 {r : Nat} (hr : r < 64) : (UInt32.ofNat r).toNat = r :=
  u32_toNat_ofNat_lt (Nat.lt_trans hr (by decide))

/-! ## 4. Main `decodeA64Word_encodeA64Instr` (Direct `testBit` on `decodeA64Word`) -/

/-- Prove a masked equality `(w &&& mask) = target` from a bit formula `hw`. -/
private theorem u32_mask_eq {w target mask : UInt32}
    (h : ∀ i, i < 32 → (w.toNat.testBit i && mask.toNat.testBit i) = target.toNat.testBit i) :
    w &&& mask = target :=
  u32_eq_of_testBit (fun i hi => by rw [tb_and, h i hi])

private theorem u32_mask_eq_sf {w base mask : UInt32} (sf : Bool)
    (h : ∀ i, i < 32 → (w.toNat.testBit i && mask.toNat.testBit i) = ((sfBit sf ||| base).toNat.testBit i && mask.toNat.testBit i)) :
    w &&& mask = (sfBit sf ||| base) &&& mask :=
  u32_eq_of_testBit (fun i hi => by rw [tb_and, tb_and, h i hi])

private theorem u32_sf_bit_eq {w : UInt32} (sf : Bool)
    (h : w.toNat.testBit 31 = sf) : (w &&& 0x80000000 != 0) = sf := by
  have hm : w &&& (0x80000000 : UInt32) = sfBit sf := by
    apply u32_eq_of_testBit; intro i _; rw [tb_and, tb_sf]
    have h31 : (0x80000000 : UInt32).toNat.testBit i = decide (i = 31) := by
      change (2147483648 : Nat).testBit i = decide (i = 31)
      rw [show (2147483648 : Nat) = 2 ^ 31 by decide, Nat.testBit_two_pow]; simp [eq_comm]
    rw [h31]
    by_cases hi : i = 31
    · subst hi; simp [h]
    · simp [hi]
  rw [hm]; cases sf <;> decide

private theorem u32_ext_5_0 {w : UInt32} {r : Nat} (hr : r < 32)
    (h : ∀ i, i < 5 → w.toNat.testBit i = r.testBit i) : (w &&& 0x1F).toNat = r := by
  apply nat_eq_of_tb; intro i; rw [tb_m_5]
  by_cases hi : i < 5
  · simp [hi, h i hi]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))]

private theorem u32_ext_5_5 {w : UInt32} {r : Nat} (hr : r < 32)
    (h : ∀ i, i < 5 → w.toNat.testBit (i + 5) = r.testBit i) : ((w >>> 5) &&& 0x1F).toNat = r := by
  apply nat_eq_of_tb; intro i; rw [tb_m_5, tb_shr w 5 (by decide), show (5 : UInt32).toNat = 5 from rfl]
  by_cases hi : i < 5
  · simp [hi, h i hi]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))]

private theorem u32_ext_5_16 {w : UInt32} {r : Nat} (hr : r < 32)
    (h : ∀ i, i < 5 → w.toNat.testBit (i + 16) = r.testBit i) : ((w >>> 16) &&& 0x1F).toNat = r := by
  apply nat_eq_of_tb; intro i; rw [tb_m_5, tb_shr w 16 (by decide), show (16 : UInt32).toNat = 16 from rfl]
  by_cases hi : i < 5
  · simp [hi, h i hi]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)))]

private theorem u32_ext_4_12 {w : UInt32} {r : Nat} (hr : r < 16)
    (h : ∀ i, i < 4 → w.toNat.testBit (i + 12) = r.testBit i) : ((w >>> 12) &&& 0xF).toNat = r := by
  apply nat_eq_of_tb; intro i; rw [tb_m_4, tb_shr w 12 (by decide), show (12 : UInt32).toNat = 12 from rfl]
  by_cases hi : i < 4
  · simp [hi, h i hi]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ i)))]

private theorem u32_ext_6_10 {w : UInt32} {r : Nat} (hr : r < 64)
    (h : ∀ i, i < 6 → w.toNat.testBit (i + 10) = r.testBit i) : ((w >>> 10) &&& 0x3F).toNat = r := by
  apply nat_eq_of_tb; intro i; rw [tb_m_6, tb_shr w 10 (by decide), show (10 : UInt32).toNat = 10 from rfl]
  by_cases hi : i < 6
  · simp [hi, h i hi]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ i)))]

private theorem u32_ext_6_16 {w : UInt32} {r : Nat} (hr : r < 64)
    (h : ∀ i, i < 6 → w.toNat.testBit (i + 16) = r.testBit i) : ((w >>> 16) &&& 0x3F).toNat = r := by
  apply nat_eq_of_tb; intro i; rw [tb_m_6, tb_shr w 16 (by decide), show (16 : UInt32).toNat = 16 from rfl]
  by_cases hi : i < 6
  · simp [hi, h i hi]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ i)))]

private theorem u32_ext_2_21 {w : UInt32} {r : Nat} (hr : r < 4)
    (h : ∀ i, i < 2 → w.toNat.testBit (i + 21) = r.testBit i) : ((w >>> 21) &&& 0x3).toNat = r := by
  apply nat_eq_of_tb; intro i; rw [tb_m_2, tb_shr w 21 (by decide), show (21 : UInt32).toNat = 21 from rfl]
  by_cases hi : i < 2
  · simp [hi, h i hi]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ i)))]

private theorem u32_ext_12_10 {w : UInt32} {x : UInt16} (hx : x.toNat < 4096)
    (h : ∀ i, i < 12 → w.toNat.testBit (i + 10) = x.toNat.testBit i) :
    ((w >>> 10) &&& 0xFFF).toUInt16 = x := by
  have hlt : ((w >>> 10) &&& (0xFFF : UInt32)).toNat < 4096 := u32_and_mask_lt _ 12 (by decide)
  apply u16_eq_of_toNat_eq
  rw [u32_toUInt16_toNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
  apply nat_eq_of_tb; intro i; rw [tb_m_12, tb_shr w 10 (by decide), show (10 : UInt32).toNat = 10 from rfl]
  by_cases hi : i < 12
  · simp [hi, h i hi]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ i)))]

private theorem u32_ext_16_5 {w : UInt32} {x : UInt16}
    (h : ∀ i, i < 16 → w.toNat.testBit (i + 5) = x.toNat.testBit i) :
    ((w >>> 5) &&& 0xFFFF).toUInt16 = x := by
  have hlt : ((w >>> 5) &&& (0xFFFF : UInt32)).toNat < 65536 := u32_and_mask_lt _ 16 (by decide)
  apply u16_eq_of_toNat_eq
  rw [u32_toUInt16_toNat, Nat.mod_eq_of_lt hlt]
  apply nat_eq_of_tb; intro i; rw [tb_m_16, tb_shr w 5 (by decide), show (5 : UInt32).toNat = 5 from rfl]
  by_cases hi : i < 16
  · simp [hi, h i hi]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u16_toNat_lt x) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ i)))]

private theorem u32_ext_19_5 {w x : UInt32} (hx : x.toNat < 0x00080000)
    (h : ∀ i, i < 19 → w.toNat.testBit (i + 5) = x.toNat.testBit i) :
    (w >>> 5) &&& 0x0007FFFF = x := by
  apply u32_eq_of_testBit; intro i _; rw [tb_m_19, tb_shr w 5 (by decide), show (5 : UInt32).toNat = 5 from rfl]
  by_cases hi : i < 19
  · simp [hi, h i hi]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 19 ≤ i)))]

private theorem u32_ext_26_0 {w x : UInt32} (hx : x.toNat < 0x04000000)
    (h : ∀ i, i < 26 → w.toNat.testBit i = x.toNat.testBit i) :
    w &&& 0x03FFFFFF = x := by
  apply u32_eq_of_testBit; intro i _; rw [tb_m_26]
  by_cases hi : i < 26
  · simp [hi, h i hi]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 26 ≤ i)))]

private theorem u32_ext_6_10_u32 {w x : UInt32} (hx : x.toNat < 64)
    (h : ∀ i, i < 6 → w.toNat.testBit (i + 10) = x.toNat.testBit i) :
    (w >>> 10) &&& 0x3F = x := by
  apply u32_eq_of_testBit; intro i _; rw [tb_m_6, tb_shr w 10 (by decide), show (10 : UInt32).toNat = 10 from rfl]
  by_cases hi : i < 6
  · simp [hi, h i hi]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ i)))]

private theorem u32_ne_of_mask {w mask bad : UInt32}
    (h : w &&& mask ≠ bad &&& mask) : w ≠ bad :=
  fun heq => h (congrArg (· &&& mask) heq)

private theorem mask_bit_gt24 {m : UInt32} (hm : ∀ i, i < 24 → m.toNat.testBit i = false)
    {i : Nat} (hi : m.toNat.testBit i = true) : 24 ≤ i :=
  Nat.le_of_not_lt fun h => by rw [hm i h] at hi; cases hi

private theorem mask_bit_gt22 {m : UInt32} (hm : ∀ i, i < 22 → m.toNat.testBit i = false)
    {i : Nat} (hi : m.toNat.testBit i = true) : 22 ≤ i :=
  Nat.le_of_not_lt fun h => by rw [hm i h] at hi; cases hi

private theorem tb_of_mask_eq {w base mask : UInt32} (h : w &&& mask = base &&& mask) {i : Nat}
    (hm : mask.toNat.testBit i = true) : w.toNat.testBit i = base.toNat.testBit i := by
  have h1 := congrArg (fun x => x.toNat.testBit i) h
  simpa [tb_and, hm] using h1

private theorem tb_ret_ne {w mask : UInt32} (h : w &&& mask ≠ (0xD65F03C0 : UInt32) &&& mask) :
    (w == 0xD65F03C0) = false := by
  rw [beq_eq_false_iff_ne]; exact u32_ne_of_mask h

private theorem dp3_bit_eq (sf : Bool) (op : UInt32) (rd rn rm : Reg)
    (hrd : rd < 32) (hrn : rn < 32) (hrm : rm < 32) {i : Nat} (hi : i < 32) :
    (sfBit sf ||| op ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) |||
     ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)).toNat.testBit i =
      ((sf && decide (i = 31)) || op.toNat.testBit i ||
       (decide (16 ≤ i ∧ i < 21) && rm.testBit (i - 16)) ||
       (decide (5 ≤ i ∧ i < 10) && rn.testBit (i - 5)) ||
       (decide (i < 5) && rd.testBit i)) := by
  simp only [tb_or, tb_sf, tb_m_5_16 _ hi, tb_m_5_5 _ hi, tb_m_5,
    u32_nat_lt_of_lt5 hrm, u32_nat_lt_of_lt5 hrn, u32_nat_lt_of_lt5 hrd]

private theorem tb_mask_const_true_of_and_zero {m mask : UInt32} {i : Nat}
    (h0 : m &&& mask = 0) (hmi : m.toNat.testBit i = true) (hmask : mask.toNat.testBit i = true) : False := by
  have hz := congrArg (fun x => x.toNat.testBit i) h0
  rw [tb_and, hmi, hmask] at hz
  have hzero : (0 : UInt32).toNat.testBit i = false := Nat.zero_testBit i
  rw [hzero] at hz
  exact Bool.noConfusion hz

private theorem u32_beq_false_of_submask {w target m sm : UInt32}
    (hsm : m &&& sm = sm) (h : (w &&& sm) ≠ (target &&& sm)) :
    ((w &&& m) == target) = false := by
  rw [beq_eq_false_iff_ne]
  intro heq
  have h1 := congrArg (· &&& sm) heq
  have hassoc : (w &&& m) &&& sm = w &&& (m &&& sm) :=
    u32_eq_of_testBit (fun i _ => by simp only [tb_and, Bool.and_assoc])
  rw [hassoc, hsm] at h1
  exact h h1

private theorem u32_beq_false_of_mask_eq {w target base m : UInt32}
    (hw : w &&& m = base &&& m) (h : (base &&& m) ≠ target) :
    ((w &&& m) == target) = false := by
  rw [hw, beq_eq_false_iff_ne]; exact h

private theorem u32_beq_true_of_mask_eq {w target base m : UInt32}
    (hw : w &&& m = base &&& m) (h : (base &&& m) = target) :
    ((w &&& m) == target) = true := by
  rw [hw, h, beq_self_eq_true]

private theorem tb_001F03FF_true {i : Nat} (h : (16 ≤ i ∧ i < 21) ∨ (5 ≤ i ∧ i < 10) ∨ i < 5) :
    (0x001F03FF : UInt32).toNat.testBit i = true := by
  have : ∀ j, j < 21 → ((16 ≤ j ∧ j < 21) ∨ (5 ≤ j ∧ j < 10) ∨ j < 5) → (0x001F03FF : UInt32).toNat.testBit j = true := by decide
  exact this i (by omega) h

private theorem tb_001FF3FF_true {i : Nat} (h : (16 ≤ i ∧ i < 21) ∨ (12 ≤ i ∧ i < 16) ∨ (5 ≤ i ∧ i < 10) ∨ i < 5) :
    (0x001FF3FF : UInt32).toNat.testBit i = true := by
  have : ∀ j, j < 21 → ((16 ≤ j ∧ j < 21) ∨ (12 ≤ j ∧ j < 16) ∨ (5 ≤ j ∧ j < 10) ∨ j < 5) → (0x001FF3FF : UInt32).toNat.testBit j = true := by decide
  exact this i (by omega) h

private theorem tb_003FFFFF_true {i : Nat} (h : i < 22) : (0x003FFFFF : UInt32).toNat.testBit i = true := by
  have : ∀ j, j < 22 → (0x003FFFFF : UInt32).toNat.testBit j = true := by decide
  exact this i h

private theorem tb_007FFFFF_true {i : Nat} (h : i < 23) : (0x007FFFFF : UInt32).toNat.testBit i = true := by
  have : ∀ j, j < 23 → (0x007FFFFF : UInt32).toNat.testBit j = true := by decide
  exact this i h

private theorem tb_00FFFFFF_true {i : Nat} (h : i < 24) : (0x00FFFFFF : UInt32).toNat.testBit i = true := by
  have : ∀ j, j < 24 → (0x00FFFFFF : UInt32).toNat.testBit j = true := by decide
  exact this i h

private theorem dp3_mask_eq (sf : Bool) (op : UInt32) (rd rn rm : Reg)
    (hrd : rd < 32) (hrn : rn < 32) (hrm : rm < 32) (m : UInt32)
    (hm : m &&& 0x001F03FF = 0) :
    (sfBit sf ||| op ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) |||
     ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)) &&& m =
    (sfBit sf ||| op) &&& m := by
  apply u32_mask_eq_sf sf; intro i hi
  cases hmi : m.toNat.testBit i
  · simp
  · have hzero : ¬(16 ≤ i ∧ i < 21) ∧ ¬(5 ≤ i ∧ i < 10) ∧ ¬(i < 5) :=
      ⟨fun h => tb_mask_const_true_of_and_zero hm hmi (tb_001F03FF_true (Or.inl h)),
       fun h => tb_mask_const_true_of_and_zero hm hmi (tb_001F03FF_true (Or.inr (Or.inl h))),
       fun h => tb_mask_const_true_of_and_zero hm hmi (tb_001F03FF_true (Or.inr (Or.inr h)))⟩
    rw [dp3_bit_eq sf op rd rn rm hrd hrn hrm hi, tb_or, tb_sf]
    simp [hzero]

private theorem imm12_bit_eq (sf : Bool) (op : UInt32) (rd rn : Reg) (imm12 : UInt16)
    (hrd : rd < 32) (hrn : rn < 32) {i : Nat} (hi : i < 32) :
    (sfBit sf ||| op ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) |||
     ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)).toNat.testBit i =
      ((sf && decide (i = 31)) || op.toNat.testBit i ||
       (decide (10 ≤ i ∧ i < 22) && imm12.toNat.testBit (i - 10)) ||
       (decide (5 ≤ i ∧ i < 10) && rn.testBit (i - 5)) ||
       (decide (i < 5) && rd.testBit i)) := by
  simp only [tb_or, tb_sf, tb_m_12_10 _ hi, tb_m_5_5 _ hi, tb_m_5,
    u16_toUInt32_toNat, u32_nat_lt_of_lt5 hrn, u32_nat_lt_of_lt5 hrd]

private theorem imm12_mask_eq (sf : Bool) (op : UInt32) (rd rn : Reg) (imm12 : UInt16)
    (hrd : rd < 32) (hrn : rn < 32) (m : UInt32)
    (hm : m &&& 0x003FFFFF = 0) :
    (sfBit sf ||| op ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) |||
     ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)) &&& m =
    (sfBit sf ||| op) &&& m := by
  apply u32_mask_eq_sf sf; intro i hi
  cases hmi : m.toNat.testBit i
  · simp
  · have hlt22 : ¬(i < 22) := fun hlt => tb_mask_const_true_of_and_zero hm hmi (tb_003FFFFF_true hlt)
    rw [imm12_bit_eq sf op rd rn imm12 hrd hrn hi, tb_or, tb_sf]
    simp [show ¬(10 ≤ i ∧ i < 22) by omega, show ¬(5 ≤ i ∧ i < 10) by omega, show ¬(i < 5) by omega]

private theorem tb_low_zero_u32 {op : UInt32} {k i : Nat} (hk : op.toNat % 2 ^ k = 0) (hi : i < k) :
    op.toNat.testBit i = false := by
  have h := congrArg (fun n => n.testBit i) hk
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.zero_testBit] at h
  exact h

private theorem tb_FC000000_false {i : Nat} (hi : i < 26) : (0xFC000000 : UInt32).toNat.testBit i = false :=
  tb_low_zero_u32 (by decide) hi

private theorem tb_b_mask_eq (op : UInt32) (imm26 : UInt32) (hlow : op.toNat % 2 ^ 26 = 0) :
    (op ||| (imm26 &&& 0x03FFFFFF)) &&& 0xFC000000 = op := by
  apply u32_eq_of_testBit; intro i hi
  rw [tb_and, tb_or, tb_m_26]
  by_cases h26 : i < 26
  · rw [decide_eq_true h26, tb_FC000000_false h26, tb_low_zero_u32 hlow h26]; simp
  · have hfc : (0xFC000000 : UInt32).toNat.testBit i = true := by
      have : ∀ j, j < 32 → ¬(j < 26) → (0xFC000000 : UInt32).toNat.testBit j = true := by decide
      exact this i hi h26
    rw [decide_eq_false h26, hfc]; simp

private theorem tb_b_imm_eq (op : UInt32) (imm26 : UInt32) (hlow : op.toNat % 2 ^ 26 = 0)
    (hwf : imm26.toNat < 67108864) :
    (op ||| (imm26 &&& 0x03FFFFFF)) &&& 0x03FFFFFF = imm26 :=
  u32_ext_26_0 hwf (fun i hi => by
    rw [tb_or, tb_m_26, tb_low_zero_u32 hlow hi]; simp [hi])

private theorem tb_cb_mask_eq (sf : Bool) (op : UInt32) (rt : Reg) (imm19 : UInt32)
    (hrt : rt < 32) (m : UInt32) (h0 : m &&& 0x00FFFFFF = 0) :
    (sfBit sf ||| op ||| ((imm19 &&& 0x0007FFFF) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& m =
    (sfBit sf ||| op) &&& m := by
  apply u32_mask_eq_sf sf; intro i hi
  cases hmi : m.toNat.testBit i
  · simp
  · have h24 : ¬(i < 24) := fun h => tb_mask_const_true_of_and_zero h0 hmi (tb_00FFFFFF_true h)
    simp only [tb_or, tb_sf, tb_m_19_5 _ hi, tb_m_5, u32_nat_lt_of_lt5 hrt,
      show ¬(5 ≤ i ∧ i < 24) by omega, show ¬(i < 5) by omega, decide_false, Bool.false_and, Bool.or_false]

private theorem tb_cb_sf_eq (sf : Bool) (op : UInt32) (rt : Reg) (imm19 : UInt32)
    (hrt : rt < 32) (h31 : op.toNat.testBit 31 = false) :
    ((sfBit sf ||| op ||| ((imm19 &&& 0x0007FFFF) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0x80000000 != 0) = sf :=
  u32_sf_bit_eq sf (by
    simp only [tb_or, tb_sf, tb_m_19_5 _ (by omega : 31 < 32), tb_m_5, u32_nat_lt_of_lt5 hrt, h31]
    simp)

private theorem tb_cb_rt_eq (sf : Bool) (op : UInt32) (rt : Reg) (imm19 : UInt32)
    (hrt : rt < 32) (hlow : op.toNat % 2 ^ 5 = 0) :
    ((sfBit sf ||| op ||| ((imm19 &&& 0x0007FFFF) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0x1F).toNat = rt :=
  u32_ext_5_0 hrt (fun i hi => by
    simp only [tb_or, tb_sf, tb_m_19_5 _ (by omega : i < 32), tb_m_5, u32_nat_lt_of_lt5 hrt,
      tb_low_zero_u32 hlow hi, show i ≠ 31 by omega, show ¬(5 ≤ i ∧ i < 24) by omega, hi,
      decide_true, decide_false, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_or])

private theorem tb_cb_imm_eq (sf : Bool) (op : UInt32) (rt : Reg) (imm19 : UInt32)
    (hrt : rt < 32) (himm : imm19.toNat < 524288) (hlow : op.toNat % 2 ^ 24 = 0) :
    ((sfBit sf ||| op ||| ((imm19 &&& 0x0007FFFF) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) >>> 5) &&& 0x0007FFFF = imm19 :=
  u32_ext_19_5 himm (fun i hi => by
    have hlow' : op.toNat.testBit (i + 5) = false := tb_low_zero_u32 hlow (show i + 5 < 24 by omega)
    rw [tb_or, tb_or, tb_or, tb_sf, tb_m_19_5 _ (by omega : i + 5 < 32), tb_m_5, u32_nat_lt_of_lt5 hrt, hlow']
    have h1 : decide (i + 5 = 31) = false := decide_eq_false (by omega)
    have h2 : decide (5 ≤ i + 5 ∧ i + 5 < 24) = true := decide_eq_true (by omega)
    have h3 : decide (i + 5 < 5) = false := decide_eq_false (by omega)
    rw [h1, h2, h3, show i + 5 - 5 = i by omega]
    simp)

theorem decodeA64Word_encodeA64Instr (ins : A64Instr) (hwf : wfA64Instr ins = true) :
    decodeA64Word (encodeA64Instr ins) = some ins := by
  cases ins with
  | ret => decide
  | b imm26 =>
      simp only [wfA64Instr, decide_eq_true_eq] at hwf
      have hmask : encodeA64Instr (.b imm26) &&& 0xFC000000 = 0x14000000 :=
        tb_b_mask_eq 0x14000000 imm26 (by decide)
      have himm : encodeA64Instr (.b imm26) &&& 0x03FFFFFF = imm26 :=
        tb_b_imm_eq 0x14000000 imm26 (by decide) hwf
      rw [decodeA64Word]; simp only [tb_ret_ne (mask := 0xFC000000) (by rw [hmask]; decide), hmask, himm, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
  | bl imm26 =>
      simp only [wfA64Instr, decide_eq_true_eq] at hwf
      have hmask : encodeA64Instr (.bl imm26) &&& 0xFC000000 = 0x94000000 :=
        tb_b_mask_eq 0x94000000 imm26 (by decide)
      have himm : encodeA64Instr (.bl imm26) &&& 0x03FFFFFF = imm26 :=
        tb_b_imm_eq 0x94000000 imm26 (by decide) hwf
      rw [decodeA64Word]; simp only [tb_ret_ne (mask := 0xFC000000) (by rw [hmask]; decide), hmask, himm, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, show ((0x94000000 : UInt32) == 0x14000000) = false by decide]
  | cbz sf rt imm19 =>
      simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq] at hwf
      have hm := tb_cb_mask_eq sf 0x34000000 rt imm19 hwf.1
      have hsf := tb_cb_sf_eq sf 0x34000000 rt imm19 hwf.1 (by decide)
      have hrt := tb_cb_rt_eq sf 0x34000000 rt imm19 hwf.1 (by decide)
      have himm := tb_cb_imm_eq sf 0x34000000 rt imm19 hwf.1 hwf.2 (by decide)
      have hret := tb_ret_ne (mask := 0x7F000000) (by rw [hm 0x7F000000 (by decide)]; cases sf <;> decide)
      have h1 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x14000000) (by cases sf <;> decide)
      have h2 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x94000000) (by cases sf <;> decide)
      have h3 := u32_beq_true_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x34000000) (by cases sf <;> decide)
      rw [encodeA64Instr, decodeA64Word]
      simp only [hret, h1, h2, h3, hsf, hrt, himm, Bool.false_eq_true, ↓reduceIte]
  | cbnz sf rt imm19 =>
      simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq] at hwf
      have hm := tb_cb_mask_eq sf 0x35000000 rt imm19 hwf.1
      have hsf := tb_cb_sf_eq sf 0x35000000 rt imm19 hwf.1 (by decide)
      have hrt := tb_cb_rt_eq sf 0x35000000 rt imm19 hwf.1 (by decide)
      have himm := tb_cb_imm_eq sf 0x35000000 rt imm19 hwf.1 hwf.2 (by decide)
      have hret := tb_ret_ne (mask := 0x7F000000) (by rw [hm 0x7F000000 (by decide)]; cases sf <;> decide)
      have h1 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x14000000) (by cases sf <;> decide)
      have h2 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x94000000) (by cases sf <;> decide)
      have h3 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x34000000) (by cases sf <;> decide)
      have h4 := u32_beq_true_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x35000000) (by cases sf <;> decide)
      rw [encodeA64Instr, decodeA64Word]
      simp only [hret, h1, h2, h3, h4, hsf, hrt, himm, Bool.false_eq_true, ↓reduceIte]
  | movz sf rd imm16 hw =>
      simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq] at hwf
      have hhw4 : hw < 4 := by cases sf <;> simp_all <;> omega
      have htb : ∀ i, i < 32 → (encodeA64Instr (.movz sf rd imm16 hw)).toNat.testBit i =
          ((sf && decide (i = 31)) || (0x52800000 : UInt32).toNat.testBit i || (decide (21 ≤ i ∧ i < 23) && hw.testBit (i - 21)) || (decide (5 ≤ i ∧ i < 21) && imm16.toNat.testBit (i - 5)) || (decide (i < 5) && rd.testBit i)) :=
        fun i hi => by simp only [encodeA64Instr, tb_or, tb_sf, tb_m_2_21 _ hi, tb_m_16_5 _ hi, tb_m_5, u32_toNat_ofNat_lt (by omega : hw < 4294967296), u32_nat_lt_of_lt5 hwf.1]
      have hm : ∀ m : UInt32, m &&& 0x007FFFFF = 0 → encodeA64Instr (.movz sf rd imm16 hw) &&& m = (sfBit sf ||| 0x52800000) &&& m :=
        fun m h0 => u32_mask_eq_sf sf (fun i hi => by
          cases hmi : m.toNat.testBit i
          · simp
          · have h23 : ¬(i < 23) := fun h => tb_mask_const_true_of_and_zero h0 hmi (tb_007FFFFF_true h)
            rw [htb i hi, tb_or, tb_sf]; simp [show ¬(21 ≤ i ∧ i < 23) by omega, show ¬(5 ≤ i ∧ i < 21) by omega, show ¬(i < 5) by omega])
      have hlow21 : (0x52800000 : UInt32).toNat % 2 ^ 21 = 0 := by decide
      have hsf := u32_sf_bit_eq sf (by rw [htb 31 (by omega), show (0x52800000 : UInt32).toNat.testBit 31 = false by decide]; simp)
      have hrd := u32_ext_5_0 hwf.1 (fun i hi => by rw [htb i (by omega), tb_low_zero_u32 hlow21 (by omega)]; simp [show i ≠ 31 by omega, show ¬(21 ≤ i ∧ i < 23) by omega, show ¬(5 ≤ i ∧ i < 21) by omega, hi])
      have hhwE := u32_ext_2_21 hhw4 (fun i hi => by
        rw [htb (i + 21) (by omega), show (0x52800000 : UInt32).toNat.testBit (i + 21) = false by
          have : ∀ j, j < 2 → (0x52800000 : UInt32).toNat.testBit (j + 21) = false := by decide
          exact this i hi]
        rw [decide_eq_false (by omega : i + 21 ≠ 31), decide_eq_true (by omega : 21 ≤ i + 21 ∧ i + 21 < 23),
            decide_eq_false (by omega : ¬(5 ≤ i + 21 ∧ i + 21 < 21)), decide_eq_false (by omega : ¬(i + 21 < 5)),
            show i + 21 - 21 = i by omega]; simp)
      have himm := u32_ext_16_5 (x := imm16) (fun i hi => by
        rw [htb (i + 5) (by omega), tb_low_zero_u32 hlow21 (by omega)]
        rw [decide_eq_false (by omega : i + 5 ≠ 31), decide_eq_false (by omega : ¬(21 ≤ i + 5 ∧ i + 5 < 23)),
            decide_eq_true (by omega : 5 ≤ i + 5 ∧ i + 5 < 21), decide_eq_false (by omega : ¬(i + 5 < 5)),
            show i + 5 - 5 = i by omega]
        cases sf <;> simp)
      have hsfHw : (!sf && decide (hw ≥ 2)) = false := by cases sf <;> simp_all <;> omega
      have hret := tb_ret_ne (mask := 0x7F800000) (by rw [hm 0x7F800000 (by decide)]; cases sf <;> decide)
      have h1 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x14000000) (by cases sf <;> decide)
      have h2 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x94000000) (by cases sf <;> decide)
      have h3 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x34000000) (by cases sf <;> decide)
      have h4 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x35000000) (by cases sf <;> decide)
      have h5 := u32_beq_true_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x52800000) (by cases sf <;> decide)
      rw [decodeA64Word]
      simp only [hret, h1, h2, h3, h4, h5, hsf, hrd, hhwE, himm, hsfHw, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  | movk sf rd imm16 hw =>
      simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq] at hwf
      have hhw4 : hw < 4 := by cases sf <;> simp_all <;> omega
      have htb : ∀ i, i < 32 → (encodeA64Instr (.movk sf rd imm16 hw)).toNat.testBit i =
          ((sf && decide (i = 31)) || (0x72800000 : UInt32).toNat.testBit i || (decide (21 ≤ i ∧ i < 23) && hw.testBit (i - 21)) || (decide (5 ≤ i ∧ i < 21) && imm16.toNat.testBit (i - 5)) || (decide (i < 5) && rd.testBit i)) :=
        fun i hi => by simp only [encodeA64Instr, tb_or, tb_sf, tb_m_2_21 _ hi, tb_m_16_5 _ hi, tb_m_5, u32_toNat_ofNat_lt (by omega : hw < 4294967296), u32_nat_lt_of_lt5 hwf.1]
      have hm : ∀ m : UInt32, m &&& 0x007FFFFF = 0 → encodeA64Instr (.movk sf rd imm16 hw) &&& m = (sfBit sf ||| 0x72800000) &&& m :=
        fun m h0 => u32_mask_eq_sf sf (fun i hi => by
          cases hmi : m.toNat.testBit i
          · simp
          · have h23 : ¬(i < 23) := fun h => tb_mask_const_true_of_and_zero h0 hmi (tb_007FFFFF_true h)
            rw [htb i hi, tb_or, tb_sf]; simp [show ¬(21 ≤ i ∧ i < 23) by omega, show ¬(5 ≤ i ∧ i < 21) by omega, show ¬(i < 5) by omega])
      have hlow21 : (0x72800000 : UInt32).toNat % 2 ^ 21 = 0 := by decide
      have hsf := u32_sf_bit_eq sf (by rw [htb 31 (by omega), show (0x72800000 : UInt32).toNat.testBit 31 = false by decide]; simp)
      have hrd := u32_ext_5_0 hwf.1 (fun i hi => by rw [htb i (by omega), tb_low_zero_u32 hlow21 (by omega)]; simp [show i ≠ 31 by omega, show ¬(21 ≤ i ∧ i < 23) by omega, show ¬(5 ≤ i ∧ i < 21) by omega, hi])
      have hhwE := u32_ext_2_21 hhw4 (fun i hi => by
        rw [htb (i + 21) (by omega), show (0x72800000 : UInt32).toNat.testBit (i + 21) = false by
          have : ∀ j, j < 2 → (0x72800000 : UInt32).toNat.testBit (j + 21) = false := by decide
          exact this i hi]
        rw [decide_eq_false (by omega : i + 21 ≠ 31), decide_eq_true (by omega : 21 ≤ i + 21 ∧ i + 21 < 23),
            decide_eq_false (by omega : ¬(5 ≤ i + 21 ∧ i + 21 < 21)), decide_eq_false (by omega : ¬(i + 21 < 5)),
            show i + 21 - 21 = i by omega]; simp)
      have himm := u32_ext_16_5 (x := imm16) (fun i hi => by
        rw [htb (i + 5) (by omega), tb_low_zero_u32 hlow21 (by omega)]
        rw [decide_eq_false (by omega : i + 5 ≠ 31), decide_eq_false (by omega : ¬(21 ≤ i + 5 ∧ i + 5 < 23)),
            decide_eq_true (by omega : 5 ≤ i + 5 ∧ i + 5 < 21), decide_eq_false (by omega : ¬(i + 5 < 5)),
            show i + 5 - 5 = i by omega]
        cases sf <;> simp)
      have hsfHw : (!sf && decide (hw ≥ 2)) = false := by cases sf <;> simp_all <;> omega
      have hret := tb_ret_ne (mask := 0x7F800000) (by rw [hm 0x7F800000 (by decide)]; cases sf <;> decide)
      have h1 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x14000000) (by cases sf <;> decide)
      have h2 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x94000000) (by cases sf <;> decide)
      have h3 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x34000000) (by cases sf <;> decide)
      have h4 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x35000000) (by cases sf <;> decide)
      have h5 := u32_beq_true_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x72800000) (by cases sf <;> decide)
      have h6 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x52800000) (by cases sf <;> decide)
      rw [decodeA64Word]
      simp only [hret, h1, h2, h3, h4, h5, h6, hsf, hrd, hhwE, himm, hsfHw, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
  | sbfm sf rd rn immr imms =>
      simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq] at hwf
      have hvalid := hwf.2
      have himmrLt : immr < 64 := by cases sf <;> simp [sbfmValid] at hvalid <;> omega
      have himmsLt : imms < 64 := by cases sf <;> simp [sbfmValid] at hvalid <;> rcases hvalid.2 with (rfl | rfl) | rfl <;> omega
      have hN : ∀ i, (if sf then (0x00400000 : UInt32) else 0).toNat.testBit i = (sf && decide (i = 22)) := fun i => by
        cases sf
        · simp
        · change (4194304 : Nat).testBit i = decide (i = 22); rw [show (4194304 : Nat) = 2 ^ 22 by decide, Nat.testBit_two_pow]; simp [eq_comm]
      have htb : ∀ i, i < 32 → (encodeA64Instr (.sbfm sf rd rn immr imms)).toNat.testBit i =
          ((sf && decide (i = 31)) || (0x13000000 : UInt32).toNat.testBit i || (sf && decide (i = 22)) ||
           (decide (16 ≤ i ∧ i < 22) && immr.testBit (i - 16)) || (decide (10 ≤ i ∧ i < 16) && imms.testBit (i - 10)) ||
           (decide (5 ≤ i ∧ i < 10) && rn.testBit (i - 5)) || (decide (i < 5) && rd.testBit i)) :=
        fun i hi => by simp only [encodeA64Instr, tb_or, tb_sf, hN, tb_m_6_16 _ hi, tb_m_6_10 _ hi, tb_m_5_5 _ hi, tb_m_5, u32_nat_lt_of_lt6 himmrLt, u32_nat_lt_of_lt6 himmsLt, u32_nat_lt_of_lt5 hwf.1.2, u32_nat_lt_of_lt5 hwf.1.1]
      have hm : ∀ m : UInt32, m &&& 0x007FFFFF = 0 → encodeA64Instr (.sbfm sf rd rn immr imms) &&& m = (sfBit sf ||| 0x13000000) &&& m :=
        fun m h0 => u32_mask_eq_sf sf (fun i hi => by
          cases hmi : m.toNat.testBit i
          · simp
          · have h23 : ¬(i < 23) := fun h => tb_mask_const_true_of_and_zero h0 hmi (tb_007FFFFF_true h)
            rw [htb i hi, tb_or, tb_sf]; simp [show i ≠ 22 by omega, show ¬(16 ≤ i ∧ i < 22) by omega, show ¬(10 ≤ i ∧ i < 16) by omega, show ¬(5 ≤ i ∧ i < 10) by omega, show ¬(i < 5) by omega])
      have hlow24 : (0x13000000 : UInt32).toNat % 2 ^ 24 = 0 := by decide
      have hsf := u32_sf_bit_eq sf (by rw [htb 31 (by omega), show (0x13000000 : UInt32).toNat.testBit 31 = false by decide]; simp)
      have hnEq : (encodeA64Instr (.sbfm sf rd rn immr imms) >>> 31) &&& (1 : UInt32) =
                  (encodeA64Instr (.sbfm sf rd rn immr imms) >>> 22) &&& (1 : UInt32) := by
        apply u32_eq_of_testBit; intro i _
        rw [show (1 : UInt32) = UInt32.ofNat (2 ^ 1 - 1) from rfl, tb_mask_eq _ 1 i (by decide), tb_mask_eq _ 1 i (by decide), tb_shr _ 31 (by decide), tb_shr _ 22 (by decide)]
        by_cases h0 : i = 0
        · subst h0; simp only [show 0 < 1 by omega, decide_true, Bool.true_and, show (31 : UInt32).toNat = 31 from rfl, show (22 : UInt32).toNat = 22 from rfl, Nat.zero_add, htb 31 (by omega), htb 22 (by omega), show (0x13000000 : UInt32).toNat.testBit 31 = false by decide, show (0x13000000 : UInt32).toNat.testBit 22 = false by decide]
          cases sf <;> simp
        · simp [show ¬(i < 1) by omega]
      have hrd := u32_ext_5_0 hwf.1.1 (fun i hi => by rw [htb i (by omega), tb_low_zero_u32 hlow24 (by omega)]; rw [decide_eq_false (by omega : i ≠ 31), decide_eq_false (by omega : i ≠ 22), decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 22)), decide_eq_false (by omega : ¬(10 ≤ i ∧ i < 16)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_true hi]; simp)
      have hrn := u32_ext_5_5 hwf.1.2 (fun i hi => by rw [htb (i + 5) (by omega), tb_low_zero_u32 hlow24 (by omega)]; rw [decide_eq_false (by omega : i + 5 ≠ 31), decide_eq_false (by omega : i + 5 ≠ 22), decide_eq_false (by omega : ¬(16 ≤ i + 5 ∧ i + 5 < 22)), decide_eq_false (by omega : ¬(10 ≤ i + 5 ∧ i + 5 < 16)), decide_eq_true (by omega : 5 ≤ i + 5 ∧ i + 5 < 10), decide_eq_false (by omega : ¬(i + 5 < 5)), show i + 5 - 5 = i by omega]; simp)
      have himmrE := u32_ext_6_16 himmrLt (fun i hi => by rw [htb (i + 16) (by omega), tb_low_zero_u32 hlow24 (by omega)]; rw [decide_eq_false (by omega : i + 16 ≠ 31), decide_eq_false (by omega : i + 16 ≠ 22), decide_eq_true (by omega : 16 ≤ i + 16 ∧ i + 16 < 22), decide_eq_false (by omega : ¬(10 ≤ i + 16 ∧ i + 16 < 16)), decide_eq_false (by omega : ¬(5 ≤ i + 16 ∧ i + 16 < 10)), decide_eq_false (by omega : ¬(i + 16 < 5)), show i + 16 - 16 = i by omega]; simp)
      have himmsE := u32_ext_6_10 himmsLt (fun i hi => by rw [htb (i + 10) (by omega), tb_low_zero_u32 hlow24 (by omega)]; rw [decide_eq_false (by omega : i + 10 ≠ 31), decide_eq_false (by omega : i + 10 ≠ 22), decide_eq_false (by omega : ¬(16 ≤ i + 10 ∧ i + 10 < 22)), decide_eq_true (by omega : 10 ≤ i + 10 ∧ i + 10 < 16), decide_eq_false (by omega : ¬(5 ≤ i + 10 ∧ i + 10 < 10)), decide_eq_false (by omega : ¬(i + 10 < 5)), show i + 10 - 10 = i by omega]; simp)
      have hret := tb_ret_ne (mask := 0x7F800000) (by rw [hm 0x7F800000 (by decide)]; cases sf <;> decide)
      have h1 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x14000000) (by cases sf <;> decide)
      have h2 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x94000000) (by cases sf <;> decide)
      have h3 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x34000000) (by cases sf <;> decide)
      have h4 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x35000000) (by cases sf <;> decide)
      have h5 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x52800000) (by cases sf <;> decide)
      have h6 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x72800000) (by cases sf <;> decide)
      have h7 := u32_beq_true_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x13000000) (by cases sf <;> decide)
      rw [decodeA64Word]
      simp only [hret, h1, h2, h3, h4, h5, h6, h7, hsf, hnEq, hrd, hrn, himmrE, himmsE, hvalid, Bool.false_or, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self]
  | addImm sf rd rn imm12 =>
      simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq] at hwf
      have hm := imm12_mask_eq sf 0x11000000 rd rn imm12 hwf.1.1 hwf.1.2
      have hlow24 : (0x11000000 : UInt32).toNat % 2 ^ 24 = 0 := by decide
      have hsf := u32_sf_bit_eq sf (by rw [imm12_bit_eq sf 0x11000000 rd rn imm12 hwf.1.1 hwf.1.2 (by omega), show (0x11000000 : UInt32).toNat.testBit 31 = false by decide]; simp)
      have hrd := u32_ext_5_0 hwf.1.1 (fun i hi => by rw [imm12_bit_eq sf 0x11000000 rd rn imm12 hwf.1.1 hwf.1.2 (by omega), tb_low_zero_u32 hlow24 (by omega)]; rw [decide_eq_false (by omega : i ≠ 31), decide_eq_false (by omega : ¬(10 ≤ i ∧ i < 22)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_true hi]; simp)
      have hrn := u32_ext_5_5 hwf.1.2 (fun i hi => by rw [imm12_bit_eq sf 0x11000000 rd rn imm12 hwf.1.1 hwf.1.2 (by omega), tb_low_zero_u32 hlow24 (by omega)]; rw [decide_eq_false (by omega : i + 5 ≠ 31), decide_eq_false (by omega : ¬(10 ≤ i + 5 ∧ i + 5 < 22)), decide_eq_true (by omega : 5 ≤ i + 5 ∧ i + 5 < 10), decide_eq_false (by omega : ¬(i + 5 < 5)), show i + 5 - 5 = i by omega]; simp)
      have himm := u32_ext_12_10 hwf.2 (fun i hi => by rw [imm12_bit_eq sf 0x11000000 rd rn imm12 hwf.1.1 hwf.1.2 (by omega), tb_low_zero_u32 hlow24 (by omega)]; rw [decide_eq_false (by omega : i + 10 ≠ 31), decide_eq_true (by omega : 10 ≤ i + 10 ∧ i + 10 < 22), decide_eq_false (by omega : ¬(5 ≤ i + 10 ∧ i + 10 < 10)), decide_eq_false (by omega : ¬(i + 10 < 5)), show i + 10 - 10 = i by omega]; simp)
      have hret := tb_ret_ne (mask := 0x7FC00000) (by rw [hm 0x7FC00000 (by decide)]; cases sf <;> decide)
      have h1 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x14000000) (by cases sf <;> decide)
      have h2 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x94000000) (by cases sf <;> decide)
      have h3 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x34000000) (by cases sf <;> decide)
      have h4 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x35000000) (by cases sf <;> decide)
      have h5 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x52800000) (by cases sf <;> decide)
      have h6 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x72800000) (by cases sf <;> decide)
      have h7 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x13000000) (by cases sf <;> decide)
      have h8 := u32_beq_true_of_mask_eq (hm 0x7FC00000 (by decide)) (target := 0x11000000) (by cases sf <;> decide)
      rw [encodeA64Instr, decodeA64Word]
      simp only [hret, h1, h2, h3, h4, h5, h6, h7, h8, hsf, hrd, hrn, himm, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  | subImm sf rd rn imm12 =>
      simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq] at hwf
      have hm := imm12_mask_eq sf 0x51000000 rd rn imm12 hwf.1.1 hwf.1.2
      have hlow24 : (0x51000000 : UInt32).toNat % 2 ^ 24 = 0 := by decide
      have hsf := u32_sf_bit_eq sf (by rw [imm12_bit_eq sf 0x51000000 rd rn imm12 hwf.1.1 hwf.1.2 (by omega), show (0x51000000 : UInt32).toNat.testBit 31 = false by decide]; simp)
      have hrd := u32_ext_5_0 hwf.1.1 (fun i hi => by rw [imm12_bit_eq sf 0x51000000 rd rn imm12 hwf.1.1 hwf.1.2 (by omega), tb_low_zero_u32 hlow24 (by omega)]; rw [decide_eq_false (by omega : i ≠ 31), decide_eq_false (by omega : ¬(10 ≤ i ∧ i < 22)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_true hi]; simp)
      have hrn := u32_ext_5_5 hwf.1.2 (fun i hi => by rw [imm12_bit_eq sf 0x51000000 rd rn imm12 hwf.1.1 hwf.1.2 (by omega), tb_low_zero_u32 hlow24 (by omega)]; rw [decide_eq_false (by omega : i + 5 ≠ 31), decide_eq_false (by omega : ¬(10 ≤ i + 5 ∧ i + 5 < 22)), decide_eq_true (by omega : 5 ≤ i + 5 ∧ i + 5 < 10), decide_eq_false (by omega : ¬(i + 5 < 5)), show i + 5 - 5 = i by omega]; simp)
      have himm := u32_ext_12_10 hwf.2 (fun i hi => by rw [imm12_bit_eq sf 0x51000000 rd rn imm12 hwf.1.1 hwf.1.2 (by omega), tb_low_zero_u32 hlow24 (by omega)]; rw [decide_eq_false (by omega : i + 10 ≠ 31), decide_eq_true (by omega : 10 ≤ i + 10 ∧ i + 10 < 22), decide_eq_false (by omega : ¬(5 ≤ i + 10 ∧ i + 10 < 10)), decide_eq_false (by omega : ¬(i + 10 < 5)), show i + 10 - 10 = i by omega]; simp)
      have hret := tb_ret_ne (mask := 0x7FC00000) (by rw [hm 0x7FC00000 (by decide)]; cases sf <;> decide)
      have h1 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x14000000) (by cases sf <;> decide)
      have h2 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x94000000) (by cases sf <;> decide)
      have h3 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x34000000) (by cases sf <;> decide)
      have h4 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x35000000) (by cases sf <;> decide)
      have h5 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x52800000) (by cases sf <;> decide)
      have h6 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x72800000) (by cases sf <;> decide)
      have h7 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x13000000) (by cases sf <;> decide)
      have h8 := u32_beq_false_of_mask_eq (hm 0x7FC00000 (by decide)) (target := 0x11000000) (by cases sf <;> decide)
      have h9 := u32_beq_true_of_mask_eq (hm 0x7FC00000 (by decide)) (target := 0x51000000) (by cases sf <;> decide)
      rw [encodeA64Instr, decodeA64Word]
      simp only [hret, h1, h2, h3, h4, h5, h6, h7, h8, h9, hsf, hrd, hrn, himm, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  | orrReg sf rd rn rm => exact dp_case sf 0x2A000000 rd rn rm hwf (by simp)
  | andReg sf rd rn rm => exact dp_case sf 0x0A000000 rd rn rm hwf (by simp)
  | eorReg sf rd rn rm => exact dp_case sf 0x4A000000 rd rn rm hwf (by simp)
  | addReg sf rd rn rm => exact dp_case sf 0x0B000000 rd rn rm hwf (by simp)
  | subReg sf rd rn rm => exact dp_case sf 0x4B000000 rd rn rm hwf (by simp)
  | subsReg sf rd rn rm => exact dp_case sf 0x6B000000 rd rn rm hwf (by simp)
  | addExtUxtw rd rn rm =>
      simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq] at hwf
      have hm := dp3_mask_eq false 0x8B204000 rd rn rm hwf.1.1 hwf.1.2 hwf.2
      have htb : ∀ i, i < 32 → (encodeA64Instr (.addExtUxtw rd rn rm)).toNat.testBit i =
          ((0x8B204000 : UInt32).toNat.testBit i || (decide (16 ≤ i ∧ i < 21) && rm.testBit (i - 16)) || (decide (5 ≤ i ∧ i < 10) && rn.testBit (i - 5)) || (decide (i < 5) && rd.testBit i)) :=
        fun i hi => by have := dp3_bit_eq false 0x8B204000 rd rn rm hwf.1.1 hwf.1.2 hwf.2 hi; simpa [encodeA64Instr, sfBit] using this
      have hlow14 : (0x8B204000 : UInt32).toNat % 2 ^ 14 = 0 := by decide
      have hmid : ∀ j, j < 21 → 16 ≤ j → (0x8B204000 : UInt32).toNat.testBit j = false := by decide
      have hrd := u32_ext_5_0 hwf.1.1 (fun i hi => by rw [htb i (by omega), tb_low_zero_u32 hlow14 (by omega)]; rw [decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 21)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_true hi]; simp)
      have hrn := u32_ext_5_5 hwf.1.2 (fun i hi => by rw [htb (i + 5) (by omega), tb_low_zero_u32 hlow14 (by omega)]; rw [decide_eq_false (by omega : ¬(16 ≤ i + 5 ∧ i + 5 < 21)), decide_eq_true (by omega : 5 ≤ i + 5 ∧ i + 5 < 10), decide_eq_false (by omega : ¬(i + 5 < 5)), show i + 5 - 5 = i by omega]; simp)
      have hrm := u32_ext_5_16 hwf.2 (fun i hi => by rw [htb (i + 16) (by omega), hmid (i + 16) (by omega) (by omega)]; rw [decide_eq_true (by omega : 16 ≤ i + 16 ∧ i + 16 < 21), decide_eq_false (by omega : ¬(5 ≤ i + 16 ∧ i + 16 < 10)), decide_eq_false (by omega : ¬(i + 16 < 5)), show i + 16 - 16 = i by omega]; simp)
      have hm' : ∀ m, m &&& 0x001F03FF = 0 → encodeA64Instr (.addExtUxtw rd rn rm) &&& m = (0x8B204000 : UInt32) &&& m := fun m h0 => by
        have := hm m h0; simpa [encodeA64Instr, sfBit] using this
      have hret := tb_ret_ne (mask := 0xFFE0FC00) (by rw [hm' 0xFFE0FC00 (by decide)]; decide)
      have h1 := u32_beq_false_of_mask_eq (hm' 0xFC000000 (by decide)) (target := 0x14000000) (by decide)
      have h2 := u32_beq_false_of_mask_eq (hm' 0xFC000000 (by decide)) (target := 0x94000000) (by decide)
      have h3 := u32_beq_false_of_mask_eq (hm' 0x7F000000 (by decide)) (target := 0x34000000) (by decide)
      have h4 := u32_beq_false_of_mask_eq (hm' 0x7F000000 (by decide)) (target := 0x35000000) (by decide)
      have h5 := u32_beq_false_of_mask_eq (hm' 0x7F800000 (by decide)) (target := 0x52800000) (by decide)
      have h6 := u32_beq_false_of_mask_eq (hm' 0x7F800000 (by decide)) (target := 0x72800000) (by decide)
      have h7 := u32_beq_false_of_mask_eq (hm' 0x7F800000 (by decide)) (target := 0x13000000) (by decide)
      have h8 := u32_beq_false_of_mask_eq (hm' 0x7FC00000 (by decide)) (target := 0x11000000) (by decide)
      have h9 := u32_beq_false_of_mask_eq (hm' 0x7FC00000 (by decide)) (target := 0x51000000) (by decide)
      have h10 := u32_beq_false_of_mask_eq (hm' 0x00E0FC00 (by decide)) (target := 0) (by decide)
      have h11 := u32_beq_true_of_mask_eq (hm' 0xFFE0FC00 (by decide)) (target := 0x8B204000) (by decide)
      rw [decodeA64Word]
      simp only [hret, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hrd, hrn, hrm, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  | lslv sf rd rn rm => exact vs_case sf 0x1AC02000 rd rn rm hwf (by simp)
  | lsrv sf rd rn rm => exact vs_case sf 0x1AC02400 rd rn rm hwf (by simp)
  | asrv sf rd rn rm => exact vs_case sf 0x1AC02800 rd rn rm hwf (by simp)
  | csinc sf rd rn rm cond =>
      simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq] at hwf
      have htb : ∀ i, i < 32 → (encodeA64Instr (.csinc sf rd rn rm cond)).toNat.testBit i =
          ((sf && decide (i = 31)) || (0x1A800400 : UInt32).toNat.testBit i ||
           (decide (16 ≤ i ∧ i < 21) && rm.testBit (i - 16)) || (decide (12 ≤ i ∧ i < 16) && cond.testBit (i - 12)) ||
           (decide (5 ≤ i ∧ i < 10) && rn.testBit (i - 5)) || (decide (i < 5) && rd.testBit i)) :=
        fun i hi => by simp only [encodeA64Instr, tb_or, tb_sf, tb_m_5_16 _ hi, tb_m_4_12 _ hi, tb_m_5_5 _ hi, tb_m_5, u32_nat_lt_of_lt5 hwf.1.2, u32_toNat_ofNat_lt (Nat.lt_trans hwf.2 (by decide)), u32_nat_lt_of_lt5 hwf.1.1.2, u32_nat_lt_of_lt5 hwf.1.1.1]
      have hm : ∀ m : UInt32, m &&& 0x001FF3FF = 0 → encodeA64Instr (.csinc sf rd rn rm cond) &&& m = (sfBit sf ||| 0x1A800400) &&& m :=
        fun m h0 => u32_mask_eq_sf sf (fun i hi => by
          cases hmi : m.toNat.testBit i
          · simp
          · have hz : ¬(16 ≤ i ∧ i < 21) ∧ ¬(12 ≤ i ∧ i < 16) ∧ ¬(5 ≤ i ∧ i < 10) ∧ ¬(i < 5) :=
              ⟨fun h => tb_mask_const_true_of_and_zero h0 hmi (tb_001FF3FF_true (Or.inl h)),
               fun h => tb_mask_const_true_of_and_zero h0 hmi (tb_001FF3FF_true (Or.inr (Or.inl h))),
               fun h => tb_mask_const_true_of_and_zero h0 hmi (tb_001FF3FF_true (Or.inr (Or.inr (Or.inl h)))),
               fun h => tb_mask_const_true_of_and_zero h0 hmi (tb_001FF3FF_true (Or.inr (Or.inr (Or.inr h))))⟩
            rw [htb i hi, tb_or, tb_sf]; simp [hz])
      have hlow10 : (0x1A800400 : UInt32).toNat % 2 ^ 10 = 0 := by decide
      have hmid21 : ∀ j, j < 21 → 12 ≤ j → (0x1A800400 : UInt32).toNat.testBit j = false := by decide
      have hsf := u32_sf_bit_eq sf (by rw [htb 31 (by omega), show (0x1A800400 : UInt32).toNat.testBit 31 = false by decide]; simp)
      have hrd := u32_ext_5_0 hwf.1.1.1 (fun i hi => by rw [htb i (by omega), tb_low_zero_u32 hlow10 (by omega)]; rw [decide_eq_false (by omega : i ≠ 31), decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 21)), decide_eq_false (by omega : ¬(12 ≤ i ∧ i < 16)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_true hi]; simp)
      have hrn := u32_ext_5_5 hwf.1.1.2 (fun i hi => by rw [htb (i + 5) (by omega), tb_low_zero_u32 hlow10 (by omega)]; rw [decide_eq_false (by omega : i + 5 ≠ 31), decide_eq_false (by omega : ¬(16 ≤ i + 5 ∧ i + 5 < 21)), decide_eq_false (by omega : ¬(12 ≤ i + 5 ∧ i + 5 < 16)), decide_eq_true (by omega : 5 ≤ i + 5 ∧ i + 5 < 10), decide_eq_false (by omega : ¬(i + 5 < 5)), show i + 5 - 5 = i by omega]; simp)
      have hrm := u32_ext_5_16 hwf.1.2 (fun i hi => by rw [htb (i + 16) (by omega), hmid21 (i + 16) (by omega) (by omega)]; rw [decide_eq_false (by omega : i + 16 ≠ 31), decide_eq_true (by omega : 16 ≤ i + 16 ∧ i + 16 < 21), decide_eq_false (by omega : ¬(12 ≤ i + 16 ∧ i + 16 < 16)), decide_eq_false (by omega : ¬(5 ≤ i + 16 ∧ i + 16 < 10)), decide_eq_false (by omega : ¬(i + 16 < 5)), show i + 16 - 16 = i by omega]; simp)
      have hcond := u32_ext_4_12 hwf.2 (fun i hi => by rw [htb (i + 12) (by omega), hmid21 (i + 12) (by omega) (by omega)]; rw [decide_eq_false (by omega : i + 12 ≠ 31), decide_eq_false (by omega : ¬(16 ≤ i + 12 ∧ i + 12 < 21)), decide_eq_true (by omega : 12 ≤ i + 12 ∧ i + 12 < 16), decide_eq_false (by omega : ¬(5 ≤ i + 12 ∧ i + 12 < 10)), decide_eq_false (by omega : ¬(i + 12 < 5)), show i + 12 - 12 = i by omega]; simp)
      have hret := tb_ret_ne (mask := 0x7FE00C00) (by rw [hm 0x7FE00C00 (by decide)]; cases sf <;> decide)
      have h1 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x14000000) (by cases sf <;> decide)
      have h2 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x94000000) (by cases sf <;> decide)
      have h3 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x34000000) (by cases sf <;> decide)
      have h4 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x35000000) (by cases sf <;> decide)
      have h5 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x52800000) (by cases sf <;> decide)
      have h6 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x72800000) (by cases sf <;> decide)
      have h7 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x13000000) (by cases sf <;> decide)
      have h8 := u32_beq_false_of_mask_eq (hm 0x7FC00000 (by decide)) (target := 0x11000000) (by cases sf <;> decide)
      have h9 := u32_beq_false_of_mask_eq (hm 0x7FC00000 (by decide)) (target := 0x51000000) (by cases sf <;> decide)
      have h10 := u32_beq_false_of_submask (sm := 0x00E00000) (m := 0x00E0FC00) (target := 0) (by decide) (by rw [hm 0x00E00000 (by decide)]; cases sf <;> decide)
      have h11 := u32_beq_false_of_submask (sm := 0x7FE00000) (m := 0xFFE0FC00) (target := 0x8B204000) (by decide) (by rw [hm 0x7FE00000 (by decide)]; cases sf <;> decide)
      have h12 := u32_beq_false_of_mask_eq (hm 0x7FE00000 (by decide)) (target := 0x1AC00000) (by cases sf <;> decide)
      have h13 := u32_beq_true_of_mask_eq (hm 0x7FE00C00 (by decide)) (target := 0x1A800400) (by cases sf <;> decide)
      rw [decodeA64Word]
      simp only [hret, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hsf, hrd, hrn, hrm, hcond, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  | strb rt rn => exact ls0_case 0x39000000 rt rn hwf (by simp)
  | ldrb rt rn => exact ls0_case 0x39400000 rt rn hwf (by simp)
  | ldrsbX rt rn => exact ls0_case 0x39800000 rt rn hwf (by simp)
  | ldrsbW rt rn => exact ls0_case 0x39C00000 rt rn hwf (by simp)
  | strh rt rn => exact ls0_case 0x79000000 rt rn hwf (by simp)
  | ldrh rt rn => exact ls0_case 0x79400000 rt rn hwf (by simp)
  | ldrshX rt rn => exact ls0_case 0x79800000 rt rn hwf (by simp)
  | ldrshW rt rn => exact ls0_case 0x79C00000 rt rn hwf (by simp)
  | strW rt rn => exact ls0_case 0xB9000000 rt rn hwf (by simp)
  | ldrW rt rn => exact ls0_case 0xB9400000 rt rn hwf (by simp)
  | ldrswX rt rn => exact ls0_case 0xB9800000 rt rn hwf (by simp)
  | strXImm rt rn imm12 => exact lsx_case 0xF9000000 rt rn imm12 hwf (by simp)
  | ldrXImm rt rn imm12 => exact lsx_case 0xF9400000 rt rn imm12 hwf (by simp)
where
  dp_case (sf : Bool) (op : UInt32) (rd rn rm : Reg)
      (hwf : (decide (rd < 32) && decide (rn < 32) && decide (rm < 32)) = true)
      (hop : op = 0x2A000000 ∨ op = 0x0A000000 ∨ op = 0x4A000000 ∨ op = 0x0B000000 ∨ op = 0x4B000000 ∨ op = 0x6B000000) :
      decodeA64Word (sfBit sf ||| op ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)) =
      some (if op == 0x2A000000 then .orrReg sf rd rn rm else if op == 0x0A000000 then .andReg sf rd rn rm
            else if op == 0x4A000000 then .eorReg sf rd rn rm else if op == 0x0B000000 then .addReg sf rd rn rm
            else if op == 0x4B000000 then .subReg sf rd rn rm else .subsReg sf rd rn rm) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hm := dp3_mask_eq sf op rd rn rm hwf.1.1 hwf.1.2 hwf.2
    have htb : ∀ i, i < 32 → (sfBit sf ||| op ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)).toNat.testBit i =
        ((sf && decide (i = 31)) || op.toNat.testBit i || (decide (16 ≤ i ∧ i < 21) && rm.testBit (i - 16)) || (decide (5 ≤ i ∧ i < 10) && rn.testBit (i - 5)) || (decide (i < 5) && rd.testBit i)) :=
      fun i hi => dp3_bit_eq sf op rd rn rm hwf.1.1 hwf.1.2 hwf.2 hi
    have h31 : op.toNat.testBit 31 = false := by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hlow : op.toNat % 2 ^ 24 = 0 := by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hsf := u32_sf_bit_eq sf (by rw [htb 31 (by omega), h31]; simp)
    have hrd := u32_ext_5_0 hwf.1.1 (fun i hi => by rw [htb i (by omega), tb_low_zero_u32 hlow (by omega)]; simp [show i ≠ 31 by omega, show ¬(16 ≤ i ∧ i < 21) by omega, show ¬(5 ≤ i ∧ i < 10) by omega, hi])
    have hrd := u32_ext_5_0 hwf.1.1 (fun i hi => by rw [htb i (by omega), tb_low_zero_u32 hlow (by omega)]; rw [decide_eq_false (by omega : i ≠ 31), decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 21)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_true hi]; simp)
    have hrn := u32_ext_5_5 hwf.1.2 (fun i hi => by rw [htb (i + 5) (by omega), tb_low_zero_u32 hlow (by omega)]; rw [decide_eq_false (by omega : i + 5 ≠ 31), decide_eq_false (by omega : ¬(16 ≤ i + 5 ∧ i + 5 < 21)), decide_eq_true (by omega : 5 ≤ i + 5 ∧ i + 5 < 10), decide_eq_false (by omega : ¬(i + 5 < 5)), show i + 5 - 5 = i by omega]; simp)
    have hrm := u32_ext_5_16 hwf.2 (fun i hi => by rw [htb (i + 16) (by omega), tb_low_zero_u32 hlow (by omega)]; rw [decide_eq_false (by omega : i + 16 ≠ 31), decide_eq_true (by omega : 16 ≤ i + 16 ∧ i + 16 < 21), decide_eq_false (by omega : ¬(5 ≤ i + 16 ∧ i + 16 < 10)), decide_eq_false (by omega : ¬(i + 16 < 5)), show i + 16 - 16 = i by omega]; simp)
    have hret := tb_ret_ne (mask := 0x7F000000) (by rw [hm 0x7F000000 (by decide)]; rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sf <;> decide)
    have h1 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x14000000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sf <;> decide)
    have h2 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x94000000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sf <;> decide)
    have h3 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x34000000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sf <;> decide)
    have h4 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x35000000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sf <;> decide)
    have h5 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x52800000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sf <;> decide)
    have h6 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x72800000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sf <;> decide)
    have h7 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x13000000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sf <;> decide)
    have h8 := u32_beq_false_of_mask_eq (hm 0x7FC00000 (by decide)) (target := 0x11000000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sf <;> decide)
    have h9 := u32_beq_false_of_mask_eq (hm 0x7FC00000 (by decide)) (target := 0x51000000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sf <;> decide)
    have h10 := u32_beq_true_of_mask_eq (hm 0x00E0FC00 (by decide)) (target := 0) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sf <;> decide)
    have hcb : (sfBit sf ||| op ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)) &&& 0x7F000000 = op := by
      rw [hm 0x7F000000 (by decide)]; rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> cases sf <;> decide
    rw [decodeA64Word]
    simp only [hret, h1, h2, h5, h6, h7, h8, h9, h10, hcb, hsf, hrd, hrn, hrm, Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  vs_case (sf : Bool) (opc : UInt32) (rd rn rm : Reg)
      (hwf : (decide (rd < 32) && decide (rn < 32) && decide (rm < 32)) = true)
      (hopc : opc = 0x1AC02000 ∨ opc = 0x1AC02400 ∨ opc = 0x1AC02800) :
      decodeA64Word (sfBit sf ||| opc ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)) =
      some (if opc == 0x1AC02000 then .lslv sf rd rn rm else if opc == 0x1AC02400 then .lsrv sf rd rn rm else .asrv sf rd rn rm) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hm := dp3_mask_eq sf opc rd rn rm hwf.1.1 hwf.1.2 hwf.2
    have htb : ∀ i, i < 32 → (sfBit sf ||| opc ||| ((UInt32.ofNat rm &&& 0x1F) <<< 16) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rd &&& 0x1F)).toNat.testBit i =
        ((sf && decide (i = 31)) || opc.toNat.testBit i || (decide (16 ≤ i ∧ i < 21) && rm.testBit (i - 16)) || (decide (5 ≤ i ∧ i < 10) && rn.testBit (i - 5)) || (decide (i < 5) && rd.testBit i)) :=
      fun i hi => dp3_bit_eq sf opc rd rn rm hwf.1.1 hwf.1.2 hwf.2 hi
    have h31 : opc.toNat.testBit 31 = false := by rcases hopc with rfl | rfl | rfl <;> decide
    have hlow10 : opc.toNat % 2 ^ 10 = 0 := by rcases hopc with rfl | rfl | rfl <;> decide
    have hmid : ∀ j, j < 21 → 16 ≤ j → opc.toNat.testBit j = false := by
      rcases hopc with rfl | rfl | rfl <;> decide
    have hsf := u32_sf_bit_eq sf (by rw [htb 31 (by omega), h31]; simp)
    have hrd := u32_ext_5_0 hwf.1.1 (fun i hi => by rw [htb i (by omega), tb_low_zero_u32 hlow10 (by omega)]; rw [decide_eq_false (by omega : i ≠ 31), decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 21)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_true hi]; simp)
    have hrn := u32_ext_5_5 hwf.1.2 (fun i hi => by rw [htb (i + 5) (by omega), tb_low_zero_u32 hlow10 (by omega)]; rw [decide_eq_false (by omega : i + 5 ≠ 31), decide_eq_false (by omega : ¬(16 ≤ i + 5 ∧ i + 5 < 21)), decide_eq_true (by omega : 5 ≤ i + 5 ∧ i + 5 < 10), decide_eq_false (by omega : ¬(i + 5 < 5)), show i + 5 - 5 = i by omega]; simp)
    have hrm := u32_ext_5_16 hwf.2 (fun i hi => by rw [htb (i + 16) (by omega), hmid (i + 16) (by omega) (by omega)]; rw [decide_eq_false (by omega : i + 16 ≠ 31), decide_eq_true (by omega : 16 ≤ i + 16 ∧ i + 16 < 21), decide_eq_false (by omega : ¬(5 ≤ i + 16 ∧ i + 16 < 10)), decide_eq_false (by omega : ¬(i + 16 < 5)), show i + 16 - 16 = i by omega]; simp)
    have hopcV := u32_ext_6_10_u32 (x := (opc >>> 10) &&& 0x3F) (u32_and_mask_lt _ 6 (by decide)) (fun i hi => by
      rw [htb (i + 10) (by omega), tb_m_6, tb_shr opc 10 (by decide), show (10 : UInt32).toNat = 10 from rfl]
      rw [decide_eq_false (by omega : i + 10 ≠ 31), decide_eq_false (by omega : ¬(16 ≤ i + 10 ∧ i + 10 < 21)),
          decide_eq_false (by omega : ¬(5 ≤ i + 10 ∧ i + 10 < 10)), decide_eq_false (by omega : ¬(i + 10 < 5)), decide_eq_true hi]; simp)
    have hret := tb_ret_ne (mask := 0x7FE00000) (by rw [hm 0x7FE00000 (by decide)]; rcases hopc with rfl | rfl | rfl <;> cases sf <;> decide)
    have h1 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x14000000) (by rcases hopc with rfl | rfl | rfl <;> cases sf <;> decide)
    have h2 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x94000000) (by rcases hopc with rfl | rfl | rfl <;> cases sf <;> decide)
    have h3 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x34000000) (by rcases hopc with rfl | rfl | rfl <;> cases sf <;> decide)
    have h4 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x35000000) (by rcases hopc with rfl | rfl | rfl <;> cases sf <;> decide)
    have h5 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x52800000) (by rcases hopc with rfl | rfl | rfl <;> cases sf <;> decide)
    have h6 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x72800000) (by rcases hopc with rfl | rfl | rfl <;> cases sf <;> decide)
    have h7 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x13000000) (by rcases hopc with rfl | rfl | rfl <;> cases sf <;> decide)
    have h8 := u32_beq_false_of_mask_eq (hm 0x7FC00000 (by decide)) (target := 0x11000000) (by rcases hopc with rfl | rfl | rfl <;> cases sf <;> decide)
    have h9 := u32_beq_false_of_mask_eq (hm 0x7FC00000 (by decide)) (target := 0x51000000) (by rcases hopc with rfl | rfl | rfl <;> cases sf <;> decide)
    have h10 := u32_beq_false_of_mask_eq (hm 0x00E0FC00 (by decide)) (target := 0) (by rcases hopc with rfl | rfl | rfl <;> cases sf <;> decide)
    have h11 := u32_beq_false_of_mask_eq (hm 0xFFE0FC00 (by decide)) (target := 0x8B204000) (by rcases hopc with rfl | rfl | rfl <;> cases sf <;> decide)
    have h12 := u32_beq_true_of_mask_eq (hm 0x7FE00000 (by decide)) (target := 0x1AC00000) (by rcases hopc with rfl | rfl | rfl <;> cases sf <;> decide)
    rw [decodeA64Word]
    simp only [hret, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hsf, hrd, hrn, hrm, hopcV, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rcases hopc with rfl | rfl | rfl <;> simp
  ls0_case (op : UInt32) (rt rn : Reg) (hwf : (decide (rt < 32) && decide (rn < 32)) = true)
      (hop : op = 0x39000000 ∨ op = 0x39400000 ∨ op = 0x39800000 ∨ op = 0x39C00000 ∨
             op = 0x79000000 ∨ op = 0x79400000 ∨ op = 0x79800000 ∨ op = 0x79C00000 ∨
             op = 0xB9000000 ∨ op = 0xB9400000 ∨ op = 0xB9800000) :
      decodeA64Word (op ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) =
      some (if op == 0x39000000 then .strb rt rn else if op == 0x39400000 then .ldrb rt rn
            else if op == 0x39800000 then .ldrsbX rt rn else if op == 0x39C00000 then .ldrsbW rt rn
            else if op == 0x79000000 then .strh rt rn else if op == 0x79400000 then .ldrh rt rn
            else if op == 0x79800000 then .ldrshX rt rn else if op == 0x79C00000 then .ldrshW rt rn
            else if op == 0xB9000000 then .strW rt rn else if op == 0xB9400000 then .ldrW rt rn
            else .ldrswX rt rn) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    have htb : ∀ i, i < 32 → (op ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)).toNat.testBit i =
        (op.toNat.testBit i || (decide (5 ≤ i ∧ i < 10) && rn.testBit (i - 5)) || (decide (i < 5) && rt.testBit i)) :=
      fun i hi => by simp only [tb_or, tb_m_5_5 _ hi, tb_m_5, u32_nat_lt_of_lt5 hwf.2, u32_nat_lt_of_lt5 hwf.1]
    have hm : ∀ m : UInt32, m &&& 0x003FFFFF = 0 → (op ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& m = op &&& m :=
      fun m h0 => u32_mask_eq (fun i hi => by
        cases hmi : m.toNat.testBit i
        · rw [tb_and, hmi]; simp
        · have hlt22 : ¬(i < 22) := fun h => tb_mask_const_true_of_and_zero h0 hmi (tb_003FFFFF_true h)
          rw [htb i hi, tb_and, hmi, decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5))]
          simp)
    have hlow22 : op.toNat % 2 ^ 22 = 0 := by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hrt := u32_ext_5_0 hwf.1 (fun i hi => by rw [htb i (by omega), tb_low_zero_u32 hlow22 (by omega)]; rw [decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_true hi]; simp)
    have hrn := u32_ext_5_5 hwf.2 (fun i hi => by rw [htb (i + 5) (by omega), tb_low_zero_u32 hlow22 (by omega)]; rw [decide_eq_true (by omega : 5 ≤ i + 5 ∧ i + 5 < 10), decide_eq_false (by omega : ¬(i + 5 < 5)), show i + 5 - 5 = i by omega]; simp)
    have himm0 := u32_ext_12_10 (x := 0) (by decide) (fun i hi => by rw [htb (i + 10) (by omega), tb_low_zero_u32 hlow22 (by omega)]; rw [decide_eq_false (by omega : ¬(5 ≤ i + 10 ∧ i + 10 < 10)), decide_eq_false (by omega : ¬(i + 10 < 5))]; simp)
    have hret := tb_ret_ne (mask := 0x3F000000) (by rw [hm 0x3F000000 (by decide)]; rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have h1 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x14000000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have h2 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x94000000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have h3 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x34000000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have h4 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x35000000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have h5 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x52800000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have h6 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x72800000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have h7 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x13000000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have h8 := u32_beq_false_of_mask_eq (hm 0x7FC00000 (by decide)) (target := 0x11000000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have h9 := u32_beq_false_of_mask_eq (hm 0x7FC00000 (by decide)) (target := 0x51000000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hcb : ((op ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0x7F000000 == 0x2A000000 ||
                (op ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0x7F000000 == 0x0A000000 ||
                (op ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0x7F000000 == 0x4A000000 ||
                (op ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0x7F000000 == 0x0B000000 ||
                (op ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0x7F000000 == 0x4B000000 ||
                (op ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0x7F000000 == 0x6B000000) = false := by
      rw [hm 0x7F000000 (by decide)]; rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h10 := u32_beq_false_of_submask (sm := 0x7FC00000) (m := 0xFFE0FC00) (target := 0x8B204000) (by decide) (by rw [hm 0x7FC00000 (by decide)]; rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have h11 := u32_beq_false_of_submask (sm := 0x7FC00000) (m := 0x7FE00000) (target := 0x1AC00000) (by decide) (by rw [hm 0x7FC00000 (by decide)]; rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have h12 := u32_beq_false_of_submask (sm := 0x7FC00000) (m := 0x7FE00C00) (target := 0x1A800400) (by decide) (by rw [hm 0x7FC00000 (by decide)]; rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have h13 := u32_beq_true_of_mask_eq (hm 0x3F000000 (by decide)) (target := 0x39000000) (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hso : (op ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0xFFC00000 = op := by
      rw [hm 0xFFC00000 (by decide)]; rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [decodeA64Word]
    simp only [hret, h1, h2, h3, h4, h5, h6, h7, h8, h9, hcb, h10, h11, h12, h13, hso, hrt, hrn, himm0, Bool.and_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  lsx_case (op : UInt32) (rt rn : Reg) (imm12 : UInt16)
      (hwf : (decide (rt < 32) && decide (rn < 32) && decide (imm12.toNat < 4096)) = true)
      (hop : op = 0xF9000000 ∨ op = 0xF9400000) :
      decodeA64Word (op ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) =
      some (if op == 0xF9000000 then .strXImm rt rn imm12 else .ldrXImm rt rn imm12) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hm : ∀ m : UInt32, m &&& 0x003FFFFF = 0 → (op ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& m = op &&& m :=
      fun m h0 => by have := imm12_mask_eq false op rt rn imm12 hwf.1.1 hwf.1.2 m h0; simpa [sfBit] using this
    have htb : ∀ i, i < 32 → (op ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)).toNat.testBit i =
        (op.toNat.testBit i || (decide (10 ≤ i ∧ i < 22) && imm12.toNat.testBit (i - 10)) || (decide (5 ≤ i ∧ i < 10) && rn.testBit (i - 5)) || (decide (i < 5) && rt.testBit i)) :=
      fun i hi => by have := imm12_bit_eq false op rt rn imm12 hwf.1.1 hwf.1.2 hi; simpa [sfBit] using this
    have hlow22 : op.toNat % 2 ^ 22 = 0 := by rcases hop with rfl | rfl <;> decide
    have hrt := u32_ext_5_0 hwf.1.1 (fun i hi => by rw [htb i (by omega), tb_low_zero_u32 hlow22 (by omega)]; rw [decide_eq_false (by omega : ¬(10 ≤ i ∧ i < 22)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_true hi]; simp)
    have hrn := u32_ext_5_5 hwf.1.2 (fun i hi => by rw [htb (i + 5) (by omega), tb_low_zero_u32 hlow22 (by omega)]; rw [decide_eq_false (by omega : ¬(10 ≤ i + 5 ∧ i + 5 < 22)), decide_eq_true (by omega : 5 ≤ i + 5 ∧ i + 5 < 10), decide_eq_false (by omega : ¬(i + 5 < 5)), show i + 5 - 5 = i by omega]; simp)
    have himm := u32_ext_12_10 hwf.2 (fun i hi => by rw [htb (i + 10) (by omega), tb_low_zero_u32 hlow22 (by omega)]; rw [decide_eq_true (by omega : 10 ≤ i + 10 ∧ i + 10 < 22), decide_eq_false (by omega : ¬(5 ≤ i + 10 ∧ i + 10 < 10)), decide_eq_false (by omega : ¬(i + 10 < 5)), show i + 10 - 10 = i by omega]; simp)
    have hret := tb_ret_ne (mask := 0x3F000000) (by rw [hm 0x3F000000 (by decide)]; rcases hop with rfl | rfl <;> decide)
    have h1 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x14000000) (by rcases hop with rfl | rfl <;> decide)
    have h2 := u32_beq_false_of_mask_eq (hm 0xFC000000 (by decide)) (target := 0x94000000) (by rcases hop with rfl | rfl <;> decide)
    have h3 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x34000000) (by rcases hop with rfl | rfl <;> decide)
    have h4 := u32_beq_false_of_mask_eq (hm 0x7F000000 (by decide)) (target := 0x35000000) (by rcases hop with rfl | rfl <;> decide)
    have h5 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x52800000) (by rcases hop with rfl | rfl <;> decide)
    have h6 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x72800000) (by rcases hop with rfl | rfl <;> decide)
    have h7 := u32_beq_false_of_mask_eq (hm 0x7F800000 (by decide)) (target := 0x13000000) (by rcases hop with rfl | rfl <;> decide)
    have h8 := u32_beq_false_of_mask_eq (hm 0x7FC00000 (by decide)) (target := 0x11000000) (by rcases hop with rfl | rfl <;> decide)
    have h9 := u32_beq_false_of_mask_eq (hm 0x7FC00000 (by decide)) (target := 0x51000000) (by rcases hop with rfl | rfl <;> decide)
    have hcb : ((op ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0x7F000000 == 0x2A000000 ||
                (op ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0x7F000000 == 0x0A000000 ||
                (op ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0x7F000000 == 0x4A000000 ||
                (op ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0x7F000000 == 0x0B000000 ||
                (op ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0x7F000000 == 0x4B000000 ||
                (op ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0x7F000000 == 0x6B000000) = false := by
      rw [hm 0x7F000000 (by decide)]; rcases hop with rfl | rfl <;> decide
    have h10 := u32_beq_false_of_submask (sm := 0x7FC00000) (m := 0xFFE0FC00) (target := 0x8B204000) (by decide) (by rw [hm 0x7FC00000 (by decide)]; rcases hop with rfl | rfl <;> decide)
    have h11 := u32_beq_false_of_submask (sm := 0x7FC00000) (m := 0x7FE00000) (target := 0x1AC00000) (by decide) (by rw [hm 0x7FC00000 (by decide)]; rcases hop with rfl | rfl <;> decide)
    have h12 := u32_beq_false_of_submask (sm := 0x7FC00000) (m := 0x7FE00C00) (target := 0x1A800400) (by decide) (by rw [hm 0x7FC00000 (by decide)]; rcases hop with rfl | rfl <;> decide)
    have h13 := u32_beq_true_of_mask_eq (hm 0x3F000000 (by decide)) (target := 0x39000000) (by rcases hop with rfl | rfl <;> decide)
    have hso : (op ||| ((imm12.toUInt32 &&& 0xFFF) <<< 10) ||| ((UInt32.ofNat rn &&& 0x1F) <<< 5) ||| (UInt32.ofNat rt &&& 0x1F)) &&& 0xFFC00000 = op := by
      rw [hm 0xFFC00000 (by decide)]; rcases hop with rfl | rfl <;> decide
    rw [decodeA64Word]
    simp only [hret, h1, h2, h3, h4, h5, h6, h7, h8, h9, hcb, h10, h11, h12, h13, hso, hrt, hrn, himm, Bool.and_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rcases hop with rfl | rfl <;> simp

/-! ## 5. Byte-Sequence Round-Trip & Decode Well-Formedness -/

theorem decodeA64BytesAux_encodeA64Bytes (instrs : List A64Instr)
    (hwf : ∀ i (hi : i < instrs.length), wfA64Instr instrs[i] = true) :
    decodeA64BytesAux (encodeA64Bytes instrs) = some instrs := by
  induction instrs with
  | nil => rfl
  | cons ins rest ih =>
      have h0 : wfA64Instr ins = true := hwf 0 (Nat.zero_lt_succ _)
      have hrest : ∀ i (hi : i < rest.length), wfA64Instr rest[i] = true :=
        fun i hi => hwf (i + 1) (Nat.succ_lt_succ hi)
      simp only [encodeA64Bytes, wordToBytes4LE, List.cons_append, List.nil_append,
        decodeA64BytesAux, bytes4ToWordLE_wordToBytes4LE,
        decodeA64Word_encodeA64Instr ins h0, ih hrest]

theorem decodeA64Bytes_encodeA64Bytes (instrs : List A64Instr)
    (hne : instrs ≠ [])
    (hwf : ∀ i (hi : i < instrs.length), wfA64Instr instrs[i] = true) :
    decodeA64Bytes (encodeA64Bytes instrs) = some instrs := by
  cases instrs with
  | nil => exact absurd rfl hne
  | cons ins rest =>
      simp only [decodeA64Bytes, encodeA64Bytes, wordToBytes4LE, List.cons_append, List.nil_append,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact decodeA64BytesAux_encodeA64Bytes (ins :: rest) hwf

private theorem u32_ofNat_and_5 (x : UInt32) : UInt32.ofNat (x &&& (0x1F : UInt32)).toNat &&& (0x1F : UInt32) = x &&& (0x1F : UInt32) := by
  have hlt : (x &&& (0x1F : UInt32)).toNat < 32 := u32_and_mask_lt x 5 (by decide)
  rw [u32_eq_of_toNat_eq (u32_toNat_ofNat_lt (Nat.lt_trans hlt (by decide)))]
  exact u32_and_mask_idemp _ 5 (by decide) hlt

private theorem u32_ofNat_and_6 (x : UInt32) : UInt32.ofNat (x &&& (0x3F : UInt32)).toNat &&& (0x3F : UInt32) = x &&& (0x3F : UInt32) := by
  have hlt : (x &&& (0x3F : UInt32)).toNat < 64 := u32_and_mask_lt x 6 (by decide)
  rw [u32_eq_of_toNat_eq (u32_toNat_ofNat_lt (Nat.lt_trans hlt (by decide)))]
  exact u32_and_mask_idemp _ 6 (by decide) hlt

private theorem u32_ofNat_and_4 (x : UInt32) : UInt32.ofNat (x &&& (0xF : UInt32)).toNat &&& (0xF : UInt32) = x &&& (0xF : UInt32) := by
  have hlt : (x &&& (0xF : UInt32)).toNat < 16 := u32_and_mask_lt x 4 (by decide)
  rw [u32_eq_of_toNat_eq (u32_toNat_ofNat_lt (Nat.lt_trans hlt (by decide)))]
  exact u32_and_mask_idemp _ 4 (by decide) hlt

private theorem u32_ofNat_and_2 (x : UInt32) : UInt32.ofNat (x &&& (0x3 : UInt32)).toNat &&& (0x3 : UInt32) = x &&& (0x3 : UInt32) := by
  have hlt : (x &&& (0x3 : UInt32)).toNat < 4 := u32_and_mask_lt x 2 (by decide)
  rw [u32_eq_of_toNat_eq (u32_toNat_ofNat_lt (Nat.lt_trans hlt (by decide)))]
  exact u32_and_mask_idemp _ 2 (by decide) hlt

private theorem u32_u16_round_12 (x : UInt32) : (x &&& (0xFFF : UInt32)).toUInt16.toUInt32 &&& (0xFFF : UInt32) = x &&& (0xFFF : UInt32) := by
  have hlt : (x &&& (0xFFF : UInt32)).toNat < 4096 := u32_and_mask_lt x 12 (by decide)
  apply u32_eq_of_toNat_eq
  rw [show ((x &&& (0xFFF : UInt32)).toUInt16.toUInt32) = x &&& (0xFFF : UInt32) from
        u32_eq_of_toNat_eq (by rw [u16_toUInt32_toNat, u32_toUInt16_of_lt _ (Nat.lt_trans hlt (by decide))])]
  exact congrArg UInt32.toNat (u32_and_mask_idemp _ 12 (by decide) hlt)

private theorem u32_u16_round_16 (x : UInt32) : (x &&& (0xFFFF : UInt32)).toUInt16.toUInt32 = x &&& (0xFFFF : UInt32) := by
  have hlt : (x &&& (0xFFFF : UInt32)).toNat < 65536 := u32_and_mask_lt x 16 (by decide)
  exact u32_eq_of_toNat_eq (by rw [u16_toUInt32_toNat, u32_toUInt16_of_lt _ hlt])

private theorem u32_sfBit_inv (w : UInt32) : sfBit (w &&& 0x80000000 != 0) = w &&& 0x80000000 := by
  apply u32_eq_of_testBit; intro i _; rw [tb_sf, tb_and]
  have hm : ∀ j, (0x80000000 : UInt32).toNat.testBit j = decide (j = 31) := fun j => by
    change (2147483648 : Nat).testBit j = decide (j = 31); rw [show (2147483648 : Nat) = 2 ^ 31 by decide, Nat.testBit_two_pow]; simp [eq_comm]
  rw [hm i]
  by_cases hi : i = 31
  · subst hi; simp only [decide_true, Bool.and_true]
    cases hb : w.toNat.testBit 31
    · have hz : w &&& (0x80000000 : UInt32) = 0 := u32_eq_of_testBit (fun j _ => by rw [tb_and, hm j]; by_cases hj : j = 31 <;> simp_all)
      simp [hz]
    · have hne : w &&& (0x80000000 : UInt32) ≠ 0 := fun heq => by
        have := congrArg (fun x => x.toNat.testBit 31) heq; rw [tb_and, hb, hm 31] at this; simp at this
      simp [hne]
  · simp [hi]

private theorem decodeA64Word_some_aux2 (w : UInt32) (ins : A64Instr)
    (h : (let sf := (w &&& 0x80000000) != 0
          let rd := (w &&& 0x1F).toNat
          let rn := ((w >>> 5) &&& 0x1F).toNat
          let rm := ((w >>> 16) &&& 0x1F).toNat
          let mwOp := w &&& 0x7F800000
          if mwOp == 0x52800000 || mwOp == 0x72800000 then
            let hw := ((w >>> 21) &&& 0x3).toNat
            if !sf && hw >= 2 then none
            else
              let imm16 := ((w >>> 5) &&& 0xFFFF).toUInt16
              if mwOp == 0x52800000 then some (.movz sf rd imm16 hw) else some (.movk sf rd imm16 hw)
          else if mwOp == 0x13000000 then
            let immr := ((w >>> 16) &&& 0x3F).toNat
            let imms := ((w >>> 10) &&& 0x3F).toNat
            if (((w >>> 31) &&& (1 : UInt32)) == ((w >>> 22) &&& (1 : UInt32))) && sbfmValid sf immr imms then
              some (.sbfm sf rd rn immr imms)
            else none
          else
            let cbOp := w &&& 0x7F000000
            let aiOp := w &&& 0x7FC00000
            if aiOp == 0x11000000 then some (.addImm sf rd rn ((w >>> 10) &&& 0xFFF).toUInt16)
            else if aiOp == 0x51000000 then some (.subImm sf rd rn ((w >>> 10) &&& 0xFFF).toUInt16)
            else if (w &&& 0x00E0FC00) == 0 && (cbOp == 0x2A000000 || cbOp == 0x0A000000 ||
                cbOp == 0x4A000000 || cbOp == 0x0B000000 || cbOp == 0x4B000000 || cbOp == 0x6B000000) then
              if cbOp == 0x2A000000 then some (.orrReg sf rd rn rm)
              else if cbOp == 0x0A000000 then some (.andReg sf rd rn rm)
              else if cbOp == 0x4A000000 then some (.eorReg sf rd rn rm)
              else if cbOp == 0x0B000000 then some (.addReg sf rd rn rm)
              else if cbOp == 0x4B000000 then some (.subReg sf rd rn rm)
              else some (.subsReg sf rd rn rm)
            else if (w &&& 0xFFE0FC00) == 0x8B204000 then some (.addExtUxtw rd rn rm)
            else if (w &&& 0x7FE00000) == 0x1AC00000 then
              let opc := (w >>> 10) &&& 0x3F
              if opc == 0x08 then some (.lslv sf rd rn rm)
              else if opc == 0x09 then some (.lsrv sf rd rn rm)
              else if opc == 0x0A then some (.asrv sf rd rn rm)
              else none
            else if (w &&& 0x7FE00C00) == 0x1A800400 then some (.csinc sf rd rn rm ((w >>> 12) &&& 0xF).toNat)
            else if (w &&& 0x3F000000) == 0x39000000 then
              let sizeOpc := w &&& 0xFFC00000
              let imm12 := ((w >>> 10) &&& 0xFFF).toUInt16
              if sizeOpc == 0xF9000000 then some (.strXImm rd rn imm12)
              else if sizeOpc == 0xF9400000 then some (.ldrXImm rd rn imm12)
              else if imm12 != 0 then none
              else if sizeOpc == 0x39000000 then some (.strb rd rn)
              else if sizeOpc == 0x39400000 then some (.ldrb rd rn)
              else if sizeOpc == 0x39800000 then some (.ldrsbX rd rn)
              else if sizeOpc == 0x39C00000 then some (.ldrsbW rd rn)
              else if sizeOpc == 0x79000000 then some (.strh rd rn)
              else if sizeOpc == 0x79400000 then some (.ldrh rd rn)
              else if sizeOpc == 0x79800000 then some (.ldrshX rd rn)
              else if sizeOpc == 0x79C00000 then some (.ldrshW rd rn)
              else if sizeOpc == 0xB9000000 then some (.strW rd rn)
              else if sizeOpc == 0xB9400000 then some (.ldrW rd rn)
              else if sizeOpc == 0xB9800000 then some (.ldrswX rd rn)
              else none
            else none) = some ins) :
    wfA64Instr ins = true ∧ encodeA64Instr ins = w := by
  have hreg : ∀ x : UInt32, (x &&& (0x1F : UInt32)).toNat < 32 := fun x => u32_and_mask_lt x 5 (by decide)
  have hrec_dp : ∀ op : UInt32, (w &&& (0x00E0FC00 : UInt32)) = 0 → (w &&& (0x7F000000 : UInt32)) = op →
      (w &&& (0x80000000 : UInt32)) ||| op ||| (((w >>> 16) &&& (0x1F : UInt32)) <<< 16) ||| (((w >>> 5) &&& (0x1F : UInt32)) <<< 5) ||| (w &&& (0x1F : UInt32)) = w := by
    intro op hz hop; apply u32_eq_of_testBit; intro i hi
    simp only [← hop, tb_or, tb_m_5_16 _ hi, tb_m_5_5 _ hi, tb_m_5]; simp only [tb_and]
    rw [tb_shr w 16 (by decide), tb_shr w 5 (by decide), show (16 : UInt32).toNat = 16 from rfl, show (5 : UInt32).toNat = 5 from rfl]
    by_cases hmid : (0x00E0FC00 : UInt32).toNat.testBit i = true
    · have h0 := congrArg (fun x => x.toNat.testBit i) hz; rw [tb_and, hmid, Bool.and_true] at h0
      have hzero : (0 : UInt32).toNat.testBit i = false := Nat.zero_testBit i
      rw [hzero] at h0
      have hdisj : ∀ j, j < 32 → (0x00E0FC00 : UInt32).toNat.testBit j = true →
          (0x80000000 : UInt32).toNat.testBit j = false ∧ (0x7F000000 : UInt32).toNat.testBit j = false ∧
          ¬(16 ≤ j ∧ j < 21) ∧ ¬(5 ≤ j ∧ j < 10) ∧ ¬(j < 5) := by decide
      have ⟨ha, hb, hc, hd, he⟩ := hdisj i hi hmid
      rw [ha, hb, decide_eq_false hc, decide_eq_false hd, decide_eq_false he, h0]; simp
    · by_cases c1 : i = 31
      · subst c1
        have h31 : (0x80000000 : UInt32).toNat.testBit 31 = true := by decide
        rw [h31]; simp; exact fun h _ => h
      by_cases c2 : 24 ≤ i
      · have hf : ∀ j, j < 32 → j ≠ 31 → 24 ≤ j → (0x7F000000 : UInt32).toNat.testBit j = true := by decide
        rw [hf i hi c1 c2, decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 21)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5))]; simp; exact fun h _ => h
      have hlow : ∀ j, j < 24 → (0x80000000 : UInt32).toNat.testBit j = false ∧ (0x7F000000 : UInt32).toNat.testBit j = false := by decide
      have ⟨ha, hb⟩ := hlow i (by omega)
      rw [ha, hb]
      by_cases c3 : 16 ≤ i ∧ i < 21
      · rw [decide_eq_true c3, decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5)),
            show i - 16 + 16 = i by omega]; simp
      by_cases c4 : 5 ≤ i ∧ i < 10
      · rw [decide_eq_false c3, decide_eq_true c4, decide_eq_false (by omega : ¬(i < 5)),
            show i - 5 + 5 = i by omega]; simp
      by_cases c5 : i < 5
      · rw [decide_eq_false c3, decide_eq_false c4, decide_eq_true c5]; simp
      have hf : ∀ j, j < 24 → ((21 ≤ j ∧ j < 24) ∨ (10 ≤ j ∧ j < 16)) → (0x00E0FC00 : UInt32).toNat.testBit j = true := by decide
      exact absurd (hf i (by omega) (by omega)) hmid
  have hrec_imm12 : ∀ op : UInt32, (w &&& (0x7FC00000 : UInt32)) = op →
      (w &&& (0x80000000 : UInt32)) ||| op ||| ((((w >>> 10) &&& (0xFFF : UInt32)).toUInt16.toUInt32 &&& (0xFFF : UInt32)) <<< 10) ||| (((w >>> 5) &&& (0x1F : UInt32)) <<< 5) ||| (w &&& (0x1F : UInt32)) = w := by
    intro op hop; apply u32_eq_of_testBit; intro i hi
    rw [u32_u16_round_12]; simp only [← hop, tb_or, tb_m_12_10 _ hi, tb_m_5_5 _ hi, tb_m_5]; simp only [tb_and]
    rw [tb_shr w 10 (by decide), tb_shr w 5 (by decide), show (10 : UInt32).toNat = 10 from rfl, show (5 : UInt32).toNat = 5 from rfl]
    by_cases c1 : i = 31
    · subst c1; rw [show (0x80000000 : UInt32).toNat.testBit 31 = true by decide]; simp; exact fun h _ => h
    by_cases c2 : 22 ≤ i
    · have hf : ∀ j, j < 32 → j ≠ 31 → 22 ≤ j → (0x7FC00000 : UInt32).toNat.testBit j = true := by decide
      rw [hf i hi c1 c2, decide_eq_false (by omega : ¬(10 ≤ i ∧ i < 22)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5))]; simp; exact fun h _ => h
    have hlow : ∀ j, j < 22 → (0x80000000 : UInt32).toNat.testBit j = false ∧ (0x7FC00000 : UInt32).toNat.testBit j = false := by decide
    have ⟨ha, hb⟩ := hlow i (by omega)
    rw [ha, hb]
    by_cases c3 : 10 ≤ i
    · rw [decide_eq_true (by omega : 10 ≤ i ∧ i < 22), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)),
          decide_eq_false (by omega : ¬(i < 5)), show i - 10 + 10 = i by omega]; simp
    by_cases c4 : 5 ≤ i
    · rw [decide_eq_false (by omega : ¬(10 ≤ i ∧ i < 22)), decide_eq_true (by omega : 5 ≤ i ∧ i < 10),
          decide_eq_false (by omega : ¬(i < 5)), show i - 5 + 5 = i by omega]; simp
    · rw [decide_eq_false (by omega : ¬(10 ≤ i ∧ i < 22)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)),
          decide_eq_true (by omega : i < 5)]; simp
  have hrec_lsx : ∀ op : UInt32, (w &&& (0xFFC00000 : UInt32)) = op →
      op ||| ((((w >>> 10) &&& (0xFFF : UInt32)).toUInt16.toUInt32 &&& (0xFFF : UInt32)) <<< 10) ||| (((w >>> 5) &&& (0x1F : UInt32)) <<< 5) ||| (w &&& (0x1F : UInt32)) = w := by
    intro op hop; apply u32_eq_of_testBit; intro i hi
    rw [u32_u16_round_12]; simp only [← hop, tb_or, tb_m_12_10 _ hi, tb_m_5_5 _ hi, tb_m_5]; simp only [tb_and]
    rw [tb_shr w 10 (by decide), tb_shr w 5 (by decide), show (10 : UInt32).toNat = 10 from rfl, show (5 : UInt32).toNat = 5 from rfl]
    by_cases c2 : 22 ≤ i
    · have hf : ∀ j, j < 32 → 22 ≤ j → (0xFFC00000 : UInt32).toNat.testBit j = true := by decide
      rw [hf i hi c2, decide_eq_false (by omega : ¬(10 ≤ i ∧ i < 22)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5))]; simp
    have hlow : ∀ j, j < 22 → (0xFFC00000 : UInt32).toNat.testBit j = false := by decide
    rw [hlow i (by omega)]
    by_cases c3 : 10 ≤ i
    · rw [decide_eq_true (by omega : 10 ≤ i ∧ i < 22), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)),
          decide_eq_false (by omega : ¬(i < 5)), show i - 10 + 10 = i by omega]; simp
    by_cases c4 : 5 ≤ i
    · rw [decide_eq_false (by omega : ¬(10 ≤ i ∧ i < 22)), decide_eq_true (by omega : 5 ≤ i ∧ i < 10),
          decide_eq_false (by omega : ¬(i < 5)), show i - 5 + 5 = i by omega]; simp
    · rw [decide_eq_false (by omega : ¬(10 ≤ i ∧ i < 22)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)),
          decide_eq_true (by omega : i < 5)]; simp
  dsimp only at h
  by_cases hmw : (w &&& (0x7F800000 : UInt32) == 0x52800000 || w &&& (0x7F800000 : UInt32) == 0x72800000) = true
  · rw [ite_eq_left hmw] at h
    by_cases hbad : (!(w &&& (0x80000000 : UInt32) != 0) && decide (((w >>> 21) &&& (0x3 : UInt32)).toNat ≥ 2)) = true
    · rw [ite_eq_left hbad] at h; cases h
    · rw [ite_eq_right hbad] at h
      have hhwWf : if (w &&& (0x80000000 : UInt32) != 0) then ((w >>> 21) &&& (0x3 : UInt32)).toNat < 4 else ((w >>> 21) &&& (0x3 : UInt32)).toNat < 2 := by
        have h4 := u32_and_mask_lt (w >>> 21) 2 (by decide)
        cases hsf : (w &&& (0x80000000 : UInt32) != 0) <;> simp_all <;> omega
      have hrec_mw : ∀ op : UInt32, (w &&& (0x7F800000 : UInt32)) = op →
          (w &&& (0x80000000 : UInt32)) ||| op ||| (((w >>> 21) &&& (0x3 : UInt32)) <<< 21) ||| (((w >>> 5) &&& (0xFFFF : UInt32)).toUInt16.toUInt32 <<< 5) ||| (w &&& (0x1F : UInt32)) = w := by
        intro op hop; apply u32_eq_of_testBit; intro i hi
        rw [u32_u16_round_16]; simp only [← hop, tb_or, tb_m_2_21 _ hi, tb_shl _ 5 (by decide) hi, tb_m_16, tb_m_5]; simp only [tb_and]
        rw [tb_shr w 21 (by decide), tb_shr w 5 (by decide),
            show (21 : UInt32).toNat = 21 from rfl, show (5 : UInt32).toNat = 5 from rfl]
        by_cases c1 : i = 31
        · subst c1; rw [show (0x80000000 : UInt32).toNat.testBit 31 = true by decide]; simp [show ¬(31 - 5 < 16) by omega]; exact fun h _ => h
        by_cases c2 : 23 ≤ i
        · have hf : ∀ j, j < 32 → j ≠ 31 → 23 ≤ j → (0x7F800000 : UInt32).toNat.testBit j = true := by decide
          rw [hf i hi c1 c2, decide_eq_false (by omega : ¬(21 ≤ i ∧ i < 23)), decide_eq_false (by omega : ¬(i - 5 < 16)), decide_eq_false (by omega : ¬(i < 5))]; simp; exact fun h _ => h
        have hlow : ∀ j, j < 23 → (0x80000000 : UInt32).toNat.testBit j = false ∧ (0x7F800000 : UInt32).toNat.testBit j = false := by decide
        have ⟨ha, hb⟩ := hlow i (by omega)
        rw [ha, hb]
        by_cases c3 : 21 ≤ i
        · rw [decide_eq_true (by omega : 21 ≤ i ∧ i < 23), decide_eq_false (by omega : ¬(i - 5 < 16)),
              decide_eq_false (by omega : ¬(i < 5)), show i - 21 + 21 = i by omega]; simp
        by_cases c4 : 5 ≤ i
        · rw [decide_eq_false (by omega : ¬(21 ≤ i ∧ i < 23)), decide_eq_true c4,
              decide_eq_false (by omega : ¬(i < 5)), decide_eq_true (by omega : i - 5 < 16), show i - 5 + 5 = i by omega]; simp
        · rw [decide_eq_false (by omega : ¬(21 ≤ i ∧ i < 23)), decide_eq_false c4,
              decide_eq_true (by omega : i < 5)]; simp
      by_cases hm : (w &&& (0x7F800000 : UInt32) == 0x52800000) = true
      · rw [ite_eq_left hm] at h; injection h with h; subst h
        exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; refine ⟨hreg _, ?_⟩; cases hsf : (w &&& (0x80000000 : UInt32) != 0) <;> simp_all, by simp only [encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_2, u32_ofNat_and_5]; exact hrec_mw _ (beq_iff_eq.mp hm)⟩
      · rw [ite_eq_right hm] at h; injection h with h; subst h
        have hk : (w &&& (0x7F800000 : UInt32)) = 0x72800000 := by simp [hm] at hmw; exact hmw
        exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; refine ⟨hreg _, ?_⟩; cases hsf : (w &&& (0x80000000 : UInt32) != 0) <;> simp_all, by simp only [encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_2, u32_ofNat_and_5]; exact hrec_mw _ hk⟩
  rw [ite_eq_right hmw] at h
  by_cases hsb : (w &&& (0x7F800000 : UInt32) == 0x13000000) = true
  · rw [ite_eq_left hsb] at h
    by_cases hok : (((w >>> 31) &&& (1 : UInt32)) == ((w >>> 22) &&& (1 : UInt32)) && sbfmValid (w &&& (0x80000000 : UInt32) != 0) ((w >>> 16) &&& (0x3F : UInt32)).toNat ((w >>> 10) &&& (0x3F : UInt32)).toNat) = true
    · rw [ite_eq_left hok] at h; injection h with h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      refine ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hreg _, hreg _⟩, hok.2⟩, ?_⟩
      have hN : (if (w &&& (0x80000000 : UInt32) != 0) then (0x00400000 : UInt32) else 0) = w &&& (0x00400000 : UInt32) := by
        apply u32_eq_of_testBit; intro i _; rw [tb_and]
        by_cases h22 : i = 22
        · subst h22
          have hb := congrArg (fun x => x.toNat.testBit 0) hok.1
          rw [show (1 : UInt32) = UInt32.ofNat (2 ^ 1 - 1) from rfl, tb_mask_eq _ 1 0 (by decide), tb_mask_eq _ 1 0 (by decide), tb_shr w 31 (by decide), tb_shr w 22 (by decide)] at hb
          simp only [show 0 < 1 by omega, decide_true, Bool.true_and, show (31 : UInt32).toNat = 31 from rfl, show (22 : UInt32).toNat = 22 from rfl, Nat.zero_add] at hb
          have hsfv := congrArg (fun x => x.toNat.testBit 31) (u32_sfBit_inv w)
          rw [tb_sf, tb_and, show (0x80000000 : UInt32).toNat.testBit 31 = true by decide] at hsfv; simp at hsfv
          rw [show (0x00400000 : UInt32).toNat.testBit 22 = true by decide, Bool.and_true, ← hb, ← hsfv]
          cases (w &&& (0x80000000 : UInt32) != 0) <;> decide
        · have hfalse : (0x00400000 : UInt32).toNat.testBit i = false := by
            by_cases h32 : i < 32
            · have : ∀ j, j < 32 → j ≠ 22 → (0x00400000 : UInt32).toNat.testBit j = false := by decide
              exact this i h32 h22
            · exact tb_lt i (by decide : (0x00400000 : UInt32).toNat < 2 ^ 32) (by omega)
          rw [hfalse, Bool.and_false]
          cases (w &&& (0x80000000 : UInt32) != 0)
          · exact Nat.zero_testBit i
          · exact hfalse
      apply u32_eq_of_testBit; intro i hi
      simp only [encodeA64Instr, u32_sfBit_inv, hN, u32_ofNat_and_6, u32_ofNat_and_5, ← beq_iff_eq.mp hsb, tb_or, tb_m_6_16 _ hi, tb_m_6_10 _ hi, tb_m_5_5 _ hi, tb_m_5]; simp only [tb_and]
      rw [tb_shr w 16 (by decide), tb_shr w 10 (by decide), tb_shr w 5 (by decide), show (16 : UInt32).toNat = 16 from rfl, show (10 : UInt32).toNat = 10 from rfl, show (5 : UInt32).toNat = 5 from rfl]
      by_cases c1 : i = 31; · subst c1; rw [show (0x80000000 : UInt32).toNat.testBit 31 = true by decide]; cases w.toNat.testBit 31 <;> simp
      by_cases c2 : 23 ≤ i
      · have hf : ∀ j, j < 32 → j ≠ 31 → 23 ≤ j → (0x7F800000 : UInt32).toNat.testBit j = true := by decide
        rw [hf i hi c1 c2, decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 22)), decide_eq_false (by omega : ¬(10 ≤ i ∧ i < 16)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5))]; cases w.toNat.testBit i <;> simp
      by_cases c3 : i = 22; · subst c3; rw [show (0x00400000 : UInt32).toNat.testBit 22 = true by decide]; simp; exact fun h => h.elim (fun ⟨a, _⟩ => a) (fun ⟨a, _⟩ => a)
      have hlow : ∀ j, j < 22 → (0x80000000 : UInt32).toNat.testBit j = false ∧ (0x7F800000 : UInt32).toNat.testBit j = false ∧ (0x00400000 : UInt32).toNat.testBit j = false := by decide
      have ⟨ha, hb, hc⟩ := hlow i (by omega); rw [ha, hb, hc]
      by_cases c4 : 16 ≤ i
      · rw [decide_eq_true (by omega : 16 ≤ i ∧ i < 22), decide_eq_false (by omega : ¬(10 ≤ i ∧ i < 16)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5)), show i - 16 + 16 = i by omega]; simp
      by_cases c5 : 10 ≤ i
      · rw [decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 22)), decide_eq_true (by omega : 10 ≤ i ∧ i < 16), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5)), show i - 10 + 10 = i by omega]; simp
      by_cases c6 : 5 ≤ i
      · rw [decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 22)), decide_eq_false (by omega : ¬(10 ≤ i ∧ i < 16)), decide_eq_true (by omega : 5 ≤ i ∧ i < 10), decide_eq_false (by omega : ¬(i < 5)), show i - 5 + 5 = i by omega]; simp
      · rw [decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 22)), decide_eq_false (by omega : ¬(10 ≤ i ∧ i < 16)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_true (by omega : i < 5)]; simp
    · rw [ite_eq_right hok] at h; cases h
  rw [ite_eq_right hsb] at h
  by_cases ha : (w &&& (0x7FC00000 : UInt32) == 0x11000000) = true
  · rw [ite_eq_left ha] at h; injection h with h; subst h
    have hlt12 : ((w >>> 10) &&& (0xFFF : UInt32)).toNat < 4096 := u32_and_mask_lt _ 12 (by decide)
    exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hreg _, hreg _⟩, by rw [u32_toUInt16_of_lt _ (Nat.lt_trans hlt12 (by decide))]; exact hlt12⟩,
           by simp only [encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_5]; exact hrec_imm12 _ (beq_iff_eq.mp ha)⟩
  rw [ite_eq_right ha] at h
  by_cases hs : (w &&& (0x7FC00000 : UInt32) == 0x51000000) = true
  · rw [ite_eq_left hs] at h; injection h with h; subst h
    have hlt12 : ((w >>> 10) &&& (0xFFF : UInt32)).toNat < 4096 := u32_and_mask_lt _ 12 (by decide)
    exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hreg _, hreg _⟩, by rw [u32_toUInt16_of_lt _ (Nat.lt_trans hlt12 (by decide))]; exact hlt12⟩,
           by simp only [encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_5]; exact hrec_imm12 _ (beq_iff_eq.mp hs)⟩
  rw [ite_eq_right hs] at h
  by_cases hdp : ((w &&& (0x00E0FC00 : UInt32) == 0) &&
      (w &&& (0x7F000000 : UInt32) == 0x2A000000 || w &&& (0x7F000000 : UInt32) == 0x0A000000 ||
       w &&& (0x7F000000 : UInt32) == 0x4A000000 || w &&& (0x7F000000 : UInt32) == 0x0B000000 ||
       w &&& (0x7F000000 : UInt32) == 0x4B000000 || w &&& (0x7F000000 : UInt32) == 0x6B000000)) = true
  · rw [ite_eq_left hdp] at h
    have hz : w &&& (0x00E0FC00 : UInt32) = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hdp).1
    have hop := (Bool.and_eq_true _ _ |>.mp hdp).2
    by_cases c1 : (w &&& (0x7F000000 : UInt32) == 0x2A000000) = true
    · rw [ite_eq_left c1] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_5]; exact hrec_dp _ hz (beq_iff_eq.mp c1)⟩
    rw [ite_eq_right c1] at h
    by_cases c2 : (w &&& (0x7F000000 : UInt32) == 0x0A000000) = true
    · rw [ite_eq_left c2] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_5]; exact hrec_dp _ hz (beq_iff_eq.mp c2)⟩
    rw [ite_eq_right c2] at h
    by_cases c3 : (w &&& (0x7F000000 : UInt32) == 0x4A000000) = true
    · rw [ite_eq_left c3] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_5]; exact hrec_dp _ hz (beq_iff_eq.mp c3)⟩
    rw [ite_eq_right c3] at h
    by_cases c4 : (w &&& (0x7F000000 : UInt32) == 0x0B000000) = true
    · rw [ite_eq_left c4] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_5]; exact hrec_dp _ hz (beq_iff_eq.mp c4)⟩
    rw [ite_eq_right c4] at h
    by_cases c5 : (w &&& (0x7F000000 : UInt32) == 0x4B000000) = true
    · rw [ite_eq_left c5] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_5]; exact hrec_dp _ hz (beq_iff_eq.mp c5)⟩
    rw [ite_eq_right c5] at h; injection h with h; subst h
    have h6 : w &&& (0x7F000000 : UInt32) = 0x6B000000 := by simp_all
    exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_5]; exact hrec_dp _ hz h6⟩
  rw [ite_eq_right hdp] at h
  by_cases hx : (w &&& (0xFFE0FC00 : UInt32) == 0x8B204000) = true
  · rw [ite_eq_left hx] at h; injection h with h; subst h
    refine ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, ?_⟩
    apply u32_eq_of_testBit; intro i hi
    simp only [encodeA64Instr, u32_ofNat_and_5, ← beq_iff_eq.mp hx, tb_or, tb_m_5_16 _ hi, tb_m_5_5 _ hi, tb_m_5]; simp only [tb_and]
    rw [tb_shr w 16 (by decide), tb_shr w 5 (by decide), show (16 : UInt32).toNat = 16 from rfl, show (5 : UInt32).toNat = 5 from rfl]
    by_cases c1 : 16 ≤ i ∧ i < 21
    · have hf : ∀ j, j < 21 → 16 ≤ j → (0xFFE0FC00 : UInt32).toNat.testBit j = false := by decide
      rw [hf i c1.2 c1.1, decide_eq_true c1, decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5)), show i - 16 + 16 = i by omega]; simp
    by_cases c2 : 5 ≤ i ∧ i < 10
    · have hf : ∀ j, j < 10 → 5 ≤ j → (0xFFE0FC00 : UInt32).toNat.testBit j = false := by decide
      rw [hf i c2.2 c2.1, decide_eq_false c1, decide_eq_true c2, decide_eq_false (by omega : ¬(i < 5)), show i - 5 + 5 = i by omega]; simp
    by_cases c3 : i < 5
    · have hf : ∀ j, j < 5 → (0xFFE0FC00 : UInt32).toNat.testBit j = false := by decide
      rw [hf i c3, decide_eq_false c1, decide_eq_false c2, decide_eq_true c3]; simp
    have hf : ∀ j, j < 32 → ¬(16 ≤ j ∧ j < 21) → ¬(5 ≤ j ∧ j < 10) → ¬(j < 5) → (0xFFE0FC00 : UInt32).toNat.testBit j = true := by decide
    rw [hf i hi c1 c2 c3, decide_eq_false c1, decide_eq_false c2, decide_eq_false c3]; simp
  rw [ite_eq_right hx] at h
  by_cases hvs : (w &&& (0x7FE00000 : UInt32) == 0x1AC00000) = true
  · rw [ite_eq_left hvs] at h
    have hvs_rec : ∀ opc : UInt32, (opc = 0x1AC02000 ∨ opc = 0x1AC02400 ∨ opc = 0x1AC02800) →
        ((w >>> 10) &&& (0x3F : UInt32)) = ((opc >>> 10) &&& (0x3F : UInt32)) →
        (w &&& (0x80000000 : UInt32)) ||| opc ||| (((w >>> 16) &&& (0x1F : UInt32)) <<< 16) ||| (((w >>> 5) &&& (0x1F : UInt32)) <<< 5) ||| (w &&& (0x1F : UInt32)) = w := by
      intro opc hopc heq; apply u32_eq_of_testBit; intro i hi
      simp only [tb_or, tb_m_5_16 _ hi, tb_m_5_5 _ hi, tb_m_5]; simp only [tb_and]
      rw [tb_shr w 16 (by decide), tb_shr w 5 (by decide), show (16 : UInt32).toNat = 16 from rfl, show (5 : UInt32).toNat = 5 from rfl]
      by_cases c10 : 10 ≤ i ∧ i < 16
      · have hb := congrArg (fun x => x.toNat.testBit (i - 10)) heq
        rw [tb_m_6, tb_m_6, tb_shr w 10 (by decide), tb_shr opc 10 (by decide),
            decide_eq_true (by omega : i - 10 < 6), Bool.true_and, Bool.true_and,
            show (10 : UInt32).toNat = 10 from rfl, show i - 10 + 10 = i by omega] at hb
        have h31f : ∀ j, j < 16 → (0x80000000 : UInt32).toNat.testBit j = false := by decide
        rw [h31f i c10.2, hb, decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 21)),
            decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5))]; simp
      · have hopc_eq : opc.toNat.testBit i = (w &&& (0x7FE00000 : UInt32)).toNat.testBit i := by
          rw [beq_iff_eq.mp hvs]
          rcases hopc with rfl | rfl | rfl
          · have : ∀ j, j < 32 → ¬(10 ≤ j ∧ j < 16) → (0x1AC02000 : UInt32).toNat.testBit j = (0x1AC00000 : UInt32).toNat.testBit j := by decide
            exact this i hi c10
          · have : ∀ j, j < 32 → ¬(10 ≤ j ∧ j < 16) → (0x1AC02400 : UInt32).toNat.testBit j = (0x1AC00000 : UInt32).toNat.testBit j := by decide
            exact this i hi c10
          · have : ∀ j, j < 32 → ¬(10 ≤ j ∧ j < 16) → (0x1AC02800 : UInt32).toNat.testBit j = (0x1AC00000 : UInt32).toNat.testBit j := by decide
            exact this i hi c10
        rw [hopc_eq, tb_and]
        by_cases c1 : i = 31; · subst c1; rw [show (0x80000000 : UInt32).toNat.testBit 31 = true by decide]; simp; exact fun h _ => h
        by_cases c2 : 21 ≤ i
        · have hf : ∀ j, j < 32 → j ≠ 31 → 21 ≤ j → (0x7FE00000 : UInt32).toNat.testBit j = true := by decide
          rw [hf i hi c1 c2, decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 21)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5))]; simp; exact fun h _ => h
        have hlow : ∀ j, j < 21 → (0x80000000 : UInt32).toNat.testBit j = false ∧ (0x7FE00000 : UInt32).toNat.testBit j = false := by decide
        have ⟨ha, hb⟩ := hlow i (by omega); rw [ha, hb]
        by_cases c3 : 16 ≤ i
        · rw [decide_eq_true (by omega : 16 ≤ i ∧ i < 21), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5)), show i - 16 + 16 = i by omega]; simp
        by_cases c4 : 5 ≤ i ∧ i < 10
        · rw [decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 21)), decide_eq_true c4, decide_eq_false (by omega : ¬(i < 5)), show i - 5 + 5 = i by omega]; simp
        · rw [decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 21)), decide_eq_false c4, decide_eq_true (by omega : i < 5)]; simp
    by_cases c1 : ((w >>> 10) &&& (0x3F : UInt32) == 0x08) = true
    · rw [ite_eq_left c1] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_5]; exact hvs_rec 0x1AC02000 (Or.inl rfl) (by rw [beq_iff_eq.mp c1]; decide)⟩
    rw [ite_eq_right c1] at h
    by_cases c2 : ((w >>> 10) &&& (0x3F : UInt32) == 0x09) = true
    · rw [ite_eq_left c2] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_5]; exact hvs_rec 0x1AC02400 (Or.inr (Or.inl rfl)) (by rw [beq_iff_eq.mp c2]; decide)⟩
    rw [ite_eq_right c2] at h
    by_cases c3 : ((w >>> 10) &&& (0x3F : UInt32) == 0x0A) = true
    · rw [ite_eq_left c3] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_5]; exact hvs_rec 0x1AC02800 (Or.inr (Or.inr rfl)) (by rw [beq_iff_eq.mp c3]; decide)⟩
    rw [ite_eq_right c3] at h; cases h
  rw [ite_eq_right hvs] at h
  by_cases hcs : (w &&& (0x7FE00C00 : UInt32) == 0x1A800400) = true
  · rw [ite_eq_left hcs] at h; injection h with h; subst h
    refine ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨hreg _, hreg _⟩, hreg _⟩, u32_and_mask_lt _ 4 (by decide)⟩, ?_⟩
    apply u32_eq_of_testBit; intro i hi
    simp only [encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_5, u32_ofNat_and_4, ← beq_iff_eq.mp hcs, tb_or, tb_m_5_16 _ hi, tb_m_4_12 _ hi, tb_m_5_5 _ hi, tb_m_5]; simp only [tb_and]
    rw [tb_shr w 16 (by decide), tb_shr w 12 (by decide), tb_shr w 5 (by decide), show (16 : UInt32).toNat = 16 from rfl, show (12 : UInt32).toNat = 12 from rfl, show (5 : UInt32).toNat = 5 from rfl]
    by_cases c1 : i = 31; · subst c1; rw [show (0x80000000 : UInt32).toNat.testBit 31 = true by decide]; simp; exact fun h _ => h
    by_cases c2 : 21 ≤ i
    · have hf : ∀ j, j < 32 → j ≠ 31 → 21 ≤ j → (0x7FE00C00 : UInt32).toNat.testBit j = true := by decide
      rw [hf i hi c1 c2, decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 21)), decide_eq_false (by omega : ¬(12 ≤ i ∧ i < 16)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5))]; simp; exact fun h _ => h
    have h31f : ∀ j, j < 21 → (0x80000000 : UInt32).toNat.testBit j = false := by decide
    rw [h31f i (by omega)]
    by_cases c3 : 16 ≤ i
    · have hf : ∀ j, j < 21 → 16 ≤ j → (0x7FE00C00 : UInt32).toNat.testBit j = false := by decide
      rw [hf i (by omega) c3, decide_eq_true (by omega : 16 ≤ i ∧ i < 21), decide_eq_false (by omega : ¬(12 ≤ i ∧ i < 16)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5)), show i - 16 + 16 = i by omega]; simp
    by_cases c4 : 12 ≤ i
    · have hf : ∀ j, j < 16 → 12 ≤ j → (0x7FE00C00 : UInt32).toNat.testBit j = false := by decide
      rw [hf i (by omega) c4, decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 21)), decide_eq_true (by omega : 12 ≤ i ∧ i < 16), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5)), show i - 12 + 12 = i by omega]; simp
    by_cases c5 : 10 ≤ i
    · have hf : ∀ j, j < 12 → 10 ≤ j → (0x7FE00C00 : UInt32).toNat.testBit j = true := by decide
      rw [hf i (by omega) c5, decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 21)), decide_eq_false (by omega : ¬(12 ≤ i ∧ i < 16)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_false (by omega : ¬(i < 5))]; simp
    have hf : ∀ j, j < 10 → (0x7FE00C00 : UInt32).toNat.testBit j = false := by decide
    rw [hf i (by omega)]
    by_cases c6 : 5 ≤ i
    · rw [decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 21)), decide_eq_false (by omega : ¬(12 ≤ i ∧ i < 16)), decide_eq_true (by omega : 5 ≤ i ∧ i < 10), decide_eq_false (by omega : ¬(i < 5)), show i - 5 + 5 = i by omega]; simp
    · rw [decide_eq_false (by omega : ¬(16 ≤ i ∧ i < 21)), decide_eq_false (by omega : ¬(12 ≤ i ∧ i < 16)), decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 10)), decide_eq_true (by omega : i < 5)]; simp
  rw [ite_eq_right hcs] at h
  by_cases hls : (w &&& (0x3F000000 : UInt32) == 0x39000000) = true
  · rw [ite_eq_left hls] at h
    have hlt12 : ((w >>> 10) &&& (0xFFF : UInt32)).toNat < 4096 := u32_and_mask_lt _ 12 (by decide)
    by_cases s1 : (w &&& (0xFFC00000 : UInt32) == 0xF9000000) = true
    · rw [ite_eq_left s1] at h; injection h with h; subst h
      exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hreg _, hreg _⟩, by rw [u32_toUInt16_of_lt _ (Nat.lt_trans hlt12 (by decide))]; exact hlt12⟩,
             by simp only [encodeA64Instr, u32_ofNat_and_5]; exact hrec_lsx _ (beq_iff_eq.mp s1)⟩
    rw [ite_eq_right s1] at h
    by_cases s2 : (w &&& (0xFFC00000 : UInt32) == 0xF9400000) = true
    · rw [ite_eq_left s2] at h; injection h with h; subst h
      exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hreg _, hreg _⟩, by rw [u32_toUInt16_of_lt _ (Nat.lt_trans hlt12 (by decide))]; exact hlt12⟩,
             by simp only [encodeA64Instr, u32_ofNat_and_5]; exact hrec_lsx _ (beq_iff_eq.mp s2)⟩
    rw [ite_eq_right s2] at h
    by_cases sni : (((w >>> 10) &&& (0xFFF : UInt32)).toUInt16 != 0) = true
    · rw [ite_eq_left sni] at h; cases h
    rw [ite_eq_right sni] at h
    have himm0 : ((w >>> 10) &&& (0xFFF : UInt32)).toUInt16 = 0 := by
      cases hc : (((w >>> 10) &&& (0xFFF : UInt32)).toUInt16 == (0 : UInt16))
      · exact absurd (bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hc)) sni
      · exact beq_iff_eq.mp hc
    have hrec0 : ∀ op : UInt32, (w &&& (0xFFC00000 : UInt32)) = op → op ||| (((w >>> 5) &&& (0x1F : UInt32)) <<< 5) ||| (w &&& (0x1F : UInt32)) = w :=
      fun op hop => by have hr := hrec_lsx op hop; rw [himm0] at hr; simpa using hr
    by_cases c1 : (w &&& (0xFFC00000 : UInt32) == 0x39000000) = true; · rw [ite_eq_left c1] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_ofNat_and_5]; exact hrec0 _ (beq_iff_eq.mp c1)⟩
    rw [ite_eq_right c1] at h
    by_cases c2 : (w &&& (0xFFC00000 : UInt32) == 0x39400000) = true; · rw [ite_eq_left c2] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_ofNat_and_5]; exact hrec0 _ (beq_iff_eq.mp c2)⟩
    rw [ite_eq_right c2] at h
    by_cases c3 : (w &&& (0xFFC00000 : UInt32) == 0x39800000) = true; · rw [ite_eq_left c3] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_ofNat_and_5]; exact hrec0 _ (beq_iff_eq.mp c3)⟩
    rw [ite_eq_right c3] at h
    by_cases c4 : (w &&& (0xFFC00000 : UInt32) == 0x39C00000) = true; · rw [ite_eq_left c4] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_ofNat_and_5]; exact hrec0 _ (beq_iff_eq.mp c4)⟩
    rw [ite_eq_right c4] at h
    by_cases c5 : (w &&& (0xFFC00000 : UInt32) == 0x79000000) = true; · rw [ite_eq_left c5] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_ofNat_and_5]; exact hrec0 _ (beq_iff_eq.mp c5)⟩
    rw [ite_eq_right c5] at h
    by_cases c6 : (w &&& (0xFFC00000 : UInt32) == 0x79400000) = true; · rw [ite_eq_left c6] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_ofNat_and_5]; exact hrec0 _ (beq_iff_eq.mp c6)⟩
    rw [ite_eq_right c6] at h
    by_cases c7 : (w &&& (0xFFC00000 : UInt32) == 0x79800000) = true; · rw [ite_eq_left c7] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_ofNat_and_5]; exact hrec0 _ (beq_iff_eq.mp c7)⟩
    rw [ite_eq_right c7] at h
    by_cases c8 : (w &&& (0xFFC00000 : UInt32) == 0x79C00000) = true; · rw [ite_eq_left c8] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_ofNat_and_5]; exact hrec0 _ (beq_iff_eq.mp c8)⟩
    rw [ite_eq_right c8] at h
    by_cases c9 : (w &&& (0xFFC00000 : UInt32) == 0xB9000000) = true; · rw [ite_eq_left c9] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_ofNat_and_5]; exact hrec0 _ (beq_iff_eq.mp c9)⟩
    rw [ite_eq_right c9] at h
    by_cases c10 : (w &&& (0xFFC00000 : UInt32) == 0xB9400000) = true; · rw [ite_eq_left c10] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_ofNat_and_5]; exact hrec0 _ (beq_iff_eq.mp c10)⟩
    rw [ite_eq_right c10] at h
    by_cases c11 : (w &&& (0xFFC00000 : UInt32) == 0xB9800000) = true; · rw [ite_eq_left c11] at h; injection h with h; subst h; exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; first | exact ⟨⟨hreg _, hreg _⟩, hreg _⟩ | exact ⟨hreg _, hreg _⟩, by simp only [encodeA64Instr, u32_ofNat_and_5]; exact hrec0 _ (beq_iff_eq.mp c11)⟩
    rw [ite_eq_right c11] at h; cases h
  rw [ite_eq_right hls] at h; cases h

theorem decodeA64Word_some_aux (w : UInt32) (ins : A64Instr)
    (h : decodeA64Word w = some ins) :
    wfA64Instr ins = true ∧ encodeA64Instr ins = w := by
  have hreg : ∀ x : UInt32, (x &&& (0x1F : UInt32)).toNat < 32 := fun x => u32_and_mask_lt x 5 (by decide)
  unfold decodeA64Word at h
  by_cases hr : (w == (0xD65F03C0 : UInt32)) = true
  · rw [ite_eq_left hr] at h; injection h with h; subst h; exact ⟨rfl, (beq_iff_eq.mp hr).symm⟩
  rw [ite_eq_right hr] at h
  by_cases hb1 : (w &&& (0xFC000000 : UInt32) == 0x14000000) = true
  · rw [ite_eq_left hb1] at h; injection h with h; subst h
    refine ⟨by simp only [wfA64Instr, decide_eq_true_eq]; exact u32_and_mask_lt w 26 (by decide), ?_⟩
    apply u32_eq_of_testBit; intro i hi; simp only [encodeA64Instr, tb_or, tb_m_26]
    by_cases h26 : i < 26
    · have hf : ∀ j, j < 26 → (0x14000000 : UInt32).toNat.testBit j = false := by decide
      rw [hf i h26, decide_eq_true h26]; simp
    · have hfc : ∀ j, j < 32 → ¬(j < 26) → (0xFC000000 : UInt32).toNat.testBit j = true := by decide
      have hmeq : w &&& (0xFC000000 : UInt32) = (0x14000000 : UInt32) &&& 0xFC000000 := (beq_iff_eq.mp hb1).trans (by decide)
      rw [tb_of_mask_eq hmeq (hfc i hi h26), decide_eq_false h26]; simp
  rw [ite_eq_right hb1] at h
  by_cases hb2 : (w &&& (0xFC000000 : UInt32) == 0x94000000) = true
  · rw [ite_eq_left hb2] at h; injection h with h; subst h
    refine ⟨by simp only [wfA64Instr, decide_eq_true_eq]; exact u32_and_mask_lt w 26 (by decide), ?_⟩
    apply u32_eq_of_testBit; intro i hi; simp only [encodeA64Instr, tb_or, tb_m_26]
    by_cases h26 : i < 26
    · have hf : ∀ j, j < 26 → (0x94000000 : UInt32).toNat.testBit j = false := by decide
      rw [hf i h26, decide_eq_true h26]; simp
    · have hfc : ∀ j, j < 32 → ¬(j < 26) → (0xFC000000 : UInt32).toNat.testBit j = true := by decide
      have hmeq : w &&& (0xFC000000 : UInt32) = (0x94000000 : UInt32) &&& 0xFC000000 := (beq_iff_eq.mp hb2).trans (by decide)
      rw [tb_of_mask_eq hmeq (hfc i hi h26), decide_eq_false h26]; simp
  rw [ite_eq_right hb2] at h
  dsimp only at h
  have hcb_rec : ∀ op : UInt32, (op = 0x34000000 ∨ op = 0x35000000) →
      (w &&& (0x7F000000 : UInt32)) = op →
      encodeA64Instr (if op == 0x34000000 then .cbz (w &&& (0x80000000 : UInt32) != 0) (w &&& (0x1F : UInt32)).toNat ((w >>> 5) &&& (0x0007FFFF : UInt32))
                      else .cbnz (w &&& (0x80000000 : UInt32) != 0) (w &&& (0x1F : UInt32)).toNat ((w >>> 5) &&& (0x0007FFFF : UInt32))) = w := by
    intro op hop hbm
    have hbody : (w &&& (0x80000000 : UInt32)) ||| op ||| (((w >>> 5) &&& (0x0007FFFF : UInt32)) <<< 5) ||| (w &&& (0x1F : UInt32)) = w := by
      apply u32_eq_of_testBit; intro i hi
      simp only [← hbm, tb_or, tb_m_19_5 _ hi, tb_m_5]; simp only [tb_and]
      rw [tb_shr w 5 (by decide), show (5 : UInt32).toNat = 5 from rfl]
      by_cases h31 : i = 31
      · subst h31
        rw [show (0x80000000 : UInt32).toNat.testBit 31 = true by decide]
        simp; exact fun h _ => h
      by_cases h24 : 24 ≤ i
      · have hf : ∀ j, j < 32 → j ≠ 31 → 24 ≤ j → (0x7F000000 : UInt32).toNat.testBit j = true := by decide
        rw [hf i hi h31 h24, decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 24)), decide_eq_false (by omega : ¬(i < 5))]; simp; exact fun h _ => h
      have hlow : ∀ j, j < 24 → (0x80000000 : UInt32).toNat.testBit j = false ∧ (0x7F000000 : UInt32).toNat.testBit j = false := by decide
      have ⟨ha, hb⟩ := hlow i (by omega); rw [ha, hb]
      by_cases h5 : 5 ≤ i
      · rw [decide_eq_true (by omega : 5 ≤ i ∧ i < 24), decide_eq_false (by omega : ¬(i < 5)), show i - 5 + 5 = i by omega]; simp
      · rw [decide_eq_false (by omega : ¬(5 ≤ i ∧ i < 24)), decide_eq_true (by omega : i < 5)]; simp
    have hid19 : ((w >>> 5) &&& (0x0007FFFF : UInt32)) &&& (0x0007FFFF : UInt32) = (w >>> 5) &&& (0x0007FFFF : UInt32) :=
      u32_and_mask_idemp _ 19 (by decide) (u32_and_mask_lt _ 19 (by decide))
    rcases hop with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_5, hid19]; exact hbody
    · simp only [show ((0x35000000 : UInt32) == 0x34000000) = false by decide, Bool.false_eq_true, ↓reduceIte, encodeA64Instr, u32_sfBit_inv, u32_ofNat_and_5, hid19]; exact hbody
  by_cases hcb1 : (w &&& (0x7F000000 : UInt32) == 0x34000000) = true
  · rw [ite_eq_left hcb1] at h; injection h with h; subst h
    exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hreg _, u32_and_mask_lt _ 19 (by decide)⟩,
           by have := hcb_rec 0x34000000 (Or.inl rfl) (beq_iff_eq.mp hcb1); simpa only [beq_self_eq_true, ↓reduceIte] using this⟩
  rw [ite_eq_right hcb1] at h
  by_cases hcb2 : (w &&& (0x7F000000 : UInt32) == 0x35000000) = true
  · rw [ite_eq_left hcb2] at h; injection h with h; subst h
    exact ⟨by simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hreg _, u32_and_mask_lt _ 19 (by decide)⟩,
           by have := hcb_rec 0x35000000 (Or.inr rfl) (beq_iff_eq.mp hcb2); simpa only [show ((0x35000000 : UInt32) == 0x34000000) = false by decide, Bool.false_eq_true, ↓reduceIte] using this⟩
  rw [ite_eq_right hcb2] at h
  exact decodeA64Word_some_aux2 w ins h

theorem decodeA64Word_some_wf {w : UInt32} {ins : A64Instr} (h : decodeA64Word w = some ins) :
    wfA64Instr ins = true := (decodeA64Word_some_aux w ins h).1

theorem decodeA64Word_some_encode {w : UInt32} {ins : A64Instr} (h : decodeA64Word w = some ins) :
    encodeA64Instr ins = w := (decodeA64Word_some_aux w ins h).2

end Magnetite.Proofs.AArch64V2EncodeRoundTrip
