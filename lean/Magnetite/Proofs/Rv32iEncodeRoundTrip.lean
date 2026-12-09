import Magnetite.Rv32i.Encode

/-!
# RV32I Binary Instruction Encoding/Decoding Round-Trip Proofs

Proves exact 32-bit bit-field inversion for all six RV32I instruction formats
(R, I, S, B, U, J), little-endian 4-byte word serialization, program byte decoding,
indexed instruction fetch from encoded `.text` bytes, and 32-bit constant
materialization (`lui` + `addi`) — all in pure kernel-checked `Nat.testBit`
arithmetic (zero `sorry`, zero `bv_decide`/`native_decide`).
-/

namespace Magnetite.Proofs.Rv32iEncodeRoundTrip

open Magnetite.Rv32i
open Magnetite.Rv32i.Encode

/-! ### Core `UInt32` / `Nat.testBit` Algebra -/

private theorem uint32_toNat_ofNat_lt {n : Nat} (h : n < 4294967296) :
    (UInt32.ofNat n).toNat = n := by
  change n % 4294967296 = n
  exact Nat.mod_eq_of_lt h

private theorem uint32_eq_of_testBit {a b : UInt32}
    (h : ∀ i, i < 32 → a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · exact h i hi
  · have hpow : 4294967296 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toBitVec.isLt hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toBitVec.isLt hpow)]

private theorem tb_lt {a : UInt32} {k : Nat} (i : Nat) (hlt : a.toNat < 2 ^ k) (hge : k ≤ i) :
    a.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) hge))

private theorem tb_zero_of_even {a : UInt32} (h : a.toNat % 2 = 0) :
    a.toNat.testBit 0 = false := by
  rw [Nat.testBit_zero]; simp [h]

private theorem tb_zero_of_mod_4096 {a : UInt32} {i : Nat} (hi : i < 12) (h : a.toNat % 4096 = 0) :
    a.toNat.testBit i = false := by
  have hdvd : 2 ^ (i + 1) ∣ 4096 := by
    change 2 ^ (i + 1) ∣ 2 ^ 12
    exact Nat.pow_dvd_pow 2 (by omega)
  have hm : a.toNat % 2 ^ (i + 1) = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero h))
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : (a.toNat / 2 ^ i) % 2 = 0 := by
    have hq : a.toNat = 2 ^ (i + 1) * (a.toNat / 2 ^ (i + 1)) := by
      have := Nat.div_add_mod a.toNat (2 ^ (i + 1)); omega
    rw [hq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
    omega
  simp [hdiv]

private theorem tb_or (a b : UInt32) (i : Nat) :
    (a ||| b).toNat.testBit i = (a.toNat.testBit i || b.toNat.testBit i) := by
  change (a.toNat ||| b.toNat).testBit i = _
  exact Nat.testBit_or a.toNat b.toNat i

private theorem tb_and (a b : UInt32) (i : Nat) :
    (a &&& b).toNat.testBit i = (a.toNat.testBit i && b.toNat.testBit i) := by
  change (a.toNat &&& b.toNat).testBit i = _
  exact Nat.testBit_and a.toNat b.toNat i

private theorem tb_shr (a s : UInt32) (hs : s.toNat < 32) (i : Nat) :
    (a >>> s).toNat.testBit i = a.toNat.testBit (i + s.toNat) := by
  have hmod : s.toBitVec.toNat % 32 = s.toNat := Nat.mod_eq_of_lt hs
  have heq : (a >>> s).toNat = a.toNat >>> s.toNat := by
    change (a.toBitVec >>> (s.toBitVec.toNat % 32)).toNat = a.toNat >>> s.toNat
    rw [hmod]
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [heq, Nat.testBit_shiftRight, Nat.add_comm]

private theorem tb_shl (a s : UInt32) (hs : s.toNat < 32) {i : Nat} (hi : i < 32) :
    (a <<< s).toNat.testBit i = (decide (s.toNat ≤ i) && a.toNat.testBit (i - s.toNat)) := by
  have hmod : s.toBitVec.toNat % 32 = s.toNat := Nat.mod_eq_of_lt hs
  have heq : (a <<< s).toNat = (a.toNat <<< s.toNat) % 2 ^ 32 := by
    change (a.toBitVec <<< (s.toBitVec.toNat % 32)).toNat = _
    rw [hmod]
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [heq, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft]

private theorem tb_u8_to_u32 (b : UInt8) (i : Nat) :
    b.toUInt32.toNat.testBit i = b.toNat.testBit i := rfl

private theorem tb_u32_to_u8 (w : UInt32) (i : Nat) :
    w.toUInt8.toNat.testBit i = (decide (i < 8) && w.toNat.testBit i) := by
  have h : w.toUInt8.toNat = w.toNat % 2 ^ 8 := rfl
  rw [h, Nat.testBit_mod_two_pow]

-- Constant bitmask testBit lemmas
private theorem tb_m1    (i : Nat) : (0x1 : UInt32).toNat.testBit i   = decide (i < 1)  := Nat.testBit_two_pow_sub_one 1 i
private theorem tb_m3    (i : Nat) : (0x7 : UInt32).toNat.testBit i   = decide (i < 3)  := Nat.testBit_two_pow_sub_one 3 i
private theorem tb_m4    (i : Nat) : (0xF : UInt32).toNat.testBit i   = decide (i < 4)  := Nat.testBit_two_pow_sub_one 4 i
private theorem tb_m5    (i : Nat) : (0x1F : UInt32).toNat.testBit i  = decide (i < 5)  := Nat.testBit_two_pow_sub_one 5 i
private theorem tb_m6    (i : Nat) : (0x3F : UInt32).toNat.testBit i  = decide (i < 6)  := Nat.testBit_two_pow_sub_one 6 i
private theorem tb_m7    (i : Nat) : (0x7F : UInt32).toNat.testBit i  = decide (i < 7)  := Nat.testBit_two_pow_sub_one 7 i
private theorem tb_m8    (i : Nat) : (0xFF : UInt32).toNat.testBit i  = decide (i < 8)  := Nat.testBit_two_pow_sub_one 8 i
private theorem tb_m10   (i : Nat) : (0x3FF : UInt32).toNat.testBit i = decide (i < 10) := Nat.testBit_two_pow_sub_one 10 i
private theorem tb_m12   (i : Nat) : (0xFFF : UInt32).toNat.testBit i = decide (i < 12) := Nat.testBit_two_pow_sub_one 12 i

private theorem tb_mhi20 {i : Nat} (hi : i < 32) :
    (0xFFFFF000 : UInt32).toNat.testBit i = decide (12 ≤ i) := by
  have hval : (0xFFFFF000 : UInt32).toNat = (2 ^ 20 - 1) <<< 12 := rfl
  rw [hval, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h12 : 12 ≤ i
  · have hlt : i - 12 < 20 := by omega
    simp [h12, hlt]
  · simp [h12]

private theorem tb_bit11 (i : Nat) :
    (0x800 : UInt32).toNat.testBit i = decide (11 = i) := by
  have hval : (0x800 : UInt32).toNat = 2 ^ 11 := rfl
  rw [hval, Nat.testBit_two_pow]

/-! ### Little-Endian 4-Byte Word Serialization Round-Trip -/

theorem bytes4ToWordLE_wordToBytesLE (w : UInt32) :
    bytes4ToWordLE
      (w &&& 0xFF).toUInt8
      ((w >>> 8) &&& 0xFF).toUInt8
      ((w >>> 16) &&& 0xFF).toUInt8
      ((w >>> 24) &&& 0xFF).toUInt8 = w := by
  apply uint32_eq_of_testBit; intro i hi
  simp only [bytes4ToWordLE, tb_or,
             tb_shl _ 8 (by decide) hi, tb_shl _ 16 (by decide) hi, tb_shl _ 24 (by decide) hi,
             tb_u8_to_u32, tb_u32_to_u8, tb_and,
             tb_shr _ 8 (by decide), tb_shr _ 16 (by decide), tb_shr _ 24 (by decide), tb_m8]
  change ((((decide (i < 8) && (w.toNat.testBit i && decide (i < 8))) ||
            (decide (8 ≤ i) && (decide (i - 8 < 8) && (w.toNat.testBit (i - 8 + 8) && decide (i - 8 < 8))))) ||
            (decide (16 ≤ i) && (decide (i - 16 < 8) && (w.toNat.testBit (i - 16 + 16) && decide (i - 16 < 8))))) ||
            (decide (24 ≤ i) && (decide (i - 24 < 8) && (w.toNat.testBit (i - 24 + 24) && decide (i - 24 < 8))))) =
         w.toNat.testBit i
  by_cases h1 : i < 8
  · simp [h1, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
  · by_cases h2 : i < 16
    · simp [h1, show 8 ≤ i by omega, show i - 8 < 8 by omega, show i - 8 + 8 = i by omega,
            show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
    · by_cases h3 : i < 24
      · simp [h1, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega, show 16 ≤ i by omega,
              show i - 16 < 8 by omega, show i - 16 + 16 = i by omega, show ¬(24 ≤ i) by omega]
      · simp [h1, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega, show 16 ≤ i by omega,
              show ¬(i - 16 < 8) by omega, show 24 ≤ i by omega, show i - 24 < 8 by omega,
              show i - 24 + 24 = i by omega]

/-! ### Bit-Level Characterizations for All Six RV32I Formats (R, I, S, B, U, J) -/

private theorem tb_encodeR (f7 rs2 rs1 f3 rd op : UInt32) {i : Nat} (hi : i < 32) :
    (encodeR f7 rs2 rs1 f3 rd op).toNat.testBit i =
      if 25 ≤ i then f7.toNat.testBit (i - 25)
      else if 20 ≤ i then rs2.toNat.testBit (i - 20)
      else if 15 ≤ i then rs1.toNat.testBit (i - 15)
      else if 12 ≤ i then f3.toNat.testBit (i - 12)
      else if 7 ≤ i then rd.toNat.testBit (i - 7)
      else op.toNat.testBit i := by
  simp only [encodeR, tb_or,
             tb_shl _ 25 (by decide) hi, tb_shl _ 20 (by decide) hi, tb_shl _ 15 (by decide) hi,
             tb_shl _ 12 (by decide) hi, tb_shl _ 7 (by decide) hi,
             tb_and, tb_m7, tb_m5, tb_m3]
  change ((((((decide (25 ≤ i) && (f7.toNat.testBit (i - 25) && decide (i - 25 < 7))) ||
              (decide (20 ≤ i) && (rs2.toNat.testBit (i - 20) && decide (i - 20 < 5)))) ||
              (decide (15 ≤ i) && (rs1.toNat.testBit (i - 15) && decide (i - 15 < 5)))) ||
              (decide (12 ≤ i) && (f3.toNat.testBit (i - 12) && decide (i - 12 < 3)))) ||
              (decide (7 ≤ i) && (rd.toNat.testBit (i - 7) && decide (i - 7 < 5)))) ||
              (op.toNat.testBit i && decide (i < 7))) = _
  by_cases h25 : 25 ≤ i
  · simp [h25, show i - 25 < 7 by omega, show ¬(i - 20 < 5) by omega, show ¬(i - 15 < 5) by omega,
          show ¬(i - 12 < 3) by omega, show ¬(i - 7 < 5) by omega, show ¬(i < 7) by omega]
  · by_cases h20 : 20 ≤ i
    · simp [h25, h20, show i - 20 < 5 by omega, show ¬(i - 15 < 5) by omega,
            show ¬(i - 12 < 3) by omega, show ¬(i - 7 < 5) by omega, show ¬(i < 7) by omega]
    · by_cases h15 : 15 ≤ i
      · simp [h25, h20, h15, show i - 15 < 5 by omega, show ¬(i - 12 < 3) by omega,
              show ¬(i - 7 < 5) by omega, show ¬(i < 7) by omega]
      · by_cases h12 : 12 ≤ i
        · simp [h25, h20, h15, h12, show i - 12 < 3 by omega,
                show ¬(i - 7 < 5) by omega, show ¬(i < 7) by omega]
        · by_cases h7 : 7 ≤ i
          · simp [h25, h20, h15, h12, h7, show i - 7 < 5 by omega, show ¬(i < 7) by omega]
          · simp [h25, h20, h15, h12, h7, show i < 7 by omega]

private theorem tb_encodeI (imm rs1 f3 rd op : UInt32) {i : Nat} (hi : i < 32) :
    (encodeI imm rs1 f3 rd op).toNat.testBit i =
      if 20 ≤ i then imm.toNat.testBit (i - 20)
      else if 15 ≤ i then rs1.toNat.testBit (i - 15)
      else if 12 ≤ i then f3.toNat.testBit (i - 12)
      else if 7 ≤ i then rd.toNat.testBit (i - 7)
      else op.toNat.testBit i := by
  simp only [encodeI, tb_or,
             tb_shl _ 20 (by decide) hi, tb_shl _ 15 (by decide) hi,
             tb_shl _ 12 (by decide) hi, tb_shl _ 7 (by decide) hi,
             tb_and, tb_m12, tb_m5, tb_m3, tb_m7]
  change (((((decide (20 ≤ i) && (imm.toNat.testBit (i - 20) && decide (i - 20 < 12))) ||
             (decide (15 ≤ i) && (rs1.toNat.testBit (i - 15) && decide (i - 15 < 5)))) ||
             (decide (12 ≤ i) && (f3.toNat.testBit (i - 12) && decide (i - 12 < 3)))) ||
             (decide (7 ≤ i) && (rd.toNat.testBit (i - 7) && decide (i - 7 < 5)))) ||
             (op.toNat.testBit i && decide (i < 7))) = _
  by_cases h20 : 20 ≤ i
  · simp [h20, show i - 20 < 12 by omega, show ¬(i - 15 < 5) by omega,
          show ¬(i - 12 < 3) by omega, show ¬(i - 7 < 5) by omega, show ¬(i < 7) by omega]
  · by_cases h15 : 15 ≤ i
    · simp [h20, h15, show i - 15 < 5 by omega, show ¬(i - 12 < 3) by omega,
            show ¬(i - 7 < 5) by omega, show ¬(i < 7) by omega]
    · by_cases h12 : 12 ≤ i
      · simp [h20, h15, h12, show i - 12 < 3 by omega,
              show ¬(i - 7 < 5) by omega, show ¬(i < 7) by omega]
      · by_cases h7 : 7 ≤ i
        · simp [h20, h15, h12, h7, show i - 7 < 5 by omega, show ¬(i < 7) by omega]
        · simp [h20, h15, h12, h7, show i < 7 by omega]

private theorem tb_encodeS (imm rs2 rs1 f3 op : UInt32) {i : Nat} (hi : i < 32) :
    (encodeS imm rs2 rs1 f3 op).toNat.testBit i =
      if 25 ≤ i then imm.toNat.testBit (i - 20)
      else if 20 ≤ i then rs2.toNat.testBit (i - 20)
      else if 15 ≤ i then rs1.toNat.testBit (i - 15)
      else if 12 ≤ i then f3.toNat.testBit (i - 12)
      else if 7 ≤ i then imm.toNat.testBit (i - 7)
      else op.toNat.testBit i := by
  simp only [encodeS, tb_or,
             tb_shl _ 25 (by decide) hi, tb_shl _ 20 (by decide) hi, tb_shl _ 15 (by decide) hi,
             tb_shl _ 12 (by decide) hi, tb_shl _ 7 (by decide) hi,
             tb_and, tb_shr _ 5 (by decide), tb_m7, tb_m5, tb_m3]
  change ((((((decide (25 ≤ i) && (imm.toNat.testBit (i - 25 + 5) && decide (i - 25 < 7))) ||
              (decide (20 ≤ i) && (rs2.toNat.testBit (i - 20) && decide (i - 20 < 5)))) ||
              (decide (15 ≤ i) && (rs1.toNat.testBit (i - 15) && decide (i - 15 < 5)))) ||
              (decide (12 ≤ i) && (f3.toNat.testBit (i - 12) && decide (i - 12 < 3)))) ||
              (decide (7 ≤ i) && (imm.toNat.testBit (i - 7) && decide (i - 7 < 5)))) ||
              (op.toNat.testBit i && decide (i < 7))) = _
  by_cases h25 : 25 ≤ i
  · simp [h25, show i - 25 < 7 by omega, show i - 25 + 5 = i - 20 by omega,
          show ¬(i - 20 < 5) by omega, show ¬(i - 15 < 5) by omega,
          show ¬(i - 12 < 3) by omega, show ¬(i - 7 < 5) by omega, show ¬(i < 7) by omega]
  · by_cases h20 : 20 ≤ i
    · simp [h25, h20, show i - 20 < 5 by omega, show ¬(i - 15 < 5) by omega,
            show ¬(i - 12 < 3) by omega, show ¬(i - 7 < 5) by omega, show ¬(i < 7) by omega]
    · by_cases h15 : 15 ≤ i
      · simp [h25, h20, h15, show i - 15 < 5 by omega, show ¬(i - 12 < 3) by omega,
              show ¬(i - 7 < 5) by omega, show ¬(i < 7) by omega]
      · by_cases h12 : 12 ≤ i
        · simp [h25, h20, h15, h12, show i - 12 < 3 by omega,
                show ¬(i - 7 < 5) by omega, show ¬(i < 7) by omega]
        · by_cases h7 : 7 ≤ i
          · simp [h25, h20, h15, h12, h7, show i - 7 < 5 by omega, show ¬(i < 7) by omega]
          · simp [h25, h20, h15, h12, h7, show i < 7 by omega]

private theorem tb_encodeB (imm rs2 rs1 f3 op : UInt32) {i : Nat} (hi : i < 32) :
    (encodeB imm rs2 rs1 f3 op).toNat.testBit i =
      if i = 31 then imm.toNat.testBit 12
      else if 25 ≤ i then imm.toNat.testBit (i - 20)
      else if 20 ≤ i then rs2.toNat.testBit (i - 20)
      else if 15 ≤ i then rs1.toNat.testBit (i - 15)
      else if 12 ≤ i then f3.toNat.testBit (i - 12)
      else if 8 ≤ i then imm.toNat.testBit (i - 7)
      else if i = 7 then imm.toNat.testBit 11
      else op.toNat.testBit i := by
  simp only [encodeB, tb_or,
             tb_shl _ 31 (by decide) hi, tb_shl _ 25 (by decide) hi, tb_shl _ 20 (by decide) hi,
             tb_shl _ 15 (by decide) hi, tb_shl _ 12 (by decide) hi, tb_shl _ 8 (by decide) hi,
             tb_shl _ 7 (by decide) hi,
             tb_and, tb_shr _ 12 (by decide), tb_shr _ 5 (by decide),
             tb_shr _ 1 (by decide), tb_shr _ 11 (by decide),
             tb_m1, tb_m6, tb_m5, tb_m3, tb_m4, tb_m7]
  change ((((((((decide (31 ≤ i) && (imm.toNat.testBit (i - 31 + 12) && decide (i - 31 < 1))) ||
                (decide (25 ≤ i) && (imm.toNat.testBit (i - 25 + 5) && decide (i - 25 < 6)))) ||
                (decide (20 ≤ i) && (rs2.toNat.testBit (i - 20) && decide (i - 20 < 5)))) ||
                (decide (15 ≤ i) && (rs1.toNat.testBit (i - 15) && decide (i - 15 < 5)))) ||
                (decide (12 ≤ i) && (f3.toNat.testBit (i - 12) && decide (i - 12 < 3)))) ||
                (decide (8 ≤ i) && (imm.toNat.testBit (i - 8 + 1) && decide (i - 8 < 4)))) ||
                (decide (7 ≤ i) && (imm.toNat.testBit (i - 7 + 11) && decide (i - 7 < 1)))) ||
                (op.toNat.testBit i && decide (i < 7))) = _
  by_cases h31 : i = 31
  · subst h31; simp
  · by_cases h25 : 25 ≤ i
    · simp [h31, h25, show ¬(31 ≤ i) by omega, show i - 25 < 6 by omega, show i - 25 + 5 = i - 20 by omega,
            show ¬(i - 20 < 5) by omega, show ¬(i - 15 < 5) by omega, show ¬(i - 12 < 3) by omega,
            show ¬(i - 8 < 4) by omega, show ¬(i - 7 < 1) by omega, show ¬(i < 7) by omega]
    · by_cases h20 : 20 ≤ i
      · simp [h31, h25, h20, show ¬(31 ≤ i) by omega, show i - 20 < 5 by omega,
              show ¬(i - 15 < 5) by omega, show ¬(i - 12 < 3) by omega,
              show ¬(i - 8 < 4) by omega, show ¬(i - 7 < 1) by omega, show ¬(i < 7) by omega]
      · by_cases h15 : 15 ≤ i
        · simp [h31, h25, h20, h15, show ¬(31 ≤ i) by omega, show i - 15 < 5 by omega,
                show ¬(i - 12 < 3) by omega, show ¬(i - 8 < 4) by omega,
                show ¬(i - 7 < 1) by omega, show ¬(i < 7) by omega]
        · by_cases h12 : 12 ≤ i
          · simp [h31, h25, h20, h15, h12, show ¬(31 ≤ i) by omega, show i - 12 < 3 by omega,
                  show ¬(i - 8 < 4) by omega, show ¬(i - 7 < 1) by omega, show ¬(i < 7) by omega]
          · by_cases h8 : 8 ≤ i
            · simp [h31, h25, h20, h15, h12, h8, show ¬(31 ≤ i) by omega,
                    show i - 8 < 4 by omega, show i - 8 + 1 = i - 7 by omega,
                    show ¬(i - 7 < 1) by omega, show ¬(i < 7) by omega]
            · by_cases h7 : i = 7
              · subst h7; simp
              · simp [h31, h25, h20, h15, h12, h8, h7, show ¬(31 ≤ i) by omega,
                      show ¬(7 ≤ i) by omega, show i < 7 by omega]

private theorem tb_encodeU (imm rd op : UInt32) {i : Nat} (hi : i < 32) :
    (encodeU imm rd op).toNat.testBit i =
      if 12 ≤ i then imm.toNat.testBit i
      else if 7 ≤ i then rd.toNat.testBit (i - 7)
      else op.toNat.testBit i := by
  simp only [encodeU, tb_or, tb_shl _ 7 (by decide) hi, tb_and, tb_mhi20 hi, tb_m5, tb_m7]
  change (((imm.toNat.testBit i && decide (12 ≤ i)) ||
           (decide (7 ≤ i) && (rd.toNat.testBit (i - 7) && decide (i - 7 < 5)))) ||
           (op.toNat.testBit i && decide (i < 7))) = _
  by_cases h12 : 12 ≤ i
  · simp [h12, show ¬(i - 7 < 5) by omega, show ¬(i < 7) by omega]
  · by_cases h7 : 7 ≤ i
    · simp [h12, h7, show i - 7 < 5 by omega, show ¬(i < 7) by omega]
    · simp [h12, h7, show i < 7 by omega]

private theorem tb_encodeJ (imm rd op : UInt32) {i : Nat} (hi : i < 32) :
    (encodeJ imm rd op).toNat.testBit i =
      if i = 31 then imm.toNat.testBit 20
      else if 21 ≤ i then imm.toNat.testBit (i - 20)
      else if i = 20 then imm.toNat.testBit 11
      else if 12 ≤ i then imm.toNat.testBit i
      else if 7 ≤ i then rd.toNat.testBit (i - 7)
      else op.toNat.testBit i := by
  simp only [encodeJ, tb_or,
             tb_shl _ 31 (by decide) hi, tb_shl _ 21 (by decide) hi, tb_shl _ 20 (by decide) hi,
             tb_shl _ 12 (by decide) hi, tb_shl _ 7 (by decide) hi,
             tb_and, tb_shr _ 20 (by decide), tb_shr _ 1 (by decide),
             tb_shr _ 11 (by decide), tb_shr _ 12 (by decide),
             tb_m1, tb_m10, tb_m8, tb_m5, tb_m7]
  change ((((((decide (31 ≤ i) && (imm.toNat.testBit (i - 31 + 20) && decide (i - 31 < 1))) ||
              (decide (21 ≤ i) && (imm.toNat.testBit (i - 21 + 1) && decide (i - 21 < 10)))) ||
              (decide (20 ≤ i) && (imm.toNat.testBit (i - 20 + 11) && decide (i - 20 < 1)))) ||
              (decide (12 ≤ i) && (imm.toNat.testBit (i - 12 + 12) && decide (i - 12 < 8)))) ||
              (decide (7 ≤ i) && (rd.toNat.testBit (i - 7) && decide (i - 7 < 5)))) ||
              (op.toNat.testBit i && decide (i < 7))) = _
  by_cases h31 : i = 31
  · subst h31; simp
  · by_cases h21 : 21 ≤ i
    · simp [h31, h21, show ¬(31 ≤ i) by omega, show i - 21 < 10 by omega, show i - 21 + 1 = i - 20 by omega,
            show ¬(i - 20 < 1) by omega, show ¬(i - 12 < 8) by omega,
            show ¬(i - 7 < 5) by omega, show ¬(i < 7) by omega]
    · by_cases h20 : i = 20
      · subst h20; simp
      · by_cases h12 : 12 ≤ i
        · simp [h31, h21, h20, h12, show ¬(31 ≤ i) by omega, show ¬(20 ≤ i) by omega,
                show i - 12 < 8 by omega, show i - 12 + 12 = i by omega,
                show ¬(i - 7 < 5) by omega, show ¬(i < 7) by omega]
        · by_cases h7 : 7 ≤ i
          · simp [h31, h21, h20, h12, h7, show ¬(31 ≤ i) by omega, show ¬(20 ≤ i) by omega,
                  show i - 7 < 5 by omega, show ¬(i < 7) by omega]
          · simp [h31, h21, h20, h12, h7, show ¬(31 ≤ i) by omega, show ¬(20 ≤ i) by omega,
                  show i < 7 by omega]

/-! ### Extracted Field Identities for Every Format -/

private theorem extract_field_eq {w val : UInt32} {s k : Nat}
    (hs : s < 32) (hk : k < 32) (hlt : val.toNat < 2 ^ k)
    (hbits : ∀ i, i < k → w.toNat.testBit (i + s) = val.toNat.testBit i) :
    (w >>> UInt32.ofNat s) &&& UInt32.ofNat (2 ^ k - 1) = val := by
  apply uint32_eq_of_testBit; intro i hi
  have hs' : (UInt32.ofNat s).toNat = s := uint32_toNat_ofNat_lt (by omega)
  have hm' : (UInt32.ofNat (2 ^ k - 1)).toNat = 2 ^ k - 1 := by
    apply uint32_toNat_ofNat_lt
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : k ≤ 31); omega
  rw [tb_and, tb_shr _ _ (by omega), hs', hm', Nat.testBit_two_pow_sub_one]
  by_cases h : i < k
  · simp [h, hbits i h]
  · simp [h, tb_lt i hlt (by omega)]

private theorem reg_ofNat_lt {r : Reg} (h : r < 32) : (UInt32.ofNat r).toNat < 32 := by
  rw [uint32_toNat_ofNat_lt (Nat.lt_trans h (by decide))]; exact h

private theorem reg_ofNat_toNat {r : Reg} (h : r < 32) : (UInt32.ofNat r).toNat = r :=
  uint32_toNat_ofNat_lt (Nat.lt_trans h (by decide))

-- Format-specific decode helpers
private theorem decode_encodeR (f7 rs2 rs1 f3 rd op : UInt32)
    (hf7 : f7.toNat < 128) (hrs2 : rs2.toNat < 32) (hrs1 : rs1.toNat < 32)
    (hf3 : f3.toNat < 8) (hrd : rd.toNat < 32) (hop : op.toNat < 128) :
    let w := encodeR f7 rs2 rs1 f3 rd op
    (w &&& 0x7F = op) ∧
    ((w >>> 7) &&& 0x1F = rd) ∧
    ((w >>> 12) &&& 0x7 = f3) ∧
    ((w >>> 15) &&& 0x1F = rs1) ∧
    ((w >>> 20) &&& 0x1F = rs2) ∧
    ((w >>> 25) &&& 0x7F = f7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply uint32_eq_of_testBit; intro i hi
    rw [tb_and, tb_m7, tb_encodeR _ _ _ _ _ _ hi]
    by_cases h : i < 7
    · simp [h, show ¬(25 ≤ i) by omega, show ¬(20 ≤ i) by omega, show ¬(15 ≤ i) by omega,
            show ¬(12 ≤ i) by omega, show ¬(7 ≤ i) by omega]
    · simp [h, tb_lt i (k := 7) hop (by omega)]
  · exact extract_field_eq (s := 7) (k := 5) (by omega) (by omega) hrd (fun i h => by
      rw [tb_encodeR _ _ _ _ _ _ (by omega)]
      simp [show ¬(25 ≤ i + 7) by omega, show ¬(20 ≤ i + 7) by omega, show ¬(15 ≤ i + 7) by omega,
            show ¬(12 ≤ i + 7) by omega, show 7 ≤ i + 7 by omega])
  · exact extract_field_eq (s := 12) (k := 3) (by omega) (by omega) hf3 (fun i h => by
      rw [tb_encodeR _ _ _ _ _ _ (by omega)]
      simp [show ¬(25 ≤ i + 12) by omega, show ¬(20 ≤ i + 12) by omega, show ¬(15 ≤ i + 12) by omega,
            show 12 ≤ i + 12 by omega])
  · exact extract_field_eq (s := 15) (k := 5) (by omega) (by omega) hrs1 (fun i h => by
      rw [tb_encodeR _ _ _ _ _ _ (by omega)]
      simp [show ¬(25 ≤ i + 15) by omega, show ¬(20 ≤ i + 15) by omega, show 15 ≤ i + 15 by omega])
  · exact extract_field_eq (s := 20) (k := 5) (by omega) (by omega) hrs2 (fun i h => by
      rw [tb_encodeR _ _ _ _ _ _ (by omega)]
      simp [show ¬(25 ≤ i + 20) by omega, show 20 ≤ i + 20 by omega])
  · exact extract_field_eq (s := 25) (k := 7) (by omega) (by omega) hf7 (fun i h => by
      rw [tb_encodeR _ _ _ _ _ _ (by omega)]
      simp [show 25 ≤ i + 25 by omega])

private theorem decode_encodeI (imm rs1 f3 rd op : UInt32)
    (himm : imm.toNat < 4096) (hrs1 : rs1.toNat < 32)
    (hf3 : f3.toNat < 8) (hrd : rd.toNat < 32) (hop : op.toNat < 128) :
    let w := encodeI imm rs1 f3 rd op
    (w &&& 0x7F = op) ∧
    ((w >>> 7) &&& 0x1F = rd) ∧
    ((w >>> 12) &&& 0x7 = f3) ∧
    ((w >>> 15) &&& 0x1F = rs1) ∧
    ((w >>> 20) &&& 0xFFF = imm) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply uint32_eq_of_testBit; intro i hi
    rw [tb_and, tb_m7, tb_encodeI _ _ _ _ _ hi]
    by_cases h : i < 7
    · simp [h, show ¬(20 ≤ i) by omega, show ¬(15 ≤ i) by omega,
            show ¬(12 ≤ i) by omega, show ¬(7 ≤ i) by omega]
    · simp [h, tb_lt i (k := 7) hop (by omega)]
  · exact extract_field_eq (s := 7) (k := 5) (by omega) (by omega) hrd (fun i h => by
      rw [tb_encodeI _ _ _ _ _ (by omega)]
      simp [show ¬(20 ≤ i + 7) by omega, show ¬(15 ≤ i + 7) by omega,
            show ¬(12 ≤ i + 7) by omega, show 7 ≤ i + 7 by omega])
  · exact extract_field_eq (s := 12) (k := 3) (by omega) (by omega) hf3 (fun i h => by
      rw [tb_encodeI _ _ _ _ _ (by omega)]
      simp [show ¬(20 ≤ i + 12) by omega, show ¬(15 ≤ i + 12) by omega, show 12 ≤ i + 12 by omega])
  · exact extract_field_eq (s := 15) (k := 5) (by omega) (by omega) hrs1 (fun i h => by
      rw [tb_encodeI _ _ _ _ _ (by omega)]
      simp [show ¬(20 ≤ i + 15) by omega, show 15 ≤ i + 15 by omega])
  · exact extract_field_eq (s := 20) (k := 12) (by omega) (by omega) himm (fun i h => by
      rw [tb_encodeI _ _ _ _ _ (by omega)]
      simp [show 20 ≤ i + 20 by omega])

private theorem decode_encodeS (imm rs2 rs1 f3 op : UInt32)
    (himm : imm.toNat < 4096) (hrs2 : rs2.toNat < 32) (hrs1 : rs1.toNat < 32)
    (hf3 : f3.toNat < 8) (hop : op.toNat < 128) :
    let w := encodeS imm rs2 rs1 f3 op
    (w &&& 0x7F = op) ∧
    ((w >>> 12) &&& 0x7 = f3) ∧
    ((w >>> 15) &&& 0x1F = rs1) ∧
    ((w >>> 20) &&& 0x1F = rs2) ∧
    ((((w >>> 25) &&& 0x7F) <<< 5) ||| ((w >>> 7) &&& 0x1F) = imm) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply uint32_eq_of_testBit; intro i hi
    rw [tb_and, tb_m7, tb_encodeS _ _ _ _ _ hi]
    by_cases h : i < 7
    · simp [h, show ¬(25 ≤ i) by omega, show ¬(20 ≤ i) by omega, show ¬(15 ≤ i) by omega,
            show ¬(12 ≤ i) by omega, show ¬(7 ≤ i) by omega]
    · simp [h, tb_lt i (k := 7) hop (by omega)]
  · exact extract_field_eq (s := 12) (k := 3) (by omega) (by omega) hf3 (fun i h => by
      rw [tb_encodeS _ _ _ _ _ (by omega)]
      simp [show ¬(25 ≤ i + 12) by omega, show ¬(20 ≤ i + 12) by omega,
            show ¬(15 ≤ i + 12) by omega, show 12 ≤ i + 12 by omega])
  · exact extract_field_eq (s := 15) (k := 5) (by omega) (by omega) hrs1 (fun i h => by
      rw [tb_encodeS _ _ _ _ _ (by omega)]
      simp [show ¬(25 ≤ i + 15) by omega, show ¬(20 ≤ i + 15) by omega, show 15 ≤ i + 15 by omega])
  · exact extract_field_eq (s := 20) (k := 5) (by omega) (by omega) hrs2 (fun i h => by
      rw [tb_encodeS _ _ _ _ _ (by omega)]
      simp [show ¬(25 ≤ i + 20) by omega, show 20 ≤ i + 20 by omega])
  · apply uint32_eq_of_testBit; intro i hi
    simp only [tb_or, tb_shl _ 5 (by decide) hi, tb_and,
               tb_shr _ 25 (by decide), tb_shr _ 7 (by decide), tb_m7, tb_m5]
    change ((decide (5 ≤ i) && ((encodeS imm rs2 rs1 f3 op).toNat.testBit (i - 5 + 25) && decide (i - 5 < 7))) ||
            ((encodeS imm rs2 rs1 f3 op).toNat.testBit (i + 7) && decide (i < 5))) = imm.toNat.testBit i
    by_cases h5 : i < 5
    · simp only [h5, show ¬(5 ≤ i) by omega, decide_false, decide_true, Bool.false_and, Bool.false_or, Bool.and_true]
      rw [tb_encodeS _ _ _ _ _ (by omega)]
      simp [show ¬(25 ≤ i + 7) by omega, show ¬(20 ≤ i + 7) by omega,
            show ¬(15 ≤ i + 7) by omega, show ¬(12 ≤ i + 7) by omega, show 7 ≤ i + 7 by omega]
    · by_cases h12 : i < 12
      · simp only [h5, show 5 ≤ i by omega, show i - 5 < 7 by omega, decide_true, decide_false,
                   Bool.true_and, Bool.and_true, Bool.and_false, Bool.or_false]
        rw [tb_encodeS _ _ _ _ _ (by omega)]
        simp [show 25 ≤ i - 5 + 25 by omega, show i - 5 + 25 - 20 = i by omega]
      · simp [h5, show ¬(i - 5 < 7) by omega, tb_lt i (k := 12) himm (by omega)]

private theorem decode_encodeB (imm rs2 rs1 f3 op : UInt32)
    (himm : imm.toNat < 8192) (heven : imm.toNat % 2 = 0)
    (hrs2 : rs2.toNat < 32) (hrs1 : rs1.toNat < 32)
    (hf3 : f3.toNat < 8) (hop : op.toNat < 128) :
    let w := encodeB imm rs2 rs1 f3 op
    (w &&& 0x7F = op) ∧
    ((w >>> 12) &&& 0x7 = f3) ∧
    ((w >>> 15) &&& 0x1F = rs1) ∧
    ((w >>> 20) &&& 0x1F = rs2) ∧
    ((((w >>> 31) &&& 0x1) <<< 12) ||| (((w >>> 7) &&& 0x1) <<< 11) |||
     (((w >>> 25) &&& 0x3F) <<< 5) ||| (((w >>> 8) &&& 0xF) <<< 1) = imm) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply uint32_eq_of_testBit; intro i hi
    rw [tb_and, tb_m7, tb_encodeB _ _ _ _ _ hi]
    by_cases h : i < 7
    · simp [h, show i ≠ 31 by omega, show ¬(25 ≤ i) by omega, show ¬(20 ≤ i) by omega,
            show ¬(15 ≤ i) by omega, show ¬(12 ≤ i) by omega, show ¬(8 ≤ i) by omega,
            show i ≠ 7 by omega]
    · simp [h, tb_lt i (k := 7) hop (by omega)]
  · exact extract_field_eq (s := 12) (k := 3) (by omega) (by omega) hf3 (fun i h => by
      rw [tb_encodeB _ _ _ _ _ (by omega)]
      simp [show i + 12 ≠ 31 by omega, show ¬(25 ≤ i + 12) by omega,
            show ¬(20 ≤ i + 12) by omega, show ¬(15 ≤ i + 12) by omega, show 12 ≤ i + 12 by omega])
  · exact extract_field_eq (s := 15) (k := 5) (by omega) (by omega) hrs1 (fun i h => by
      rw [tb_encodeB _ _ _ _ _ (by omega)]
      simp [show i + 15 ≠ 31 by omega, show ¬(25 ≤ i + 15) by omega,
            show ¬(20 ≤ i + 15) by omega, show 15 ≤ i + 15 by omega])
  · exact extract_field_eq (s := 20) (k := 5) (by omega) (by omega) hrs2 (fun i h => by
      rw [tb_encodeB _ _ _ _ _ (by omega)]
      simp [show i + 20 ≠ 31 by omega, show ¬(25 ≤ i + 20) by omega, show 20 ≤ i + 20 by omega])
  · apply uint32_eq_of_testBit; intro i hi
    simp only [tb_or,
               tb_shl _ 12 (by decide) hi, tb_shl _ 11 (by decide) hi,
               tb_shl _ 5 (by decide) hi, tb_shl _ 1 (by decide) hi,
               tb_and, tb_shr _ 31 (by decide), tb_shr _ 7 (by decide),
               tb_shr _ 25 (by decide), tb_shr _ 8 (by decide), tb_m1, tb_m6, tb_m4]
    change ((((decide (12 ≤ i) && ((encodeB imm rs2 rs1 f3 op).toNat.testBit (i - 12 + 31) && decide (i - 12 < 1))) ||
              (decide (11 ≤ i) && ((encodeB imm rs2 rs1 f3 op).toNat.testBit (i - 11 + 7) && decide (i - 11 < 1)))) ||
              (decide (5 ≤ i) && ((encodeB imm rs2 rs1 f3 op).toNat.testBit (i - 5 + 25) && decide (i - 5 < 6)))) ||
              (decide (1 ≤ i) && ((encodeB imm rs2 rs1 f3 op).toNat.testBit (i - 1 + 8) && decide (i - 1 < 4)))) =
           imm.toNat.testBit i
    by_cases h0 : i = 0
    · subst h0; simp [tb_zero_of_even heven]
    · by_cases h5 : i < 5
      · simp only [show ¬(12 ≤ i) by omega, show ¬(11 ≤ i) by omega, show ¬(5 ≤ i) by omega,
                   show 1 ≤ i by omega, show i - 1 < 4 by omega, decide_false, decide_true,
                   Bool.false_and, Bool.false_or, Bool.true_and, Bool.and_true]
        rw [tb_encodeB _ _ _ _ _ (by omega)]
        simp [show i - 1 + 8 ≠ 31 by omega, show ¬(25 ≤ i - 1 + 8) by omega,
              show ¬(20 ≤ i - 1 + 8) by omega, show ¬(15 ≤ i - 1 + 8) by omega,
              show ¬(12 ≤ i - 1 + 8) by omega, show 8 ≤ i - 1 + 8 by omega,
              show i - 1 + 8 - 7 = i by omega]
      · by_cases h11 : i < 11
        · simp only [show ¬(12 ≤ i) by omega, show ¬(11 ≤ i) by omega, show 5 ≤ i by omega,
                     show i - 5 < 6 by omega, show ¬(i - 1 < 4) by omega, decide_false, decide_true,
                     Bool.false_and, Bool.false_or, Bool.true_and, Bool.and_true, Bool.and_false, Bool.or_false]
          rw [tb_encodeB _ _ _ _ _ (by omega)]
          simp [show i - 5 + 25 ≠ 31 by omega, show 25 ≤ i - 5 + 25 by omega,
                show i - 5 + 25 - 20 = i by omega]
        · by_cases heq11 : i = 11
          · subst heq11
            have hstep : ((((decide (12 ≤ 11) && ((encodeB imm rs2 rs1 f3 op).toNat.testBit (11 - 12 + 31) && decide (11 - 12 < 1))) ||
              (decide (11 ≤ 11) && ((encodeB imm rs2 rs1 f3 op).toNat.testBit (11 - 11 + 7) && decide (11 - 11 < 1)))) ||
              (decide (5 ≤ 11) && ((encodeB imm rs2 rs1 f3 op).toNat.testBit (11 - 5 + 25) && decide (11 - 5 < 6)))) ||
              (decide (1 ≤ 11) && ((encodeB imm rs2 rs1 f3 op).toNat.testBit (11 - 1 + 8) && decide (11 - 1 < 4)))) =
              (encodeB imm rs2 rs1 f3 op).toNat.testBit 7 := by simp
            rw [hstep, tb_encodeB _ _ _ _ _ (by omega)]; simp
          · by_cases heq12 : i = 12
            · subst heq12
              have hstep : ((((decide (12 ≤ 12) && ((encodeB imm rs2 rs1 f3 op).toNat.testBit (12 - 12 + 31) && decide (12 - 12 < 1))) ||
                (decide (11 ≤ 12) && ((encodeB imm rs2 rs1 f3 op).toNat.testBit (12 - 11 + 7) && decide (12 - 11 < 1)))) ||
                (decide (5 ≤ 12) && ((encodeB imm rs2 rs1 f3 op).toNat.testBit (12 - 5 + 25) && decide (12 - 5 < 6)))) ||
                (decide (1 ≤ 12) && ((encodeB imm rs2 rs1 f3 op).toNat.testBit (12 - 1 + 8) && decide (12 - 1 < 4)))) =
                (encodeB imm rs2 rs1 f3 op).toNat.testBit 31 := by simp
              rw [hstep, tb_encodeB _ _ _ _ _ (by omega)]; simp
            · simp [show ¬(i - 12 < 1) by omega, show ¬(i - 11 < 1) by omega,
                    show ¬(i - 5 < 6) by omega, show ¬(i - 1 < 4) by omega,
                    tb_lt i (k := 13) himm (by omega)]

private theorem decode_encodeU (imm rd op : UInt32)
    (hmod : imm.toNat % 4096 = 0) (hrd : rd.toNat < 32) (hop : op.toNat < 128) :
    let w := encodeU imm rd op
    (w &&& 0x7F = op) ∧
    ((w >>> 7) &&& 0x1F = rd) ∧
    (w &&& (0xFFFFF000 : UInt32) = imm) := by
  refine ⟨?_, ?_, ?_⟩
  · apply uint32_eq_of_testBit; intro i hi
    rw [tb_and, tb_m7, tb_encodeU _ _ _ hi]
    by_cases h : i < 7
    · simp [h, show ¬(12 ≤ i) by omega, show ¬(7 ≤ i) by omega]
    · simp [h, tb_lt i (k := 7) hop (by omega)]
  · exact extract_field_eq (s := 7) (k := 5) (by omega) (by omega) hrd (fun i h => by
      rw [tb_encodeU _ _ _ (by omega)]
      simp [show ¬(12 ≤ i + 7) by omega, show 7 ≤ i + 7 by omega])
  · apply uint32_eq_of_testBit; intro i hi
    rw [tb_and, tb_mhi20 hi, tb_encodeU _ _ _ hi]
    by_cases h12 : 12 ≤ i
    · simp [h12]
    · simp [h12, tb_zero_of_mod_4096 (i := i) (by omega) hmod]

private theorem decode_encodeJ (imm rd op : UInt32)
    (himm : imm.toNat < 2097152) (heven : imm.toNat % 2 = 0)
    (hrd : rd.toNat < 32) (hop : op.toNat < 128) :
    let w := encodeJ imm rd op
    (w &&& 0x7F = op) ∧
    ((w >>> 7) &&& 0x1F = rd) ∧
    ((((w >>> 31) &&& 0x1) <<< 20) ||| (((w >>> 12) &&& 0xFF) <<< 12) |||
     (((w >>> 20) &&& 0x1) <<< 11) ||| (((w >>> 21) &&& 0x3FF) <<< 1) = imm) := by
  refine ⟨?_, ?_, ?_⟩
  · apply uint32_eq_of_testBit; intro i hi
    rw [tb_and, tb_m7, tb_encodeJ _ _ _ hi]
    by_cases h : i < 7
    · simp [h, show i ≠ 31 by omega, show ¬(21 ≤ i) by omega, show i ≠ 20 by omega,
            show ¬(12 ≤ i) by omega, show ¬(7 ≤ i) by omega]
    · simp [h, tb_lt i (k := 7) hop (by omega)]
  · exact extract_field_eq (s := 7) (k := 5) (by omega) (by omega) hrd (fun i h => by
      rw [tb_encodeJ _ _ _ (by omega)]
      simp [show i + 7 ≠ 31 by omega, show ¬(21 ≤ i + 7) by omega,
            show i + 7 ≠ 20 by omega, show ¬(12 ≤ i + 7) by omega, show 7 ≤ i + 7 by omega])
  · apply uint32_eq_of_testBit; intro i hi
    simp only [tb_or,
               tb_shl _ 20 (by decide) hi, tb_shl _ 12 (by decide) hi,
               tb_shl _ 11 (by decide) hi, tb_shl _ 1 (by decide) hi,
               tb_and, tb_shr _ 31 (by decide), tb_shr _ 12 (by decide),
               tb_shr _ 20 (by decide), tb_shr _ 21 (by decide), tb_m1, tb_m8, tb_m10]
    change ((((decide (20 ≤ i) && ((encodeJ imm rd op).toNat.testBit (i - 20 + 31) && decide (i - 20 < 1))) ||
              (decide (12 ≤ i) && ((encodeJ imm rd op).toNat.testBit (i - 12 + 12) && decide (i - 12 < 8)))) ||
              (decide (11 ≤ i) && ((encodeJ imm rd op).toNat.testBit (i - 11 + 20) && decide (i - 11 < 1)))) ||
              (decide (1 ≤ i) && ((encodeJ imm rd op).toNat.testBit (i - 1 + 21) && decide (i - 1 < 10)))) =
           imm.toNat.testBit i
    by_cases h0 : i = 0
    · subst h0; simp [tb_zero_of_even heven]
    · by_cases h11 : i < 11
      · simp only [show ¬(20 ≤ i) by omega, show ¬(12 ≤ i) by omega, show ¬(11 ≤ i) by omega,
                   show 1 ≤ i by omega, show i - 1 < 10 by omega, decide_false, decide_true,
                   Bool.false_and, Bool.false_or, Bool.true_and, Bool.and_true]
        rw [tb_encodeJ _ _ _ (by omega)]
        simp [show i - 1 + 21 ≠ 31 by omega, show 21 ≤ i - 1 + 21 by omega,
              show i - 1 + 21 - 20 = i by omega]
      · by_cases heq11 : i = 11
        · subst heq11
          have hstep : ((((decide (20 ≤ 11) && ((encodeJ imm rd op).toNat.testBit (11 - 20 + 31) && decide (11 - 20 < 1))) ||
            (decide (12 ≤ 11) && ((encodeJ imm rd op).toNat.testBit (11 - 12 + 12) && decide (11 - 12 < 8)))) ||
            (decide (11 ≤ 11) && ((encodeJ imm rd op).toNat.testBit (11 - 11 + 20) && decide (11 - 11 < 1)))) ||
            (decide (1 ≤ 11) && ((encodeJ imm rd op).toNat.testBit (11 - 1 + 21) && decide (11 - 1 < 10)))) =
            (encodeJ imm rd op).toNat.testBit 20 := by simp
          rw [hstep, tb_encodeJ _ _ _ (by omega)]; simp
        · by_cases h20 : i < 20
          · simp only [show ¬(20 ≤ i) by omega, show 12 ≤ i by omega, show i - 12 < 8 by omega,
                       show ¬(i - 11 < 1) by omega, show ¬(i - 1 < 10) by omega, decide_false, decide_true,
                       Bool.false_and, Bool.false_or, Bool.true_and, Bool.and_true, Bool.and_false, Bool.or_false]
            rw [tb_encodeJ _ _ _ (by omega)]
            simp [show i - 12 + 12 = i by omega, show i ≠ 31 by omega, show ¬(21 ≤ i) by omega,
                  show i ≠ 20 by omega, show 12 ≤ i by omega]
          · by_cases heq20 : i = 20
            · subst heq20
              have hstep : ((((decide (20 ≤ 20) && ((encodeJ imm rd op).toNat.testBit (20 - 20 + 31) && decide (20 - 20 < 1))) ||
                (decide (12 ≤ 20) && ((encodeJ imm rd op).toNat.testBit (20 - 12 + 12) && decide (20 - 12 < 8)))) ||
                (decide (11 ≤ 20) && ((encodeJ imm rd op).toNat.testBit (20 - 11 + 20) && decide (20 - 11 < 1)))) ||
                (decide (1 ≤ 20) && ((encodeJ imm rd op).toNat.testBit (20 - 1 + 21) && decide (20 - 1 < 10)))) =
                (encodeJ imm rd op).toNat.testBit 31 := by simp
              rw [hstep, tb_encodeJ _ _ _ (by omega)]; simp
            · simp [show ¬(i - 20 < 1) by omega, show ¬(i - 12 < 8) by omega,
                    show ¬(i - 11 < 1) by omega, show ¬(i - 1 < 10) by omega,
                    tb_lt i (k := 21) himm (by omega)]

/-! ### Complete Instruction, Program, and Fetch Round-Trip Theorems -/

private theorem decode_r_case (f7 f3 : UInt32) (rd rs1 rs2 : Reg)
    (hf7 : f7.toNat < 128) (hf3 : f3.toNat < 8)
    (hrd : rd < 32) (hrs1 : rs1 < 32) (hrs2 : rs2 < 32) :
    let w := encodeR f7 (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3 (UInt32.ofNat rd) opReg
    (w &&& 0x7F = opReg) ∧
    (((w >>> 7) &&& 0x1F).toNat = rd) ∧
    ((w >>> 12) &&& 0x7 = f3) ∧
    (((w >>> 15) &&& 0x1F).toNat = rs1) ∧
    (((w >>> 20) &&& 0x1F).toNat = rs2) ∧
    ((w >>> 25) &&& 0x7F = f7) := by
  rcases decode_encodeR f7 (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3 (UInt32.ofNat rd) opReg
    hf7 (reg_ofNat_lt hrs2) (reg_ofNat_lt hrs1) hf3 (reg_ofNat_lt hrd) (by decide)
    with ⟨hop, hrd', hf3', hrs1', hrs2', hf7'⟩
  exact ⟨hop, by rw [hrd', reg_ofNat_toNat hrd], hf3',
         by rw [hrs1', reg_ofNat_toNat hrs1], by rw [hrs2', reg_ofNat_toNat hrs2], hf7'⟩

private theorem decode_i_case (f3 op : UInt32) (rd rs1 : Reg) (imm : UInt32)
    (hf3 : f3.toNat < 8) (hop : op.toNat < 128)
    (hrd : rd < 32) (hrs1 : rs1 < 32) (himm : imm.toNat < 4096) :
    let w := encodeI imm (UInt32.ofNat rs1) f3 (UInt32.ofNat rd) op
    (w &&& 0x7F = op) ∧
    (((w >>> 7) &&& 0x1F).toNat = rd) ∧
    ((w >>> 12) &&& 0x7 = f3) ∧
    (((w >>> 15) &&& 0x1F).toNat = rs1) ∧
    ((w >>> 20) &&& 0xFFF = imm) := by
  rcases decode_encodeI imm (UInt32.ofNat rs1) f3 (UInt32.ofNat rd) op
    himm (reg_ofNat_lt hrs1) hf3 (reg_ofNat_lt hrd) hop
    with ⟨hop', hrd', hf3', hrs1', himm'⟩
  exact ⟨hop', by rw [hrd', reg_ofNat_toNat hrd], hf3', by rw [hrs1', reg_ofNat_toNat hrs1], himm'⟩

private theorem decode_b_case (f3 : UInt32) (rs1 rs2 : Reg) (imm : UInt32)
    (hf3 : f3.toNat < 8) (hrs1 : rs1 < 32) (hrs2 : rs2 < 32)
    (himm : imm.toNat < 8192) (heven : imm.toNat % 2 = 0) :
    let w := encodeB imm (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3 opBranch
    (w &&& 0x7F = opBranch) ∧
    ((w >>> 12) &&& 0x7 = f3) ∧
    (((w >>> 15) &&& 0x1F).toNat = rs1) ∧
    (((w >>> 20) &&& 0x1F).toNat = rs2) ∧
    ((((w >>> 31) &&& 0x1) <<< 12) ||| (((w >>> 7) &&& 0x1) <<< 11) |||
     (((w >>> 25) &&& 0x3F) <<< 5) ||| (((w >>> 8) &&& 0xF) <<< 1) = imm) := by
  rcases decode_encodeB imm (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3 opBranch
    himm heven (reg_ofNat_lt hrs2) (reg_ofNat_lt hrs1) hf3 (by decide)
    with ⟨hop', hf3', hrs1', hrs2', himm'⟩
  exact ⟨hop', hf3', by rw [hrs1', reg_ofNat_toNat hrs1], by rw [hrs2', reg_ofNat_toNat hrs2], himm'⟩

private theorem decode_u_case (op : UInt32) (rd : Reg) (imm : UInt32)
    (hop : op.toNat < 128) (hrd : rd < 32) (hmod : imm.toNat % 4096 = 0) :
    let w := encodeU imm (UInt32.ofNat rd) op
    (w &&& 0x7F = op) ∧
    (((w >>> 7) &&& 0x1F).toNat = rd) ∧
    (w &&& (0xFFFFF000 : UInt32) = imm) := by
  rcases decode_encodeU imm (UInt32.ofNat rd) op hmod (reg_ofNat_lt hrd) hop
    with ⟨hop', hrd', himm'⟩
  exact ⟨hop', by rw [hrd', reg_ofNat_toNat hrd], himm'⟩

/--
  Complete RV32I Instruction Encoder/Decoder Round-Trip Theorem:
  For EVERY well-formed RV32I instruction `i` across all 6 formats (R, I, S, B, U, J),
  `decodeInstr (encodeInstr i) = some i`.
-/
theorem decodeInstr_encodeInstr (i : Instr) (hwf : i.wf) :
    decodeInstr (encodeInstr i) = some i := by
  cases i with
  | add rd rs1 rs2 =>
      rcases hwf with ⟨hrd, hrs1, hrs2⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_r_case f7Base f3AddSub rd rs1 rs2 (by decide) (by decide) hrd hrs1 hrs2 with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [h1, h2, h3, h4, h5, h6]; rfl
  | sub rd rs1 rs2 =>
      rcases hwf with ⟨hrd, hrs1, hrs2⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_r_case f7Alt f3AddSub rd rs1 rs2 (by decide) (by decide) hrd hrs1 hrs2 with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [h1, h2, h3, h4, h5, h6]; rfl
  | sll rd rs1 rs2 =>
      rcases hwf with ⟨hrd, hrs1, hrs2⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_r_case f7Base f3Sll rd rs1 rs2 (by decide) (by decide) hrd hrs1 hrs2 with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [h1, h2, h3, h4, h5, h6]; rfl
  | slt rd rs1 rs2 =>
      rcases hwf with ⟨hrd, hrs1, hrs2⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_r_case f7Base f3Slt rd rs1 rs2 (by decide) (by decide) hrd hrs1 hrs2 with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [h1, h2, h3, h4, h5, h6]; rfl
  | sltu rd rs1 rs2 =>
      rcases hwf with ⟨hrd, hrs1, hrs2⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_r_case f7Base f3Sltu rd rs1 rs2 (by decide) (by decide) hrd hrs1 hrs2 with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [h1, h2, h3, h4, h5, h6]; rfl
  | xor rd rs1 rs2 =>
      rcases hwf with ⟨hrd, hrs1, hrs2⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_r_case f7Base f3Xor rd rs1 rs2 (by decide) (by decide) hrd hrs1 hrs2 with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [h1, h2, h3, h4, h5, h6]; rfl
  | srl rd rs1 rs2 =>
      rcases hwf with ⟨hrd, hrs1, hrs2⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_r_case f7Base f3SrlSra rd rs1 rs2 (by decide) (by decide) hrd hrs1 hrs2 with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [h1, h2, h3, h4, h5, h6]; rfl
  | sra rd rs1 rs2 =>
      rcases hwf with ⟨hrd, hrs1, hrs2⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_r_case f7Alt f3SrlSra rd rs1 rs2 (by decide) (by decide) hrd hrs1 hrs2 with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [h1, h2, h3, h4, h5, h6]; rfl
  | or rd rs1 rs2 =>
      rcases hwf with ⟨hrd, hrs1, hrs2⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_r_case f7Base f3Or rd rs1 rs2 (by decide) (by decide) hrd hrs1 hrs2 with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [h1, h2, h3, h4, h5, h6]; rfl
  | and rd rs1 rs2 =>
      rcases hwf with ⟨hrd, hrs1, hrs2⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_r_case f7Base f3And rd rs1 rs2 (by decide) (by decide) hrd hrs1 hrs2 with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [h1, h2, h3, h4, h5, h6]; rfl
  | addi rd rs1 imm =>
      rcases hwf with ⟨hrd, hrs1, himm⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_i_case f3AddSub opImm rd rs1 imm (by decide) (by decide) hrd hrs1 himm with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | slti rd rs1 imm =>
      rcases hwf with ⟨hrd, hrs1, himm⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_i_case f3Slt opImm rd rs1 imm (by decide) (by decide) hrd hrs1 himm with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | sltiu rd rs1 imm =>
      rcases hwf with ⟨hrd, hrs1, himm⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_i_case f3Sltu opImm rd rs1 imm (by decide) (by decide) hrd hrs1 himm with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | xori rd rs1 imm =>
      rcases hwf with ⟨hrd, hrs1, himm⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_i_case f3Xor opImm rd rs1 imm (by decide) (by decide) hrd hrs1 himm with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | ori rd rs1 imm =>
      rcases hwf with ⟨hrd, hrs1, himm⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_i_case f3Or opImm rd rs1 imm (by decide) (by decide) hrd hrs1 himm with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | andi rd rs1 imm =>
      rcases hwf with ⟨hrd, hrs1, himm⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_i_case f3And opImm rd rs1 imm (by decide) (by decide) hrd hrs1 himm with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | slli rd rs1 shamt =>
      rcases hwf with ⟨hrd, hrs1, hsh⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_encodeR f7Base (UInt32.ofNat shamt) (UInt32.ofNat rs1) f3Sll (UInt32.ofNat rd) opImm
        (by decide) (reg_ofNat_lt hsh) (reg_ofNat_lt hrs1) (by decide) (reg_ofNat_lt hrd) (by decide)
        with ⟨hop, hf3, hf7, hrd', hrs1', hrs2'⟩
      rw [hop, hf3, hf7, hrd', hrs1', hrs2', reg_ofNat_toNat hrd, reg_ofNat_toNat hrs1, reg_ofNat_toNat hsh]; rfl
  | srli rd rs1 shamt =>
      rcases hwf with ⟨hrd, hrs1, hsh⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_encodeR f7Base (UInt32.ofNat shamt) (UInt32.ofNat rs1) f3SrlSra (UInt32.ofNat rd) opImm
        (by decide) (reg_ofNat_lt hsh) (reg_ofNat_lt hrs1) (by decide) (reg_ofNat_lt hrd) (by decide)
        with ⟨hop, hf3, hf7, hrd', hrs1', hrs2'⟩
      rw [hop, hf3, hf7, hrd', hrs1', hrs2', reg_ofNat_toNat hrd, reg_ofNat_toNat hrs1, reg_ofNat_toNat hsh]; rfl
  | srai rd rs1 shamt =>
      rcases hwf with ⟨hrd, hrs1, hsh⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_encodeR f7Alt (UInt32.ofNat shamt) (UInt32.ofNat rs1) f3SrlSra (UInt32.ofNat rd) opImm
        (by decide) (reg_ofNat_lt hsh) (reg_ofNat_lt hrs1) (by decide) (reg_ofNat_lt hrd) (by decide)
        with ⟨hop, hf3, hf7, hrd', hrs1', hrs2'⟩
      rw [hop, hf3, hf7, hrd', hrs1', hrs2', reg_ofNat_toNat hrd, reg_ofNat_toNat hrs1, reg_ofNat_toNat hsh]; rfl
  | lb rd rs1 imm =>
      rcases hwf with ⟨hrd, hrs1, himm⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_i_case f3Byte opLoad rd rs1 imm (by decide) (by decide) hrd hrs1 himm with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | lh rd rs1 imm =>
      rcases hwf with ⟨hrd, hrs1, himm⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_i_case f3Half opLoad rd rs1 imm (by decide) (by decide) hrd hrs1 himm with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | lw rd rs1 imm =>
      rcases hwf with ⟨hrd, hrs1, himm⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_i_case f3Word opLoad rd rs1 imm (by decide) (by decide) hrd hrs1 himm with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | lbu rd rs1 imm =>
      rcases hwf with ⟨hrd, hrs1, himm⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_i_case f3ByteU opLoad rd rs1 imm (by decide) (by decide) hrd hrs1 himm with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | lhu rd rs1 imm =>
      rcases hwf with ⟨hrd, hrs1, himm⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_i_case f3HalfU opLoad rd rs1 imm (by decide) (by decide) hrd hrs1 himm with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | jalr rd rs1 imm =>
      rcases hwf with ⟨hrd, hrs1, himm⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_i_case f3Jalr opJalr rd rs1 imm (by decide) (by decide) hrd hrs1 himm with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | sb rs1 rs2 imm =>
      rcases hwf with ⟨hrs1, hrs2, himm⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_encodeS imm (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Byte opStore
        himm (reg_ofNat_lt hrs2) (reg_ofNat_lt hrs1) (by decide) (by decide)
        with ⟨hop, hf3, hrs1', hrs2', himm'⟩
      rw [hop, hf3, hrs1', hrs2', himm', reg_ofNat_toNat hrs1, reg_ofNat_toNat hrs2]; rfl
  | sh rs1 rs2 imm =>
      rcases hwf with ⟨hrs1, hrs2, himm⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_encodeS imm (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Half opStore
        himm (reg_ofNat_lt hrs2) (reg_ofNat_lt hrs1) (by decide) (by decide)
        with ⟨hop, hf3, hrs1', hrs2', himm'⟩
      rw [hop, hf3, hrs1', hrs2', himm', reg_ofNat_toNat hrs1, reg_ofNat_toNat hrs2]; rfl
  | sw rs1 rs2 imm =>
      rcases hwf with ⟨hrs1, hrs2, himm⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_encodeS imm (UInt32.ofNat rs2) (UInt32.ofNat rs1) f3Word opStore
        himm (reg_ofNat_lt hrs2) (reg_ofNat_lt hrs1) (by decide) (by decide)
        with ⟨hop, hf3, hrs1', hrs2', himm'⟩
      rw [hop, hf3, hrs1', hrs2', himm', reg_ofNat_toNat hrs1, reg_ofNat_toNat hrs2]; rfl
  | beq rs1 rs2 imm =>
      rcases hwf with ⟨hrs1, hrs2, himm, heven⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_b_case f3Beq rs1 rs2 imm (by decide) hrs1 hrs2 himm heven with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | bne rs1 rs2 imm =>
      rcases hwf with ⟨hrs1, hrs2, himm, heven⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_b_case f3Bne rs1 rs2 imm (by decide) hrs1 hrs2 himm heven with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | blt rs1 rs2 imm =>
      rcases hwf with ⟨hrs1, hrs2, himm, heven⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_b_case f3Blt rs1 rs2 imm (by decide) hrs1 hrs2 himm heven with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | bge rs1 rs2 imm =>
      rcases hwf with ⟨hrs1, hrs2, himm, heven⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_b_case f3Bge rs1 rs2 imm (by decide) hrs1 hrs2 himm heven with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | bltu rs1 rs2 imm =>
      rcases hwf with ⟨hrs1, hrs2, himm, heven⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_b_case f3Bltu rs1 rs2 imm (by decide) hrs1 hrs2 himm heven with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | bgeu rs1 rs2 imm =>
      rcases hwf with ⟨hrs1, hrs2, himm, heven⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_b_case f3Bgeu rs1 rs2 imm (by decide) hrs1 hrs2 himm heven with ⟨h1, h2, h3, h4, h5⟩
      rw [h1, h2, h3, h4, h5]; rfl
  | lui rd imm =>
      rcases hwf with ⟨hrd, hmod⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_u_case opLui rd imm (by decide) hrd hmod with ⟨h1, h2, h3⟩
      rw [h1, h2, h3]; rfl
  | auipc rd imm =>
      rcases hwf with ⟨hrd, hmod⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_u_case opAuipc rd imm (by decide) hrd hmod with ⟨h1, h2, h3⟩
      rw [h1, h2, h3]; rfl
  | jal rd imm =>
      rcases hwf with ⟨hrd, himm, heven⟩; unfold encodeInstr decodeInstr; dsimp only
      rcases decode_encodeJ imm (UInt32.ofNat rd) opJal himm heven (reg_ofNat_lt hrd) (by decide)
        with ⟨hop, hrd', himm'⟩
      rw [hop, hrd', himm', reg_ofNat_toNat hrd]; rfl

/-- Program byte-stream round-trip: `decodeProgram (encodeProgram p) = some p`. -/
theorem decodeProgram_encodeProgram (p : List Instr) (hwf : ∀ i ∈ p, i.wf) :
    decodeProgram (encodeProgram p) = some p := by
  induction p with
  | nil => rfl
  | cons i rest ih =>
      have hi : i.wf := hwf i (by simp)
      have hr : ∀ x ∈ rest, x.wf := fun x hx => hwf x (by simp [hx])
      have hstep : encodeProgram (i :: rest) = wordToBytesLE (encodeInstr i) ++ encodeProgram rest := by
        simp [encodeProgram]
      rw [hstep]
      simp only [wordToBytesLE, List.cons_append, List.nil_append]
      unfold decodeProgram
      rw [bytes4ToWordLE_wordToBytesLE, decodeInstr_encodeInstr i hi, ih hr]

theorem encodeProgram_length (p : List Instr) :
    (encodeProgram p).length = p.length * 4 := by
  induction p with
  | nil => rfl
  | cons i rest ih =>
      simp only [encodeProgram, List.flatMap_cons, wordToBytesLE, List.length_append,
                 List.length_cons, List.length_nil] at ih ⊢
      omega

theorem encodeProgram_append (p q : List Instr) :
    encodeProgram (p ++ q) = encodeProgram p ++ encodeProgram q := by
  simp [encodeProgram, List.flatMap_append]

/-- Fetching 4 bytes at byte offset `idx * 4` of `encodeProgram p` recovers `encodeInstr p[idx]`. -/
theorem fetchWordAt_encodeProgram (p : List Instr) (idx : Nat) (h : idx < p.length) :
    fetchWordAt (encodeProgram p) (idx * 4) = some (encodeInstr p[idx]) := by
  induction p generalizing idx with
  | nil => simp at h
  | cons i rest ih =>
      cases idx with
      | zero =>
          have hstep : encodeProgram (i :: rest) = wordToBytesLE (encodeInstr i) ++ encodeProgram rest := by
            simp [encodeProgram]
          rw [hstep]
          simp only [fetchWordAt, wordToBytesLE, List.cons_append, List.nil_append,
                     Nat.zero_mul, Nat.zero_mod, beq_self_eq_true, ↓reduceIte, Nat.zero_add,
                     List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem_cons_zero]
          rw [bytes4ToWordLE_wordToBytesLE]
      | succ k =>
          have hk : k < rest.length := by simp at h; omega
          have hmod : ((k + 1) * 4) % 4 = 0 := by omega
          have hstep : encodeProgram (i :: rest) = wordToBytesLE (encodeInstr i) ++ encodeProgram rest := by
            simp [encodeProgram]
          have hlen4 : (wordToBytesLE (encodeInstr i)).length = 4 := rfl
          have hget : ∀ m, (wordToBytesLE (encodeInstr i) ++ encodeProgram rest)[4 + m]? = (encodeProgram rest)[m]? := by
            intro m
            rw [List.getElem?_append_right (by omega), hlen4]
            have : 4 + m - 4 = m := by omega
            rw [this]
          have h0 : (k + 1) * 4 = 4 + (k * 4) := by omega
          have h1 : (k + 1) * 4 + 1 = 4 + (k * 4 + 1) := by omega
          have h2 : (k + 1) * 4 + 2 = 4 + (k * 4 + 2) := by omega
          have h3 : (k + 1) * 4 + 3 = 4 + (k * 4 + 3) := by omega
          have ihk := ih k hk
          have hmodk : (k * 4) % 4 = 0 := by omega
          simp only [fetchWordAt, hmod, hmodk, beq_self_eq_true, ↓reduceIte] at ihk ⊢
          rw [hstep, h3, h2, h1, h0, hget, hget, hget, hget]
          exact ihk

/-! ### Exact 32-Bit Constant Materialization Arithmetic (`sext12`, `sext13`, `sext21`, `lui` + `addi`) -/

theorem sext12_of_lt_2048 (v : UInt32) (h : v.toNat < 2048) :
    sext12 (v &&& 0xFFF) = v := by
  have hlt11 : v.toNat < 2 ^ 11 := h
  have hmask : v &&& 0xFFF = v := by
    apply uint32_eq_of_testBit; intro i hi
    rw [tb_and, tb_m12]
    by_cases h12 : i < 12
    · simp [h12]
    · simp [h12, tb_lt i hlt11 (by omega)]
  have hbit : (v &&& 0x800) = 0 := by
    apply uint32_eq_of_testBit; intro i hi
    rw [tb_and, tb_bit11]
    by_cases h11 : 11 = i
    · subst h11; simp [tb_lt 11 hlt11 (by omega)]
    · simp [h11]
  unfold sext12
  rw [hmask, hbit]
  simp [hmask]

theorem sext12_of_ge_neg2048 (v : UInt32) (h : v.toNat ≥ 4294965248) :
    sext12 (v &&& 0xFFF) = v := by
  have hlt : v.toNat < 4294967296 := v.toBitVec.isLt
  have h11 : v.toNat.testBit 11 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have : v.toNat / 2048 = 2097151 := by omega
    simp [this]
  have hnz : ((v &&& 0xFFF) &&& 0x800) ≠ 0 := by
    intro hz
    have hb := congrArg (fun x => x.toNat.testBit 11) hz
    rw [tb_and, tb_and, tb_m12, tb_bit11, h11] at hb
    simp at hb
  unfold sext12
  simp only [bne_iff_ne, ne_eq, hnz, not_false_eq_true, ↓reduceIte]
  apply uint32_eq_of_testBit; intro i hi
  rw [tb_or, tb_and, tb_and, tb_m12, tb_mhi20 hi]
  by_cases h12 : i < 12
  · simp [h12, show ¬(12 ≤ i) by omega]
  · have hvi : v.toNat.testBit i = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have h2i : 2 ^ i ≥ 4096 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ i)
      have hpow : 2 ^ i * 2 ^ (32 - i) = 4294967296 := by
        rw [← Nat.pow_add, show i + (32 - i) = 32 by omega]
      have hlo : 2 ^ (32 - i) - 1 ≤ v.toNat / 2 ^ i := by
        apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos i)).mpr
        rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_one, hpow]; omega
      have hhi : v.toNat / 2 ^ i < 2 ^ (32 - i) := by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mpr
        rw [Nat.mul_comm, hpow]; exact hlt
      have hq : v.toNat / 2 ^ i = 2 ^ (32 - i) - 1 := by omega
      rw [hq]
      cases hrem : 32 - i with
      | zero => omega
      | succ m =>
          rw [Nat.pow_succ]
          have : 2 ^ m ≥ 1 := Nat.two_pow_pos m
          have : (2 ^ m * 2 - 1) % 2 = 1 := by omega
          simp [this]
    simp [show 12 ≤ i by omega, hvi]

private theorem uint32_hi20_toNat (x : UInt32) :
    (x &&& (0xFFFFF000 : UInt32)).toNat = (x.toNat / 4096) * 4096 := by
  have hmod : (x &&& (0xFFFFF000 : UInt32)).toNat = (x.toNat / 4096) * 4096 := by
    have hlt : x.toNat < 4294967296 := x.toBitVec.isLt
    have hq : (x.toNat / 4096) * 4096 < 4294967296 := by omega
    have heq : x &&& (0xFFFFF000 : UInt32) = UInt32.ofNat ((x.toNat / 4096) * 4096) := by
      apply uint32_eq_of_testBit; intro i hi
      rw [tb_and, tb_mhi20 hi, uint32_toNat_ofNat_lt hq]
      have hmul : (x.toNat / 4096) * 4096 = (x.toNat / 2 ^ 12) <<< 12 := by
        rw [Nat.shiftLeft_eq]
      rw [hmul, Nat.testBit_shiftLeft]
      by_cases h12 : 12 ≤ i
      · rw [Nat.testBit_div_two_pow, show i - 12 + 12 = i by omega]
        simp [h12]
      · simp [h12]
    rw [heq, uint32_toNat_ofNat_lt hq]
  exact hmod

private theorem uint32_lo12_toNat (x : UInt32) :
    (x &&& 0xFFF).toNat = x.toNat % 4096 := by
  change x.toNat &&& 4095 = _
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 12

/-- Exact 32-bit `lui` + `addi` materialization identity for ALL `v : UInt32`. -/
theorem lui_addi_materialize (v : UInt32) :
    ((v + 0x800) &&& (0xFFFFF000 : UInt32)) + sext12 (v &&& 0xFFF) = v := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (((v + 0x800) &&& (0xFFFFF000 : UInt32)).toNat + (sext12 (v &&& 0xFFF)).toNat) % 4294967296 = v.toNat
  rw [uint32_hi20_toNat (v + 0x800)]
  have hvlt : v.toNat < 4294967296 := v.toBitVec.isLt
  have hloNat := uint32_lo12_toNat v
  have haddNat : (v + 0x800).toNat = (v.toNat + 2048) % 4294967296 := rfl
  by_cases hlow : v.toNat % 4096 < 2048
  · have hsext : sext12 (v &&& 0xFFF) = v &&& 0xFFF := by
      have h1 : (v &&& 0xFFF) &&& 0xFFF = v &&& 0xFFF := by
        apply uint32_eq_of_testBit; intro i hi
        rw [tb_and, tb_and, tb_m12]
        cases v.toNat.testBit i <;> cases decide (i < 12) <;> rfl
      have h2 := sext12_of_lt_2048 (v &&& 0xFFF) (by omega)
      rwa [h1] at h2
    rw [hsext, hloNat, haddNat]
    omega
  · have hsext : (sext12 (v &&& 0xFFF)).toNat = 4294963200 + v.toNat % 4096 := by
      have h11 : v.toNat.testBit 11 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : (v.toNat / 2048) % 2 = 1 := by omega
        simp [this]
      have hnz : ((v &&& 0xFFF) &&& 0x800) ≠ 0 := by
        intro hz
        have hb := congrArg (fun x => x.toNat.testBit 11) hz
        rw [tb_and, tb_and, tb_m12, tb_bit11, h11] at hb
        simp at hb
      unfold sext12
      simp only [bne_iff_ne, ne_eq, hnz, not_false_eq_true, ↓reduceIte]
      have hbound : 4294963200 + v.toNat % 4096 < 4294967296 := by omega
      have heq : ((v &&& 0xFFF) &&& 0xFFF) ||| (0xFFFFF000 : UInt32) =
          UInt32.ofNat (4294963200 + v.toNat % 4096) := by
        apply uint32_eq_of_testBit; intro i hi
        rw [tb_or, tb_and, tb_and, tb_m12, tb_mhi20 hi, uint32_toNat_ofNat_lt hbound]
        have hsplit : 4294963200 + v.toNat % 4096 = ((2 ^ 20 - 1) <<< 12) ||| (v.toNat % 4096) := by
          have hdisj : ((2 ^ 20 - 1) <<< 12) + (v.toNat % 4096) = ((2 ^ 20 - 1) <<< 12) ||| (v.toNat % 4096) := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_or, Nat.testBit_shiftLeft]
            have hadd2 : ((2 ^ 20 - 1) <<< 12) + (v.toNat % 4096) = 2 ^ 12 * (2 ^ 20 - 1) + (v.toNat % 4096) := by
              rw [Nat.shiftLeft_eq, Nat.mul_comm]
            rw [hadd2]
            by_cases hk : k < 12
            · simp only [show ¬(12 ≤ k) by omega, decide_false, Bool.false_and, Bool.false_or]
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
              have hd : (2 ^ 12 * (2 ^ 20 - 1) + v.toNat % 4096) / 2 ^ k =
                        2 ^ (12 - k) * (2 ^ 20 - 1) + (v.toNat % 4096) / 2 ^ k := by
                have h12k : 2 ^ 12 = 2 ^ k * 2 ^ (12 - k) := by
                  rw [← Nat.pow_add, show k + (12 - k) = 12 by omega]
                rw [h12k, Nat.mul_assoc, Nat.mul_add_div (Nat.two_pow_pos k)]
              rw [hd]
              have hev : (2 ^ (12 - k) * (2 ^ 20 - 1)) % 2 = 0 := by
                cases hm : 12 - k with
                | zero => omega
                | succ m => rw [Nat.pow_succ]; omega
              have hmod2 : (2 ^ (12 - k) * (2 ^ 20 - 1) + (v.toNat % 4096) / 2 ^ k) % 2 =
                           ((v.toNat % 4096) / 2 ^ k) % 2 := by
                rw [Nat.add_mod, hev, Nat.zero_add, Nat.mod_mod]
              rw [hmod2]
            · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega : 0 < 4096)) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ k)))]
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_two_pow_sub_one]
              have hdiv : (2 ^ 12 * (2 ^ 20 - 1) + v.toNat % 4096) / 2 ^ k = (2 ^ 20 - 1) / 2 ^ (k - 12) := by
                have hk12 : 2 ^ k = 2 ^ 12 * 2 ^ (k - 12) := by
                  rw [← Nat.pow_add, show 12 + (k - 12) = k by omega]
                rw [hk12, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by omega : 0 < 4096)]
                have hz : v.toNat % 4096 / 4096 = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ (by omega))
                rw [hz, Nat.add_zero]
              rw [hdiv, ← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_two_pow_sub_one]
              simp [show 12 ≤ k by omega]
          exact hdisj
        have hmodtb : (v.toNat % 4096).testBit i = (decide (i < 12) && v.toNat.testBit i) :=
          Nat.testBit_mod_two_pow (x := v.toNat) (j := 12) (i := i)
        rw [hsplit, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hmodtb]
        by_cases h12 : i < 12
        · simp [h12, show ¬(12 ≤ i) by omega]
        · simp [h12, show 12 ≤ i by omega, show i - 12 < 20 by omega]
      rw [heq, uint32_toNat_ofNat_lt hbound]
    rw [hsext, haddNat]
    omega

theorem sext13_of_lt_4096 (v : UInt32) (h : v.toNat < 4096) :
    sext13 v = v := by
  have hlt12 : v.toNat < 2 ^ 12 := h
  have hmask : v &&& 0x1FFF = v := by
    apply uint32_eq_of_testBit; intro i hi
    rw [tb_and, show (0x1FFF : UInt32).toNat.testBit i = decide (i < 13) from Nat.testBit_two_pow_sub_one 13 i]
    by_cases h13 : i < 13
    · simp [h13]
    · simp [h13, tb_lt i hlt12 (by omega)]
  have hbit : v &&& 0x1000 = 0 := by
    apply uint32_eq_of_testBit; intro i hi
    rw [tb_and, show (0x1000 : UInt32).toNat.testBit i = decide (12 = i) from Nat.testBit_two_pow (n := 12)]
    by_cases h12 : 12 = i
    · subst h12; simp [tb_lt 12 hlt12 (by omega)]
    · simp [h12]
  unfold sext13
  rw [hbit]; simp [hmask]

theorem sext21_of_lt_1048576 (v : UInt32) (h : v.toNat < 1048576) :
    sext21 v = v := by
  have hlt20 : v.toNat < 2 ^ 20 := h
  have hmask : v &&& 0x1FFFFF = v := by
    apply uint32_eq_of_testBit; intro i hi
    rw [tb_and, show (0x1FFFFF : UInt32).toNat.testBit i = decide (i < 21) from Nat.testBit_two_pow_sub_one 21 i]
    by_cases h21 : i < 21
    · simp [h21]
    · simp [h21, tb_lt i hlt20 (by omega)]
  have hbit : v &&& 0x100000 = 0 := by
    apply uint32_eq_of_testBit; intro i hi
    rw [tb_and, show (0x100000 : UInt32).toNat.testBit i = decide (20 = i) from Nat.testBit_two_pow (n := 20)]
    by_cases h20 : 20 = i
    · subst h20; simp [tb_lt 20 hlt20 (by omega)]
    · simp [h20]
  unfold sext21
  rw [hbit]; simp [hmask]

theorem sext12_of_lt_2048_direct (v : UInt32) (h : v.toNat < 2048) :
    sext12 v = v := by
  have hlt11 : v.toNat < 2 ^ 11 := h
  have hmask : v &&& 0xFFF = v := by
    apply uint32_eq_of_testBit; intro i hi
    rw [tb_and, tb_m12]
    by_cases h12 : i < 12
    · simp [h12]
    · simp [h12, tb_lt i hlt11 (by omega)]
  have h := sext12_of_lt_2048 v h
  rwa [hmask] at h

end Magnetite.Proofs.Rv32iEncodeRoundTrip
