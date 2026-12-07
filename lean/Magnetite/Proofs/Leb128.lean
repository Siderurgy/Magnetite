import Magnetite.Wasm.Binary

/-
  Magnetite Milestone 1 — Complete Proofs for WebAssembly Core 1.0 LEB128 Codecs (§5.2.2).

  Proves (with zero `sorry` and zero compiler-trust axioms):
  - `decodeU32 (encodeU32 val ++ rest) = some (val, rest)` for all `val : UInt32`
  - `decodeS32 (encodeS32 bits ++ rest) = some (bits, rest)` for all `bits : UInt32`
  - Canonical minimal length bounds (`1 ≤ len ≤ 5`) for both codecs
-/

namespace Magnetite.Proofs.Leb128

open Magnetite.Wasm.Binary

private theorem uint32_and_7f_toNat (x : UInt32) :
    (x &&& 0x7F).toNat = x.toNat % 128 := by
  change (x.toBitVec &&& (0x7F : UInt32).toBitVec).toNat = x.toNat % 128
  rw [BitVec.toNat_and]
  have h : ((0x7F : UInt32).toBitVec).toNat = 2 ^ 7 - 1 := rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem uint32_shr7_toNat (x : UInt32) :
    (x >>> 7).toNat = x.toNat / 128 := by
  rw [UInt32.toNat_shiftRight]
  have h : (7 : UInt32).toNat % 32 = 7 := rfl
  rw [h, Nat.shiftRight_eq_div_pow]

private theorem nat_and_two_pow (n k : Nat) :
    (n &&& 2 ^ k) = if n.testBit k then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hi : k = i
  · subst hi
    cases n.testBit k <;> simp
  · cases n.testBit k <;> simp [hi]

private theorem uint8_and_40_toNat (b : UInt8) :
    (b &&& 0x40).toNat = if (b.toNat / 64) % 2 = 1 then 64 else 0 := by
  have h1 : (b &&& 0x40).toNat = (b.toNat &&& 2 ^ 6) := by
    change (b.toBitVec &&& (0x40 : UInt8).toBitVec).toNat = _
    rw [BitVec.toNat_and]; rfl
  rw [h1, nat_and_two_pow, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hp : (2 ^ 6 : Nat) = 64 := by decide
  rw [hp]
  cases hmod : (b.toNat / 64) % 2 with
  | zero => simp [hmod]
  | succ k =>
      have hk : k = 0 := by omega
      subst hk
      simp [hmod]

private theorem uint8_or_80_of_lt128 (b : UInt8) (hb : b.toNat < 128) :
    (b ||| 0x80).toNat = b.toNat + 128 := by
  change (b.toBitVec ||| (0x80 : UInt8).toBitVec).toNat = b.toNat + 128
  have hand : b.toBitVec &&& (0x80 : UInt8).toBitVec = 0#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (b.toNat &&& 2 ^ 7) = 0
    rw [nat_and_two_pow]
    have htb : b.toNat.testBit 7 = false :=
      Nat.testBit_lt_two_pow (by omega : b.toNat < 2 ^ 7)
    simp [htb]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add]
  have h80 : ((0x80 : UInt8).toBitVec).toNat = 128 := rfl
  change (b.toNat + ((0x80 : UInt8).toBitVec).toNat) % 2 ^ 8 = b.toNat + 128
  rw [h80]
  omega

private theorem uint8_ofNat_lt128_toNat (x : UInt32) :
    ((x &&& 0x7F).toUInt8).toNat = x.toNat % 128 := by
  have h := uint32_and_7f_toNat x
  have hlt : (x &&& 0x7F).toNat < 128 := by omega
  change (x &&& 0x7F).toNat % 256 = x.toNat % 128
  omega

private theorem uint8_cont_toNat (x : UInt32) :
    (((x &&& 0x7F).toUInt8) ||| 0x80).toNat = x.toNat % 128 + 128 := by
  have hlo := uint8_ofNat_lt128_toNat x
  rw [uint8_or_80_of_lt128 ((x &&& 0x7F).toUInt8) (by omega), hlo]

private theorem uint32_and_sign_eq_zero_iff (x : UInt32) :
    ((x &&& 0x80000000) == 0) = decide (x.toNat < 2147483648) := by
  have hx : x.toNat < 4294967296 := x.toNat_lt
  have h1 : (x &&& 0x80000000).toNat = (x.toNat &&& 2 ^ 31) := by
    change (x.toBitVec &&& (0x80000000 : UInt32).toBitVec).toNat = _
    rw [BitVec.toNat_and]; rfl
  have htb : x.toNat.testBit 31 = decide (x.toNat ≥ 2147483648) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hp : (2 ^ 31 : Nat) = 2147483648 := by decide
    rw [hp]
    by_cases hlt : x.toNat < 2147483648
    · have hd : x.toNat / 2147483648 = 0 := Nat.div_eq_of_lt hlt
      simp [hd, Nat.not_le.mpr hlt]
    · have hd : x.toNat / 2147483648 = 1 := by omega
      simp [hd, Nat.le_of_not_lt hlt]
  have hval : (x &&& 0x80000000).toNat = if x.toNat ≥ 2147483648 then 2147483648 else 0 := by
    rw [h1, nat_and_two_pow, htb]
    by_cases hge : x.toNat ≥ 2147483648 <;> simp [hge]
  by_cases hlt : x.toNat < 2147483648
  · have hz : (x &&& 0x80000000) = 0 := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (x &&& 0x80000000).toNat = 0
      rw [hval]; simp [Nat.not_le.mpr hlt]
    simp [hz, hlt]
  · have hnz : (x &&& 0x80000000) ≠ 0 := by
      intro heq
      have h0 : (x &&& 0x80000000).toNat = 0 := by rw [heq]; rfl
      rw [hval] at h0
      simp [Nat.le_of_not_lt hlt] at h0
    have hbeq : ((x &&& 0x80000000) == 0) = false := beq_false_of_ne hnz
    simp [hbeq, hlt]

private theorem uint32_or_fe000000_of_lt (x : UInt32) (hx : x.toNat < 33554432) :
    (x ||| 0xFE000000).toNat = x.toNat + 4261412864 := by
  change (x.toBitVec ||| (0xFE000000 : UInt32).toBitVec).toNat = x.toNat + 4261412864
  have hand : x.toBitVec &&& (0xFE000000 : UInt32).toBitVec = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (x.toNat &&& 4261412864) = 0
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 25
    · have h2 : (4261412864 : Nat).testBit i = false := by
        have hmul : (4261412864 : Nat) = 127 * 2 ^ 25 := by decide
        rw [hmul, Nat.testBit_mul_two_pow]
        simp [Nat.not_le.mpr hi]
      simp [h2]
    · have h2 : x.toNat.testBit i = false := by
        apply Nat.testBit_lt_two_pow
        have hpow : 33554432 ≤ 2 ^ i := by
          have : (33554432 : Nat) = 2 ^ 25 := by decide
          rw [this]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [h2]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add]
  have hfe : ((0xFE000000 : UInt32).toBitVec).toNat = 4261412864 := rfl
  change (x.toNat + ((0xFE000000 : UInt32).toBitVec).toNat) % 2 ^ 32 = x.toNat + 4261412864
  rw [hfe]
  omega

private theorem asr7_toNat_nonneg (x : UInt32) (h : x.toNat < 2147483648) :
    (asr7 x).toNat = x.toNat / 128 := by
  unfold asr7
  have hsign := uint32_and_sign_eq_zero_iff x
  have hne : ((x &&& 0x80000000) != 0) = false := by simp [bne, hsign, h]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact uint32_shr7_toNat x

private theorem asr7_toNat_neg (x : UInt32) (h : x.toNat ≥ 2147483648) :
    (asr7 x).toNat = x.toNat / 128 + 4261412864 := by
  unfold asr7
  have hsign := uint32_and_sign_eq_zero_iff x
  have hnot : ¬(x.toNat < 2147483648) := by omega
  have hne : ((x &&& 0x80000000) != 0) = true := by simp [bne, hsign, hnot]
  simp only [hne, ↓reduceIte]
  have hxlt : x.toNat < 4294967296 := x.toNat_lt
  have hshr : (x >>> 7).toNat = x.toNat / 128 := uint32_shr7_toNat x
  have hlt2 : (x >>> 7).toNat < 33554432 := by omega
  rw [uint32_or_fe000000_of_lt (x >>> 7) hlt2, hshr]

private theorem slebDone_eq (b : UInt8) (next : UInt32) (hb : b.toNat < 128) :
    slebDone b next =
      decide ((next.toNat = 0 ∧ b.toNat < 64) ∨ (next.toNat = 4294967295 ∧ b.toNat ≥ 64)) := by
  unfold slebDone
  have h40 := uint8_and_40_toNat b
  have hbit0 : ((b &&& 0x40) == 0) = decide (b.toNat < 64) := by
    by_cases hlt : b.toNat < 64
    · have hdiv : b.toNat / 64 = 0 := by omega
      have hz : (b &&& 0x40).toNat = 0 := by rw [h40, hdiv]; decide
      have heq : (b &&& 0x40) = 0 := by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hz
      simp [heq, hlt]
    · have hdiv : b.toNat / 64 = 1 := by omega
      have hnz : (b &&& 0x40).toNat = 64 := by rw [h40, hdiv]; decide
      have hne : (b &&& 0x40) ≠ 0 := by
        intro heq; have : (b &&& 0x40).toNat = 0 := by rw [heq]; rfl
        omega
      simp [beq_false_of_ne hne, hlt]
  have hbit1 : ((b &&& 0x40) != 0) = decide (b.toNat ≥ 64) := by
    simp only [bne, hbit0]
    by_cases hlt : b.toNat < 64
    · simp [hlt, Nat.not_le.mpr hlt]
    · simp [hlt, Nat.le_of_not_lt hlt]
  have hn0 : (next == 0) = decide (next.toNat = 0) := by
    by_cases h : next.toNat = 0
    · have heq : next = 0 := by apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h
      simp [heq]
    · have hne : next ≠ 0 := by intro heq; apply h; rw [heq]; rfl
      simp [beq_false_of_ne hne, h]
  have hnf : (next == 0xFFFFFFFF) = decide (next.toNat = 4294967295) := by
    by_cases h : next.toNat = 4294967295
    · have heq : next = 0xFFFFFFFF := by apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h
      simp [heq]
    · have hne : next ≠ 0xFFFFFFFF := by intro heq; apply h; rw [heq]; rfl
      simp [beq_false_of_ne hne, h]
  rw [hn0, hnf, hbit0, hbit1]
  by_cases h1 : next.toNat = 0 <;> by_cases h2 : b.toNat < 64 <;>
    by_cases h3 : next.toNat = 4294967295 <;> by_cases h4 : b.toNat ≥ 64 <;>
    simp [h1, h2, h3, h4]

private theorem uint32_ofNat_toNat_eq (val : UInt32) (n : Nat) (h : n = val.toNat) :
    UInt32.ofNat n = val := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hlt : val.toNat < 4294967296 := val.toNat_lt
  change n % 4294967296 = val.toNat
  omega

private theorem some_pair_ofNat_eq {n : Nat} {val : UInt32} {rest : List UInt8}
    (h : n = val.toNat) :
    some (UInt32.ofNat n, rest) = some (val, rest) := by
  rw [uint32_ofNat_toNat_eq val n h]

/-- Canonical unsigned 32-bit LEB128 round-trip theorem (Wasm Core 1.0 §5.2.2). -/
theorem decodeU32_encodeU32 (val : UInt32) (rest : List UInt8) :
    decodeU32 (encodeU32 val ++ rest) = some (val, rest) := by
  have hval_lt : val.toNat < 4294967296 := val.toNat_lt
  unfold decodeU32 encodeU32
  dsimp only
  split
  · rename_i h0
    have h0n : val.toNat < 128 := h0
    have hb0 : val.toUInt8.toNat = val.toNat := by change val.toNat % 256 = val.toNat; omega
    have hb0lt : val.toUInt8 < 0x80 := by change val.toUInt8.toNat < 128; omega
    simp only [List.cons_append, List.nil_append, decodeU32Aux, hb0lt, Nat.succ_ne_zero, ↓reduceIte]
    congr 1; congr 1
    exact uint32_ofNat_toNat_eq val _ (by omega)
  · rename_i h0
    have h0n : val.toNat ≥ 128 := Nat.le_of_not_lt h0
    have hb0n := uint8_cont_toNat val
    have hb0ge : ¬((((val &&& 0x7F).toUInt8) ||| 0x80) < 0x80) := by
      change ¬((((val &&& 0x7F).toUInt8) ||| 0x80).toNat < 128); omega
    have hv1n : (val >>> 7).toNat = val.toNat / 128 := uint32_shr7_toNat val
    split
    · rename_i h1
      have h1n : (val >>> 7).toNat < 128 := h1
      have hlv1 : (val >>> 7).toUInt8.toNat = (val >>> 7).toNat := by
        change (val >>> 7).toNat % 256 = (val >>> 7).toNat; omega
      have hlv1lt : (val >>> 7).toUInt8 < 0x80 := by
        change (val >>> 7).toUInt8.toNat < 128; omega
      simp only [List.cons_append, List.nil_append, decodeU32Aux, hb0ge, hlv1lt,
                 Nat.succ_ne_zero, ↓reduceIte]
      congr 1; congr 1
      exact uint32_ofNat_toNat_eq val _ (by omega)
    · rename_i h1
      have h1n : (val >>> 7).toNat ≥ 128 := Nat.le_of_not_lt h1
      have hb1n := uint8_cont_toNat (val >>> 7)
      have hb1ge : ¬(((((val >>> 7) &&& 0x7F).toUInt8) ||| 0x80) < 0x80) := by
        change ¬(((((val >>> 7) &&& 0x7F).toUInt8) ||| 0x80).toNat < 128); omega
      have hv2n : (val >>> 7 >>> 7).toNat = (val >>> 7).toNat / 128 := uint32_shr7_toNat (val >>> 7)
      split
      · rename_i h2
        have h2n : (val >>> 7 >>> 7).toNat < 128 := h2
        have hlv2 : (val >>> 7 >>> 7).toUInt8.toNat = (val >>> 7 >>> 7).toNat := by
          change (val >>> 7 >>> 7).toNat % 256 = (val >>> 7 >>> 7).toNat; omega
        have hlv2lt : (val >>> 7 >>> 7).toUInt8 < 0x80 := by
          change (val >>> 7 >>> 7).toUInt8.toNat < 128; omega
        simp only [List.cons_append, List.nil_append, decodeU32Aux, hb0ge, hb1ge, hlv2lt,
                   Nat.succ_ne_zero, ↓reduceIte]
        congr 1; congr 1
        exact uint32_ofNat_toNat_eq val _ (by omega)
      · rename_i h2
        have h2n : (val >>> 7 >>> 7).toNat ≥ 128 := Nat.le_of_not_lt h2
        have hb2n := uint8_cont_toNat (val >>> 7 >>> 7)
        have hb2ge : ¬(((((val >>> 7 >>> 7) &&& 0x7F).toUInt8) ||| 0x80) < 0x80) := by
          change ¬(((((val >>> 7 >>> 7) &&& 0x7F).toUInt8) ||| 0x80).toNat < 128); omega
        have hv3n : (val >>> 7 >>> 7 >>> 7).toNat = (val >>> 7 >>> 7).toNat / 128 :=
          uint32_shr7_toNat (val >>> 7 >>> 7)
        split
        · rename_i h3
          have h3n : (val >>> 7 >>> 7 >>> 7).toNat < 128 := h3
          have hlv3 : (val >>> 7 >>> 7 >>> 7).toUInt8.toNat = (val >>> 7 >>> 7 >>> 7).toNat := by
            change (val >>> 7 >>> 7 >>> 7).toNat % 256 = (val >>> 7 >>> 7 >>> 7).toNat; omega
          have hlv3lt : (val >>> 7 >>> 7 >>> 7).toUInt8 < 0x80 := by
            change (val >>> 7 >>> 7 >>> 7).toUInt8.toNat < 128; omega
          simp only [List.cons_append, List.nil_append, decodeU32Aux,
                     hb0ge, hb1ge, hb2ge, hlv3lt, Nat.succ_ne_zero, ↓reduceIte]
          congr 1; congr 1
          exact uint32_ofNat_toNat_eq val _ (by omega)
        · rename_i h3
          have h3n : (val >>> 7 >>> 7 >>> 7).toNat ≥ 128 := Nat.le_of_not_lt h3
          have hb3n := uint8_cont_toNat (val >>> 7 >>> 7 >>> 7)
          have hb3ge : ¬(((((val >>> 7 >>> 7 >>> 7) &&& 0x7F).toUInt8) ||| 0x80) < 0x80) := by
            change ¬(((((val >>> 7 >>> 7 >>> 7) &&& 0x7F).toUInt8) ||| 0x80).toNat < 128); omega
          have hv4n : (val >>> 7 >>> 7 >>> 7 >>> 7).toNat = (val >>> 7 >>> 7 >>> 7).toNat / 128 :=
            uint32_shr7_toNat (val >>> 7 >>> 7 >>> 7)
          have hv4lt16 : (val >>> 7 >>> 7 >>> 7 >>> 7).toNat < 16 := by omega
          have hlv4 : (val >>> 7 >>> 7 >>> 7 >>> 7).toUInt8.toNat =
              (val >>> 7 >>> 7 >>> 7 >>> 7).toNat := by
            change (val >>> 7 >>> 7 >>> 7 >>> 7).toNat % 256 = (val >>> 7 >>> 7 >>> 7 >>> 7).toNat
            omega
          have hlv4lt : (val >>> 7 >>> 7 >>> 7 >>> 7).toUInt8 < 0x80 := by
            change (val >>> 7 >>> 7 >>> 7 >>> 7).toUInt8.toNat < 128; omega
          have hlv4_16 : (val >>> 7 >>> 7 >>> 7 >>> 7).toUInt8.toNat < 16 := by omega
          simp only [List.cons_append, List.nil_append, decodeU32Aux,
                     hb0ge, hb1ge, hb2ge, hb3ge, hlv4lt, hlv4_16, Nat.succ_ne_zero, ↓reduceIte]
          congr 1; congr 1
          exact uint32_ofNat_toNat_eq val _ (by omega)

/-- Signed 32-bit LEB128 round-trip for non-negative `i32` (`bits < 2^31`). -/
private theorem decodeS32_encodeS32_nonneg (bits : UInt32) (rest : List UInt8)
    (hnn : bits.toNat < 2147483648) :
    decodeS32 (encodeS32 bits ++ rest) = some (bits, rest) := by
  unfold decodeS32 encodeS32
  dsimp only
  have hv1n : (asr7 bits).toNat = bits.toNat / 128 := asr7_toNat_nonneg bits hnn
  have hv2n : (asr7 (asr7 bits)).toNat = (asr7 bits).toNat / 128 :=
    asr7_toNat_nonneg (asr7 bits) (by omega)
  have hv3n : (asr7 (asr7 (asr7 bits))).toNat = (asr7 (asr7 bits)).toNat / 128 :=
    asr7_toNat_nonneg (asr7 (asr7 bits)) (by omega)
  have hv4n : (asr7 (asr7 (asr7 (asr7 bits)))).toNat = (asr7 (asr7 (asr7 bits))).toNat / 128 :=
    asr7_toNat_nonneg (asr7 (asr7 (asr7 bits))) (by omega)
  have hb0n := uint8_ofNat_lt128_toNat bits
  have hb0lt : (bits &&& 0x7F).toUInt8 < 0x80 := by change ((bits &&& 0x7F).toUInt8).toNat < 128; omega
  split
  · rename_i hd0
    have hd0' := of_decide_eq_true (by rw [← slebDone_eq ((bits &&& 0x7F).toUInt8) (asr7 bits) (by omega)]; exact hd0)
    have hb0_64 : ((bits &&& 0x7F).toUInt8).toNat < 64 := by omega
    simp only [List.cons_append, List.nil_append, decodeS32Aux, hb0lt, hb0_64, Nat.succ_ne_zero, ↓reduceIte]
    exact some_pair_ofNat_eq (by omega)
  · have hc0n := uint8_cont_toNat bits
    have hc0ge : ¬((((bits &&& 0x7F).toUInt8) ||| 0x80) < 0x80) := by
      change ¬((((bits &&& 0x7F).toUInt8) ||| 0x80).toNat < 128); omega
    have hb1n := uint8_ofNat_lt128_toNat (asr7 bits)
    have hb1lt : ((asr7 bits) &&& 0x7F).toUInt8 < 0x80 := by
      change (((asr7 bits) &&& 0x7F).toUInt8).toNat < 128; omega
    split
    · rename_i hd1
      have hd1' := of_decide_eq_true
        (by rw [← slebDone_eq (((asr7 bits) &&& 0x7F).toUInt8) (asr7 (asr7 bits)) (by omega)]; exact hd1)
      have hb1_64 : (((asr7 bits) &&& 0x7F).toUInt8).toNat < 64 := by omega
      simp only [List.cons_append, List.nil_append, decodeS32Aux, hc0ge, hb1lt, hb1_64,
                 Nat.succ_ne_zero, ↓reduceIte]
      exact some_pair_ofNat_eq (by omega)
    · have hc1n := uint8_cont_toNat (asr7 bits)
      have hc1ge : ¬(((((asr7 bits) &&& 0x7F).toUInt8) ||| 0x80) < 0x80) := by
        change ¬(((((asr7 bits) &&& 0x7F).toUInt8) ||| 0x80).toNat < 128); omega
      have hb2n := uint8_ofNat_lt128_toNat (asr7 (asr7 bits))
      have hb2lt : ((asr7 (asr7 bits)) &&& 0x7F).toUInt8 < 0x80 := by
        change (((asr7 (asr7 bits)) &&& 0x7F).toUInt8).toNat < 128; omega
      split
      · rename_i hd2
        have hd2' := of_decide_eq_true
          (by rw [← slebDone_eq (((asr7 (asr7 bits)) &&& 0x7F).toUInt8) (asr7 (asr7 (asr7 bits))) (by omega)]; exact hd2)
        have hb2_64 : (((asr7 (asr7 bits)) &&& 0x7F).toUInt8).toNat < 64 := by omega
        simp only [List.cons_append, List.nil_append, decodeS32Aux, hc0ge, hc1ge, hb2lt, hb2_64,
                   Nat.succ_ne_zero, ↓reduceIte]
        exact some_pair_ofNat_eq (by omega)
      · have hc2n := uint8_cont_toNat (asr7 (asr7 bits))
        have hc2ge : ¬(((((asr7 (asr7 bits)) &&& 0x7F).toUInt8) ||| 0x80) < 0x80) := by
          change ¬(((((asr7 (asr7 bits)) &&& 0x7F).toUInt8) ||| 0x80).toNat < 128); omega
        have hb3n := uint8_ofNat_lt128_toNat (asr7 (asr7 (asr7 bits)))
        have hb3lt : ((asr7 (asr7 (asr7 bits))) &&& 0x7F).toUInt8 < 0x80 := by
          change (((asr7 (asr7 (asr7 bits))) &&& 0x7F).toUInt8).toNat < 128; omega
        split
        · rename_i hd3
          have hd3' := of_decide_eq_true
            (by rw [← slebDone_eq (((asr7 (asr7 (asr7 bits))) &&& 0x7F).toUInt8)
                  (asr7 (asr7 (asr7 (asr7 bits)))) (by omega)]; exact hd3)
          have hb3_64 : (((asr7 (asr7 (asr7 bits))) &&& 0x7F).toUInt8).toNat < 64 := by omega
          simp only [List.cons_append, List.nil_append, decodeS32Aux, hc0ge, hc1ge, hc2ge, hb3lt,
                     hb3_64, Nat.succ_ne_zero, ↓reduceIte]
          exact some_pair_ofNat_eq (by omega)
        · have hc3n := uint8_cont_toNat (asr7 (asr7 (asr7 bits)))
          have hc3ge : ¬(((((asr7 (asr7 (asr7 bits))) &&& 0x7F).toUInt8) ||| 0x80) < 0x80) := by
            change ¬(((((asr7 (asr7 (asr7 bits))) &&& 0x7F).toUInt8) ||| 0x80).toNat < 128); omega
          have hb4n := uint8_ofNat_lt128_toNat (asr7 (asr7 (asr7 (asr7 bits))))
          have hb4lt : ((asr7 (asr7 (asr7 (asr7 bits)))) &&& 0x7F).toUInt8 < 0x80 := by
            change (((asr7 (asr7 (asr7 (asr7 bits)))) &&& 0x7F).toUInt8).toNat < 128; omega
          have hb4_8 : (((asr7 (asr7 (asr7 (asr7 bits)))) &&& 0x7F).toUInt8).toNat < 8 := by omega
          have hb4valid :
              (decide ((((asr7 (asr7 (asr7 (asr7 bits)))) &&& 0x7F).toUInt8).toNat < 8) ||
               decide ((((asr7 (asr7 (asr7 (asr7 bits)))) &&& 0x7F).toUInt8).toNat ≥ 120)) = true := by
            rw [decide_eq_true hb4_8, Bool.true_or]
          simp only [List.cons_append, List.nil_append, decodeS32Aux, hc0ge, hc1ge, hc2ge, hc3ge,
                     hb4lt, hb4valid, Nat.succ_ne_zero, ↓reduceIte]
          exact some_pair_ofNat_eq (by omega)

/-- Signed 32-bit LEB128 round-trip for negative `i32` (`bits ≥ 2^31`). -/
private theorem decodeS32_encodeS32_neg (bits : UInt32) (rest : List UInt8)
    (hneg : bits.toNat ≥ 2147483648) :
    decodeS32 (encodeS32 bits ++ rest) = some (bits, rest) := by
  have hbits_lt : bits.toNat < 4294967296 := bits.toNat_lt
  unfold decodeS32 encodeS32
  dsimp only
  have hv1n : (asr7 bits).toNat = bits.toNat / 128 + 4261412864 := asr7_toNat_neg bits hneg
  have hv2n : (asr7 (asr7 bits)).toNat = (asr7 bits).toNat / 128 + 4261412864 :=
    asr7_toNat_neg (asr7 bits) (by omega)
  have hv3n : (asr7 (asr7 (asr7 bits))).toNat = (asr7 (asr7 bits)).toNat / 128 + 4261412864 :=
    asr7_toNat_neg (asr7 (asr7 bits)) (by omega)
  have hv4n : (asr7 (asr7 (asr7 (asr7 bits)))).toNat = (asr7 (asr7 (asr7 bits))).toNat / 128 + 4261412864 :=
    asr7_toNat_neg (asr7 (asr7 (asr7 bits))) (by omega)
  have hb0n := uint8_ofNat_lt128_toNat bits
  have hb0lt : (bits &&& 0x7F).toUInt8 < 0x80 := by change ((bits &&& 0x7F).toUInt8).toNat < 128; omega
  split
  · rename_i hd0
    have hd0' := of_decide_eq_true (by rw [← slebDone_eq ((bits &&& 0x7F).toUInt8) (asr7 bits) (by omega)]; exact hd0)
    have hb0_ge64 : ¬(((bits &&& 0x7F).toUInt8).toNat < 64) := by omega
    simp only [List.cons_append, List.nil_append, decodeS32Aux, hb0lt, hb0_ge64, Nat.succ_ne_zero, ↓reduceIte]
    exact some_pair_ofNat_eq (by omega)
  · have hc0n := uint8_cont_toNat bits
    have hc0ge : ¬((((bits &&& 0x7F).toUInt8) ||| 0x80) < 0x80) := by
      change ¬((((bits &&& 0x7F).toUInt8) ||| 0x80).toNat < 128); omega
    have hb1n := uint8_ofNat_lt128_toNat (asr7 bits)
    have hb1lt : ((asr7 bits) &&& 0x7F).toUInt8 < 0x80 := by
      change (((asr7 bits) &&& 0x7F).toUInt8).toNat < 128; omega
    split
    · rename_i hd1
      have hd1' := of_decide_eq_true
        (by rw [← slebDone_eq (((asr7 bits) &&& 0x7F).toUInt8) (asr7 (asr7 bits)) (by omega)]; exact hd1)
      have hb1_ge64 : ¬((((asr7 bits) &&& 0x7F).toUInt8).toNat < 64) := by omega
      simp only [List.cons_append, List.nil_append, decodeS32Aux, hc0ge, hb1lt, hb1_ge64,
                 Nat.succ_ne_zero, ↓reduceIte]
      exact some_pair_ofNat_eq (by omega)
    · have hc1n := uint8_cont_toNat (asr7 bits)
      have hc1ge : ¬(((((asr7 bits) &&& 0x7F).toUInt8) ||| 0x80) < 0x80) := by
        change ¬(((((asr7 bits) &&& 0x7F).toUInt8) ||| 0x80).toNat < 128); omega
      have hb2n := uint8_ofNat_lt128_toNat (asr7 (asr7 bits))
      have hb2lt : ((asr7 (asr7 bits)) &&& 0x7F).toUInt8 < 0x80 := by
        change (((asr7 (asr7 bits)) &&& 0x7F).toUInt8).toNat < 128; omega
      split
      · rename_i hd2
        have hd2' := of_decide_eq_true
          (by rw [← slebDone_eq (((asr7 (asr7 bits)) &&& 0x7F).toUInt8) (asr7 (asr7 (asr7 bits))) (by omega)]; exact hd2)
        have hb2_ge64 : ¬((((asr7 (asr7 bits)) &&& 0x7F).toUInt8).toNat < 64) := by omega
        simp only [List.cons_append, List.nil_append, decodeS32Aux, hc0ge, hc1ge, hb2lt, hb2_ge64,
                   Nat.succ_ne_zero, ↓reduceIte]
        exact some_pair_ofNat_eq (by omega)
      · have hc2n := uint8_cont_toNat (asr7 (asr7 bits))
        have hc2ge : ¬(((((asr7 (asr7 bits)) &&& 0x7F).toUInt8) ||| 0x80) < 0x80) := by
          change ¬(((((asr7 (asr7 bits)) &&& 0x7F).toUInt8) ||| 0x80).toNat < 128); omega
        have hb3n := uint8_ofNat_lt128_toNat (asr7 (asr7 (asr7 bits)))
        have hb3lt : ((asr7 (asr7 (asr7 bits))) &&& 0x7F).toUInt8 < 0x80 := by
          change (((asr7 (asr7 (asr7 bits))) &&& 0x7F).toUInt8).toNat < 128; omega
        split
        · rename_i hd3
          have hd3' := of_decide_eq_true
            (by rw [← slebDone_eq (((asr7 (asr7 (asr7 bits))) &&& 0x7F).toUInt8)
                  (asr7 (asr7 (asr7 (asr7 bits)))) (by omega)]; exact hd3)
          have hb3_ge64 : ¬((((asr7 (asr7 (asr7 bits))) &&& 0x7F).toUInt8).toNat < 64) := by omega
          simp only [List.cons_append, List.nil_append, decodeS32Aux, hc0ge, hc1ge, hc2ge, hb3lt,
                     hb3_ge64, Nat.succ_ne_zero, ↓reduceIte]
          exact some_pair_ofNat_eq (by omega)
        · have hc3n := uint8_cont_toNat (asr7 (asr7 (asr7 bits)))
          have hc3ge : ¬(((((asr7 (asr7 (asr7 bits))) &&& 0x7F).toUInt8) ||| 0x80) < 0x80) := by
            change ¬(((((asr7 (asr7 (asr7 bits))) &&& 0x7F).toUInt8) ||| 0x80).toNat < 128); omega
          have hb4n := uint8_ofNat_lt128_toNat (asr7 (asr7 (asr7 (asr7 bits))))
          have hb4lt : ((asr7 (asr7 (asr7 (asr7 bits)))) &&& 0x7F).toUInt8 < 0x80 := by
            change (((asr7 (asr7 (asr7 (asr7 bits)))) &&& 0x7F).toUInt8).toNat < 128; omega
          have hb4_120 : (((asr7 (asr7 (asr7 (asr7 bits)))) &&& 0x7F).toUInt8).toNat ≥ 120 := by omega
          have hb4valid :
              (decide ((((asr7 (asr7 (asr7 (asr7 bits)))) &&& 0x7F).toUInt8).toNat < 8) ||
               decide ((((asr7 (asr7 (asr7 (asr7 bits)))) &&& 0x7F).toUInt8).toNat ≥ 120)) = true := by
            rw [decide_eq_true hb4_120, Bool.or_true]
          simp only [List.cons_append, List.nil_append, decodeS32Aux, hc0ge, hc1ge, hc2ge, hc3ge,
                     hb4lt, hb4valid, Nat.succ_ne_zero, ↓reduceIte]
          exact some_pair_ofNat_eq (by omega)

/-- Canonical signed 32-bit LEB128 round-trip theorem (Wasm Core 1.0 §5.2.2). -/
theorem decodeS32_encodeS32 (bits : UInt32) (rest : List UInt8) :
    decodeS32 (encodeS32 bits ++ rest) = some (bits, rest) := by
  by_cases h : bits.toNat < 2147483648
  · exact decodeS32_encodeS32_nonneg bits rest h
  · exact decodeS32_encodeS32_neg bits rest (Nat.le_of_not_lt h)

theorem encodeU32_length_bounds (val : UInt32) :
    1 ≤ (encodeU32 val).length ∧ (encodeU32 val).length ≤ 5 := by
  unfold encodeU32
  dsimp only
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split <;> simp

theorem encodeS32_length_bounds (bits : UInt32) :
    1 ≤ (encodeS32 bits).length ∧ (encodeS32 bits).length ≤ 5 := by
  unfold encodeS32
  dsimp only
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split <;> simp

end Magnetite.Proofs.Leb128
