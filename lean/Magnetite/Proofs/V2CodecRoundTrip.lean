import Magnetite.MiniIRv2.Codec

/-!
# MiniIR v2 Binary Interchange Codec Round-Trip & Fail-Closed Proofs

Proves:
1. `decodeModuleV2_encodeModuleV2`: exact round-trip for every wire-bounded `ModuleV2`
   (`version = miniIrV2Version`, `featureFlags ≤ 1` — only the trap bit is allocated —
   and all `u32` fields and list lengths `< 2^32`).
2. `decodeModuleV2_rejects_unknown_version`: any encoded module with `version ≠ miniIrV2Version`
   fails closed (`none`).
3. `decodeModuleV2_rejects_unknown_feature_flags`: any encoded module with a `featureFlags`
   bit outside `miniIrV2KnownFeatureFlags` fails closed (`none`). The trap-implies-flag rule
   is enforced by `validateModuleV2`, not by the wire decoder.

Zero `sorry`, zero custom axioms.
-/

namespace Magnetite.Proofs.V2CodecRoundTrip

open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.Codec

/-! ### 1. Pure `Nat.testBit` Round-Trip Lemmas for `UInt32` & `UInt64` -/

private theorem u32_ofNat_toNat_lt {n : Nat} (hn : n < 2^32) : (UInt32.ofNat n).toNat = n := by
  change n % 4294967296 = n
  exact Nat.mod_eq_of_lt hn

private theorem uint32_eq_of_testBit {a b : UInt32}
    (h : ∀ i, i < 32 → a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · exact h i hi
  · have hpow : 4294967296 ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toBitVec.isLt hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toBitVec.isLt hpow)]

private theorem uint64_eq_of_testBit {a b : UInt64}
    (h : ∀ i, i < 64 → a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · exact h i hi
  · have hpow : 18446744073709551616 ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 64 ≤ i)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toBitVec.isLt hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toBitVec.isLt hpow)]

private theorem tb32_or (a b : UInt32) (i : Nat) :
    (a ||| b).toNat.testBit i = (a.toNat.testBit i || b.toNat.testBit i) := by
  change (a.toNat ||| b.toNat).testBit i = _
  exact Nat.testBit_or a.toNat b.toNat i

private theorem tb32_shl (a s : UInt32) (hs : s.toNat < 32) {i : Nat} (hi : i < 32) :
    (a <<< s).toNat.testBit i = (decide (s.toNat ≤ i) && a.toNat.testBit (i - s.toNat)) := by
  have h1 : (a <<< s).toNat = (a.toNat <<< (s.toNat % 32)) % 2 ^ 32 := rfl
  rw [h1, Nat.mod_eq_of_lt hs, Nat.testBit_mod_two_pow]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_shiftLeft]

private theorem tb32_byte (v : UInt32) (s : UInt32) (hs : s.toNat < 32) (i : Nat) :
    (((v >>> s) &&& 0xFF).toUInt8.toUInt32).toNat.testBit i =
      (decide (i < 8) && v.toNat.testBit (s.toNat + i)) := by
  have hMod : (((v >>> s) &&& 0xFF).toUInt8.toUInt32).toNat =
      ((v.toNat >>> (s.toNat % 32)) &&& 255) % 256 := by
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8]; rfl
  rw [hMod, Nat.mod_eq_of_lt hs]
  change ((((v.toNat >>> s.toNat) &&& 255) % 2 ^ 8)).testBit i = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hi : i < 8
  · have hff : (255 : Nat).testBit i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [hi, hff]
  · simp [hi]

private theorem u32_le_roundtrip (v : UInt32) :
    ((v &&& 0xFF).toUInt8.toUInt32 |||
     (((v >>> 8) &&& 0xFF).toUInt8.toUInt32 <<< 8) |||
     (((v >>> 16) &&& 0xFF).toUInt8.toUInt32 <<< 16) |||
     (((v >>> 24) &&& 0xFF).toUInt8.toUInt32 <<< 24)) = v := by
  apply uint32_eq_of_testBit
  intro i hi
  have hb0 : ((v &&& 0xFF).toUInt8.toUInt32).toNat.testBit i =
      (decide (i < 8) && v.toNat.testBit i) := by
    have h := tb32_byte v 0 (by decide) i
    simpa [UInt32.shiftRight_zero] using h
  rw [tb32_or, tb32_or, tb32_or, hb0,
      tb32_shl _ 8 (by decide) hi, tb32_shl _ 16 (by decide) hi, tb32_shl _ 24 (by decide) hi,
      tb32_byte v 8 (by decide), tb32_byte v 16 (by decide), tb32_byte v 24 (by decide)]
  change (decide (i < 8) && v.toNat.testBit i ||
      decide (8 ≤ i) && (decide (i - 8 < 8) && v.toNat.testBit (8 + (i - 8))) ||
      decide (16 ≤ i) && (decide (i - 16 < 8) && v.toNat.testBit (16 + (i - 16))) ||
      decide (24 ≤ i) && (decide (i - 24 < 8) && v.toNat.testBit (24 + (i - 24)))) =
      v.toNat.testBit i
  by_cases h1 : i < 8
  · simp [h1, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
  · by_cases h2 : i < 16
    · simp [h1, show 8 ≤ i by omega, show i - 8 < 8 by omega,
        show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show 8 + (i - 8) = i by omega]
    · by_cases h3 : i < 24
      · simp [h1, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
          show 16 ≤ i by omega, show i - 16 < 8 by omega,
          show ¬(24 ≤ i) by omega, show 16 + (i - 16) = i by omega]
      · simp [h1, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
          show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega,
          show 24 ≤ i by omega, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]

private theorem u64_lohi_roundtrip (v : UInt64) :
    ((v &&& 0xFFFFFFFF).toUInt32.toUInt64 ||| ((v >>> 32).toUInt32.toUInt64 <<< 32)) = v := by
  apply uint64_eq_of_testBit
  intro i hi
  have hor : ∀ (a b : UInt64), (a ||| b).toNat.testBit i = (a.toNat.testBit i || b.toNat.testBit i) :=
    fun a b => Nat.testBit_or a.toNat b.toNat i
  rw [hor]
  have hlo : (v &&& 0xFFFFFFFF).toUInt32.toUInt64.toNat.testBit i =
      (decide (i < 32) && v.toNat.testBit i) := by
    have hm : (v &&& 0xFFFFFFFF).toUInt32.toUInt64.toNat =
        (v.toNat &&& (2 ^ 32 - 1)) % 2 ^ 32 := by
      rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]; rfl
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases h : i < 32 <;> simp [h]
  have hhi : ((v >>> 32).toUInt32.toUInt64 <<< 32).toNat.testBit i =
      (decide (32 ≤ i) && v.toNat.testBit i) := by
    have hm : ((v >>> 32).toUInt32.toUInt64 <<< 32).toNat =
        (((v.toNat >>> 32) % 2 ^ 32) <<< 32) % 2 ^ 64 := by
      rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]; rfl
    rw [hm, Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and, Nat.testBit_shiftLeft]
    by_cases h : 32 ≤ i
    · have hsub : i - 32 < 32 := by omega
      simp only [h, decide_true, Bool.true_and, Nat.testBit_mod_two_pow, hsub, Nat.testBit_shiftRight]
      rw [show 32 + (i - 32) = i by omega]
    · simp [h]
  rw [hlo, hhi]
  by_cases h : i < 32
  · simp [h, show ¬(32 ≤ i) by omega]
  · simp [h, show 32 ≤ i by omega]

/-! ### 2. Positional Cursor Helpers (`*_at`) -/

private theorem len_encodeU32LE (v : UInt32) : (encodeU32LE v).length = 4 := rfl
private theorem len_encodeNat32LE (n : Nat) : (encodeNat32LE n).length = 4 := rfl
private theorem len_encodeU64LE (v : UInt64) : (encodeU64LE v).length = 8 := rfl

private theorem readU8_at {bs pre suf : List UInt8} {pos : Nat} {b : UInt8}
    (hbs : bs = pre ++ [b] ++ suf) (hp : pos = pre.length) :
    readU8 bs pos = some (b, pos + 1) := by
  subst hbs; subst hp
  unfold readU8
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem readU32LE_at {bs pre suf : List UInt8} {pos : Nat} {v : UInt32}
    (hbs : bs = pre ++ encodeU32LE v ++ suf) (hp : pos = pre.length) :
    readU32LE bs pos = some (v, pos + 4) := by
  subst hbs; subst hp
  unfold readU32LE encodeU32LE
  have h0 : (pre ++ [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8,
      ((v >>> 16) &&& 0xFF).toUInt8, ((v >>> 24) &&& 0xFF).toUInt8] ++ suf)[pre.length]? =
      some (v &&& 0xFF).toUInt8 := by
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
  have h1 : (pre ++ [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8,
      ((v >>> 16) &&& 0xFF).toUInt8, ((v >>> 24) &&& 0xFF).toUInt8] ++ suf)[pre.length + 1]? =
      some ((v >>> 8) &&& 0xFF).toUInt8 := by
    rw [List.append_assoc, List.getElem?_append_right (by omega)]; simp
  have h2 : (pre ++ [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8,
      ((v >>> 16) &&& 0xFF).toUInt8, ((v >>> 24) &&& 0xFF).toUInt8] ++ suf)[pre.length + 2]? =
      some ((v >>> 16) &&& 0xFF).toUInt8 := by
    rw [List.append_assoc, List.getElem?_append_right (by omega)]; simp
  have h3 : (pre ++ [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8,
      ((v >>> 16) &&& 0xFF).toUInt8, ((v >>> 24) &&& 0xFF).toUInt8] ++ suf)[pre.length + 3]? =
      some ((v >>> 24) &&& 0xFF).toUInt8 := by
    rw [List.append_assoc, List.getElem?_append_right (by omega)]; simp
  rw [h0, h1, h2, h3]
  simp only [u32_le_roundtrip]

private theorem readNat32LE_at {bs pre suf : List UInt8} {pos n : Nat}
    (hbs : bs = pre ++ encodeNat32LE n ++ suf) (hp : pos = pre.length) (hn : n < 2^32) :
    readNat32LE bs pos = some (n, pos + 4) := by
  unfold readNat32LE
  rw [readU32LE_at (v := UInt32.ofNat n) hbs hp]
  simp [u32_ofNat_toNat_lt hn]

private theorem readU64LE_at {bs pre suf : List UInt8} {pos : Nat} {v : UInt64}
    (hbs : bs = pre ++ encodeU64LE v ++ suf) (hp : pos = pre.length) :
    readU64LE bs pos = some (v, pos + 8) := by
  unfold readU64LE
  let lo : UInt32 := (v &&& 0xFFFFFFFF).toUInt32
  let hi : UInt32 := (v >>> 32).toUInt32
  rw [readU32LE_at (pre := pre) (v := lo) (suf := encodeU32LE hi ++ suf)
      (by rw [hbs]; simp [encodeU64LE, lo, hi, List.append_assoc]) hp]
  dsimp only
  rw [readU32LE_at (pre := pre ++ encodeU32LE lo) (v := hi) (suf := suf)
      (by rw [hbs]; simp [encodeU64LE, lo, hi, List.append_assoc])
      (by rw [hp, List.length_append, len_encodeU32LE])]
  simp only [lo, hi, u64_lohi_roundtrip, Nat.add_assoc]

private theorem readIntTy_at {bs pre suf : List UInt8} {pos : Nat} {ty : IntTy}
    (hbs : bs = pre ++ [encodeIntTy ty] ++ suf) (hp : pos = pre.length) :
    readIntTy bs pos = some (ty, pos + 1) := by
  unfold readIntTy
  rw [readU8_at hbs hp]
  cases ty <;> rfl

private theorem readBinOpV2_at {bs pre suf : List UInt8} {pos : Nat} {op : BinOpV2}
    (hbs : bs = pre ++ [encodeBinOpV2 op] ++ suf) (hp : pos = pre.length) :
    readBinOpV2 bs pos = some (op, pos + 1) := by
  unfold readBinOpV2
  rw [readU8_at hbs hp]
  cases op <;> rfl

private theorem readCastOp_at {bs pre suf : List UInt8} {pos : Nat} {op : CastOp}
    (hbs : bs = pre ++ [encodeCastOp op] ++ suf) (hp : pos = pre.length) :
    readCastOp bs pos = some (op, pos + 1) := by
  unfold readCastOp
  rw [readU8_at hbs hp]
  cases op <;> rfl

private theorem readMemWidth_at {bs pre suf : List UInt8} {pos : Nat} {w : MemWidth}
    (hbs : bs = pre ++ [encodeMemWidth w] ++ suf) (hp : pos = pre.length) :
    readMemWidth bs pos = some (w, pos + 1) := by
  unfold readMemWidth
  rw [readU8_at hbs hp]
  cases w <;> rfl

private theorem readBool_at {bs pre suf : List UInt8} {pos : Nat} {b : Bool}
    (hbs : bs = pre ++ [if b then 1 else 0] ++ suf) (hp : pos = pre.length) :
    readBool bs pos = some (b, pos + 1) := by
  unfold readBool
  rw [readU8_at hbs hp]
  cases b <;> rfl

/-! ### 3. Tag-Dispatch `rfl` Lemmas for `readInstrV2Body` and `readTermV2Body` -/

private theorem readInstrV2Body_01 (bs : List UInt8) (p0 : Nat) :
    readInstrV2Body 0x01 bs p0 =
      match readNat32LE bs p0 with
      | some (dst, p1) =>
          match readIntTy bs p1 with
          | some (ty, p2) =>
              match readU64LE bs p2 with
              | some (val, p3) => some (.const dst ty val, p3)
              | none => none
          | none => none
      | none => none := rfl

private theorem readInstrV2Body_02 (bs : List UInt8) (p0 : Nat) :
    readInstrV2Body 0x02 bs p0 =
      match readNat32LE bs p0 with
      | some (dst, p1) =>
          match readNat32LE bs p1 with
          | some (src, p2) => some (.copy dst src, p2)
          | none => none
      | none => none := rfl

private theorem readInstrV2Body_03 (bs : List UInt8) (p0 : Nat) :
    readInstrV2Body 0x03 bs p0 =
      match readNat32LE bs p0 with
      | some (dst, p1) =>
          match readBinOpV2 bs p1 with
          | some (op, p2) =>
              match readIntTy bs p2 with
              | some (opTy, p3) =>
                  match readNat32LE bs p3 with
                  | some (lhs, p4) =>
                      match readNat32LE bs p4 with
                      | some (rhs, p5) => some (.binary dst op opTy lhs rhs, p5)
                      | none => none
                  | none => none
              | none => none
          | none => none
      | none => none := rfl

private theorem readInstrV2Body_04 (bs : List UInt8) (p0 : Nat) :
    readInstrV2Body 0x04 bs p0 =
      match readNat32LE bs p0 with
      | some (dst, p1) =>
          match readCastOp bs p1 with
          | some (op, p2) =>
              match readIntTy bs p2 with
              | some (srcTy, p3) =>
                  match readIntTy bs p3 with
                  | some (dstTy, p4) =>
                      match readNat32LE bs p4 with
                      | some (src, p5) => some (.cast dst op srcTy dstTy src, p5)
                      | none => none
                  | none => none
              | none => none
          | none => none
      | none => none := rfl

private theorem readInstrV2Body_05 (bs : List UInt8) (p0 : Nat) :
    readInstrV2Body 0x05 bs p0 =
      match readNat32LE bs p0 with
      | some (dst, p1) =>
          match readMemWidth bs p1 with
          | some (width, p2) =>
              match readBool bs p2 with
              | some (signed, p3) =>
                  match readIntTy bs p3 with
                  | some (dstTy, p4) =>
                      match readNat32LE bs p4 with
                      | some (addr, p5) => some (.load dst width signed dstTy addr, p5)
                      | none => none
                  | none => none
              | none => none
          | none => none
      | none => none := rfl

private theorem readInstrV2Body_06 (bs : List UInt8) (p0 : Nat) :
    readInstrV2Body 0x06 bs p0 =
      match readMemWidth bs p0 with
      | some (width, p1) =>
          match readNat32LE bs p1 with
          | some (addr, p2) =>
              match readNat32LE bs p2 with
              | some (val, p3) => some (.store width addr val, p3)
              | none => none
          | none => none
      | none => none := rfl

private theorem readInstrV2Body_07 (bs : List UInt8) (p0 : Nat) :
    readInstrV2Body 0x07 bs p0 =
      match readNat32LE bs p0 with
      | some (dst, p1) =>
          match readNat32LE bs p1 with
          | some (callee, p2) =>
              match readNat32Vec bs p2 with
              | some (args, p3) => some (.call dst callee args, p3)
              | none => none
          | none => none
      | none => none := rfl

private theorem readTermV2Body_10 (bs : List UInt8) (p0 : Nat) :
    readTermV2Body 0x10 bs p0 =
      match readNat32LE bs p0 with
      | some (target, p1) =>
          match readNat32Vec bs p1 with
          | some (args, p2) => some (.jump target args, p2)
          | none => none
      | none => none := rfl

private theorem readTermV2Body_11 (bs : List UInt8) (p0 : Nat) :
    readTermV2Body 0x11 bs p0 =
      match readNat32LE bs p0 with
      | some (cond, p1) =>
          match readNat32LE bs p1 with
          | some (tt, p2) =>
              match readNat32Vec bs p2 with
              | some (ta, p3) =>
                  match readNat32LE bs p3 with
                  | some (et, p4) =>
                      match readNat32Vec bs p4 with
                      | some (ea, p5) => some (.brIf cond tt ta et ea, p5)
                      | none => none
                  | none => none
              | none => none
          | none => none
      | none => none := rfl

private theorem readTermV2Body_12 (bs : List UInt8) (p0 : Nat) :
    readTermV2Body 0x12 bs p0 =
      match readNat32LE bs p0 with
      | some (val, p1) => some (.ret val, p1)
      | none => none := rfl

/-! ### 4. List & Composite AST Round-Trips -/

private theorem readBytesN_at :
    ∀ (xs : List UInt8) {bs pre suf : List UInt8} {pos : Nat},
      bs = pre ++ xs ++ suf → pos = pre.length →
      readBytesN bs pos xs.length = some (xs, pos + xs.length)
  | [], _, _, _, _, _, _ => by simp [readBytesN]
  | b :: rest, bs, pre, suf, pos, hbs, hp => by
      simp only [List.length_cons, readBytesN]
      rw [readU8_at (pre := pre) (b := b) (suf := rest ++ suf)
          (by rw [hbs]; simp [List.append_assoc]) hp]; dsimp only
      rw [readBytesN_at rest (pre := pre ++ [b]) (suf := suf)
          (by rw [hbs]; simp [List.append_assoc]) (by simp [hp])]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem readNat32ListN_at :
    ∀ (xs : List Nat) {bs pre suf : List UInt8} {pos : Nat},
      bs = pre ++ encodeNat32List xs ++ suf → pos = pre.length →
      (∀ x ∈ xs, x < 2^32) →
      readNat32ListN bs pos xs.length = some (xs, pos + (encodeNat32List xs).length)
  | [], _, _, _, _, _, _, _ => by simp [readNat32ListN, encodeNat32List]
  | x :: rest, bs, pre, suf, pos, hbs, hp, hxs => by
      simp only [List.length_cons, readNat32ListN]
      rw [readNat32LE_at (pre := pre) (n := x) (suf := encodeNat32List rest ++ suf)
          (by rw [hbs]; simp [encodeNat32List, List.append_assoc]) hp (hxs x (by simp))]; dsimp only
      rw [readNat32ListN_at rest (pre := pre ++ encodeNat32LE x) (suf := suf)
          (by rw [hbs]; simp [encodeNat32List, List.append_assoc])
          (by rw [hp, List.length_append, len_encodeNat32LE])
          (fun y hy => hxs y (by simp [hy]))]
      simp only [encodeNat32List, List.length_append, len_encodeNat32LE,
        Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem readNat32Vec_at {bs pre suf : List UInt8} {pos : Nat} (xs : List Nat)
    (hbs : bs = pre ++ (encodeNat32LE xs.length ++ encodeNat32List xs) ++ suf)
    (hp : pos = pre.length) (hlen : xs.length < 2^32) (hxs : ∀ x ∈ xs, x < 2^32) :
    readNat32Vec bs pos =
      some (xs, pos + (encodeNat32LE xs.length ++ encodeNat32List xs).length) := by
  unfold readNat32Vec
  rw [readNat32LE_at (pre := pre) (n := xs.length) (suf := encodeNat32List xs ++ suf)
      (by rw [hbs]; simp [List.append_assoc]) hp hlen]; dsimp only
  rw [readNat32ListN_at xs (pre := pre ++ encodeNat32LE xs.length) (suf := suf)
      (by rw [hbs]; simp [List.append_assoc])
      (by rw [hp, List.length_append, len_encodeNat32LE]) hxs]
  simp only [List.length_append, len_encodeNat32LE, Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem readIntTyListN_at :
    ∀ (ts : List IntTy) {bs pre suf : List UInt8} {pos : Nat},
      bs = pre ++ encodeIntTyList ts ++ suf → pos = pre.length →
      readIntTyListN bs pos ts.length = some (ts, pos + (encodeIntTyList ts).length)
  | [], _, _, _, _, _, _ => by simp [readIntTyListN, encodeIntTyList]
  | t :: rest, bs, pre, suf, pos, hbs, hp => by
      simp only [List.length_cons, readIntTyListN]
      rw [readIntTy_at (pre := pre) (ty := t) (suf := encodeIntTyList rest ++ suf)
          (by rw [hbs]; simp [encodeIntTyList, List.append_assoc]) hp]; dsimp only
      rw [readIntTyListN_at rest (pre := pre ++ [encodeIntTy t]) (suf := suf)
          (by rw [hbs]; simp [encodeIntTyList, List.append_assoc]) (by simp [hp])]
      simp only [encodeIntTyList, List.length_cons, Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem readInstrV2_at {bs pre suf : List UInt8} {pos : Nat} (ins : InstrV2)
    (hbs : bs = pre ++ encodeInstrV2 ins ++ suf) (hp : pos = pre.length)
    (hb : instrWireBounded ins) :
    readInstrV2 bs pos = some (ins, pos + (encodeInstrV2 ins).length) := by
  cases ins with
  | const dst ty val =>
      unfold readInstrV2
      simp only [instrWireBounded] at hb
      rw [readU8_at (pre := pre) (b := 0x01)
          (suf := encodeNat32LE dst ++ [encodeIntTy ty] ++ encodeU64LE val ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc]) hp]; dsimp only
      rw [readInstrV2Body_01]
      rw [readNat32LE_at (pre := pre ++ [0x01]) (n := dst)
          (suf := [encodeIntTy ty] ++ encodeU64LE val ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc]) (by simp [hp]) hb]; dsimp only
      rw [readIntTy_at (pre := pre ++ [0x01] ++ encodeNat32LE dst) (ty := ty)
          (suf := encodeU64LE val ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE])]; dsimp only
      rw [readU64LE_at (pre := pre ++ [0x01] ++ encodeNat32LE dst ++ [encodeIntTy ty]) (v := val)
          (suf := suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE])]; dsimp only
      simp only [encodeInstrV2, List.length_append, List.length_cons, List.length_nil,
        len_encodeNat32LE, len_encodeU64LE]
  | copy dst src =>
      unfold readInstrV2
      rcases hb with ⟨hd, hs⟩
      rw [readU8_at (pre := pre) (b := 0x02) (suf := encodeNat32LE dst ++ encodeNat32LE src ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc]) hp]; dsimp only
      rw [readInstrV2Body_02]
      rw [readNat32LE_at (pre := pre ++ [0x02]) (n := dst) (suf := encodeNat32LE src ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc]) (by simp [hp]) hd]; dsimp only
      rw [readNat32LE_at (pre := pre ++ [0x02] ++ encodeNat32LE dst) (n := src) (suf := suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE]) hs]; dsimp only
      simp only [encodeInstrV2, List.length_append, List.length_cons, List.length_nil,
        len_encodeNat32LE]
  | binary dst op opTy lhs rhs =>
      unfold readInstrV2
      rcases hb with ⟨hd, hl, hr⟩
      rw [readU8_at (pre := pre) (b := 0x03)
          (suf := encodeNat32LE dst ++ [encodeBinOpV2 op, encodeIntTy opTy] ++
            encodeNat32LE lhs ++ encodeNat32LE rhs ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc]) hp]; dsimp only
      rw [readInstrV2Body_03]
      rw [readNat32LE_at (pre := pre ++ [0x03]) (n := dst)
          (suf := [encodeBinOpV2 op, encodeIntTy opTy] ++ encodeNat32LE lhs ++ encodeNat32LE rhs ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc]) (by simp [hp]) hd]; dsimp only
      rw [readBinOpV2_at (pre := pre ++ [0x03] ++ encodeNat32LE dst) (op := op)
          (suf := [encodeIntTy opTy] ++ encodeNat32LE lhs ++ encodeNat32LE rhs ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE])]; dsimp only
      rw [readIntTy_at (pre := pre ++ [0x03] ++ encodeNat32LE dst ++ [encodeBinOpV2 op]) (ty := opTy)
          (suf := encodeNat32LE lhs ++ encodeNat32LE rhs ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE])]; dsimp only
      rw [readNat32LE_at
          (pre := pre ++ [0x03] ++ encodeNat32LE dst ++ [encodeBinOpV2 op, encodeIntTy opTy])
          (n := lhs) (suf := encodeNat32LE rhs ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE]) hl]; dsimp only
      rw [readNat32LE_at
          (pre := pre ++ [0x03] ++ encodeNat32LE dst ++ [encodeBinOpV2 op, encodeIntTy opTy] ++
            encodeNat32LE lhs)
          (n := rhs) (suf := suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE]) hr]; dsimp only
      simp only [encodeInstrV2, List.length_append, List.length_cons, List.length_nil,
        len_encodeNat32LE]
  | cast dst op srcTy dstTy src =>
      unfold readInstrV2
      rcases hb with ⟨hd, hs⟩
      rw [readU8_at (pre := pre) (b := 0x04)
          (suf := encodeNat32LE dst ++ [encodeCastOp op, encodeIntTy srcTy, encodeIntTy dstTy] ++
            encodeNat32LE src ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc]) hp]; dsimp only
      rw [readInstrV2Body_04]
      rw [readNat32LE_at (pre := pre ++ [0x04]) (n := dst)
          (suf := [encodeCastOp op, encodeIntTy srcTy, encodeIntTy dstTy] ++ encodeNat32LE src ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc]) (by simp [hp]) hd]; dsimp only
      rw [readCastOp_at (pre := pre ++ [0x04] ++ encodeNat32LE dst) (op := op)
          (suf := [encodeIntTy srcTy, encodeIntTy dstTy] ++ encodeNat32LE src ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE])]; dsimp only
      rw [readIntTy_at (pre := pre ++ [0x04] ++ encodeNat32LE dst ++ [encodeCastOp op]) (ty := srcTy)
          (suf := [encodeIntTy dstTy] ++ encodeNat32LE src ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE])]; dsimp only
      rw [readIntTy_at
          (pre := pre ++ [0x04] ++ encodeNat32LE dst ++ [encodeCastOp op, encodeIntTy srcTy])
          (ty := dstTy) (suf := encodeNat32LE src ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE])]; dsimp only
      rw [readNat32LE_at
          (pre := pre ++ [0x04] ++ encodeNat32LE dst ++ [encodeCastOp op, encodeIntTy srcTy, encodeIntTy dstTy])
          (n := src) (suf := suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE]) hs]; dsimp only
      simp only [encodeInstrV2, List.length_append, List.length_cons, List.length_nil,
        len_encodeNat32LE]
  | load dst width signed dstTy addr =>
      unfold readInstrV2
      rcases hb with ⟨hd, ha⟩
      rw [readU8_at (pre := pre) (b := 0x05)
          (suf := encodeNat32LE dst ++ [encodeMemWidth width, if signed then 1 else 0, encodeIntTy dstTy] ++
            encodeNat32LE addr ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc]) hp]; dsimp only
      rw [readInstrV2Body_05]
      rw [readNat32LE_at (pre := pre ++ [0x05]) (n := dst)
          (suf := [encodeMemWidth width, if signed then 1 else 0, encodeIntTy dstTy] ++
            encodeNat32LE addr ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc]) (by simp [hp]) hd]; dsimp only
      rw [readMemWidth_at (pre := pre ++ [0x05] ++ encodeNat32LE dst) (w := width)
          (suf := [if signed then 1 else 0, encodeIntTy dstTy] ++ encodeNat32LE addr ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE])]; dsimp only
      rw [readBool_at (pre := pre ++ [0x05] ++ encodeNat32LE dst ++ [encodeMemWidth width]) (b := signed)
          (suf := [encodeIntTy dstTy] ++ encodeNat32LE addr ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE])]; dsimp only
      rw [readIntTy_at
          (pre := pre ++ [0x05] ++ encodeNat32LE dst ++ [encodeMemWidth width, if signed then 1 else 0])
          (ty := dstTy) (suf := encodeNat32LE addr ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE])]; dsimp only
      rw [readNat32LE_at
          (pre := pre ++ [0x05] ++ encodeNat32LE dst ++
            [encodeMemWidth width, if signed then 1 else 0, encodeIntTy dstTy])
          (n := addr) (suf := suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE]) ha]; dsimp only
      simp only [encodeInstrV2, List.length_append, List.length_cons, List.length_nil,
        len_encodeNat32LE]
  | store width addr val =>
      unfold readInstrV2
      rcases hb with ⟨ha, hv⟩
      rw [readU8_at (pre := pre) (b := 0x06)
          (suf := [encodeMemWidth width] ++ encodeNat32LE addr ++ encodeNat32LE val ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc]) hp]; dsimp only
      rw [readInstrV2Body_06]
      rw [readMemWidth_at (pre := pre ++ [0x06]) (w := width)
          (suf := encodeNat32LE addr ++ encodeNat32LE val ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc]) (by simp [hp])]; dsimp only
      rw [readNat32LE_at (pre := pre ++ [0x06, encodeMemWidth width]) (n := addr)
          (suf := encodeNat32LE val ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil]) ha]; dsimp only
      rw [readNat32LE_at (pre := pre ++ [0x06, encodeMemWidth width] ++ encodeNat32LE addr)
          (n := val) (suf := suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE]) hv]; dsimp only
      simp only [encodeInstrV2, List.length_append, List.length_cons, List.length_nil,
        len_encodeNat32LE]
  | call dst callee args =>
      unfold readInstrV2
      rcases hb with ⟨hd, hc, hlen, hargs⟩
      rw [readU8_at (pre := pre) (b := 0x07)
          (suf := encodeNat32LE dst ++ encodeNat32LE callee ++
            encodeNat32LE args.length ++ encodeNat32List args ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc]) hp]; dsimp only
      rw [readInstrV2Body_07]
      rw [readNat32LE_at (pre := pre ++ [0x07]) (n := dst)
          (suf := encodeNat32LE callee ++ encodeNat32LE args.length ++ encodeNat32List args ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc]) (by simp [hp]) hd]; dsimp only
      rw [readNat32LE_at (pre := pre ++ [0x07] ++ encodeNat32LE dst) (n := callee)
          (suf := encodeNat32LE args.length ++ encodeNat32List args ++ suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE]) hc]; dsimp only
      rw [readNat32Vec_at args (pre := pre ++ [0x07] ++ encodeNat32LE dst ++ encodeNat32LE callee)
          (suf := suf)
          (by rw [hbs]; simp [encodeInstrV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE]) hlen hargs]; dsimp only
      simp only [encodeInstrV2, List.length_append, List.length_cons, List.length_nil,
        len_encodeNat32LE, Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem readInstrListN_at :
    ∀ (is : List InstrV2) {bs pre suf : List UInt8} {pos : Nat},
      bs = pre ++ encodeInstrList is ++ suf → pos = pre.length →
      (∀ i ∈ is, instrWireBounded i) →
      readInstrListN bs pos is.length = some (is, pos + (encodeInstrList is).length)
  | [], _, _, _, _, _, _, _ => by simp [readInstrListN, encodeInstrList]
  | i :: rest, bs, pre, suf, pos, hbs, hp, hb => by
      simp only [List.length_cons, readInstrListN]
      rw [readInstrV2_at i (pre := pre) (suf := encodeInstrList rest ++ suf)
          (by rw [hbs]; simp [encodeInstrList, List.append_assoc]) hp (hb i (by simp))]; dsimp only
      rw [readInstrListN_at rest (pre := pre ++ encodeInstrV2 i) (suf := suf)
          (by rw [hbs]; simp [encodeInstrList, List.append_assoc])
          (by rw [hp, List.length_append])
          (fun x hx => hb x (by simp [hx]))]
      simp only [encodeInstrList, List.length_append, Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem readTermV2Body_13 (bs : List UInt8) (p0 : Nat) :
    readTermV2Body 0x13 bs p0 = some (.trap, p0) := rfl

private theorem readTermV2_at {bs pre suf : List UInt8} {pos : Nat} (term : TermV2)
    (hbs : bs = pre ++ encodeTermV2 term ++ suf) (hp : pos = pre.length)
    (hb : termWireBounded term) :
    readTermV2 bs pos = some (term, pos + (encodeTermV2 term).length) := by
  cases term with
  | jump target args =>
      unfold readTermV2
      rcases hb with ⟨ht, hlen, hargs⟩
      rw [readU8_at (pre := pre) (b := 0x10)
          (suf := encodeNat32LE target ++ encodeNat32LE args.length ++ encodeNat32List args ++ suf)
          (by rw [hbs]; simp [encodeTermV2, List.append_assoc]) hp]; dsimp only
      rw [readTermV2Body_10]
      rw [readNat32LE_at (pre := pre ++ [0x10]) (n := target)
          (suf := encodeNat32LE args.length ++ encodeNat32List args ++ suf)
          (by rw [hbs]; simp [encodeTermV2, List.append_assoc]) (by simp [hp]) ht]; dsimp only
      rw [readNat32Vec_at args (pre := pre ++ [0x10] ++ encodeNat32LE target) (suf := suf)
          (by rw [hbs]; simp [encodeTermV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE]) hlen hargs]; dsimp only
      simp only [encodeTermV2, List.length_append, List.length_cons, List.length_nil,
        len_encodeNat32LE, Option.some.injEq, Prod.mk.injEq, true_and]; omega
  | brIf cond tt ta et ea =>
      unfold readTermV2
      rcases hb with ⟨hc, htt, htlen, hta, het, helen, hea⟩
      rw [readU8_at (pre := pre) (b := 0x11)
          (suf := encodeNat32LE cond ++ encodeNat32LE tt ++ encodeNat32LE ta.length ++
            encodeNat32List ta ++ encodeNat32LE et ++ encodeNat32LE ea.length ++
            encodeNat32List ea ++ suf)
          (by rw [hbs]; simp [encodeTermV2, List.append_assoc]) hp]; dsimp only
      rw [readTermV2Body_11]
      rw [readNat32LE_at (pre := pre ++ [0x11]) (n := cond)
          (suf := encodeNat32LE tt ++ encodeNat32LE ta.length ++ encodeNat32List ta ++
            encodeNat32LE et ++ encodeNat32LE ea.length ++ encodeNat32List ea ++ suf)
          (by rw [hbs]; simp [encodeTermV2, List.append_assoc]) (by simp [hp]) hc]; dsimp only
      rw [readNat32LE_at (pre := pre ++ [0x11] ++ encodeNat32LE cond) (n := tt)
          (suf := encodeNat32LE ta.length ++ encodeNat32List ta ++
            encodeNat32LE et ++ encodeNat32LE ea.length ++ encodeNat32List ea ++ suf)
          (by rw [hbs]; simp [encodeTermV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE]) htt]; dsimp only
      rw [readNat32Vec_at ta (pre := pre ++ [0x11] ++ encodeNat32LE cond ++ encodeNat32LE tt)
          (suf := encodeNat32LE et ++ encodeNat32LE ea.length ++ encodeNat32List ea ++ suf)
          (by rw [hbs]; simp [encodeTermV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE]) htlen hta]; dsimp only
      rw [readNat32LE_at
          (pre := pre ++ [0x11] ++ encodeNat32LE cond ++ encodeNat32LE tt ++
            (encodeNat32LE ta.length ++ encodeNat32List ta))
          (n := et) (suf := encodeNat32LE ea.length ++ encodeNat32List ea ++ suf)
          (by rw [hbs]; simp [encodeTermV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE]) het]; dsimp only
      rw [readNat32Vec_at ea
          (pre := pre ++ [0x11] ++ encodeNat32LE cond ++ encodeNat32LE tt ++
            (encodeNat32LE ta.length ++ encodeNat32List ta) ++ encodeNat32LE et)
          (suf := suf)
          (by rw [hbs]; simp [encodeTermV2, List.append_assoc])
          (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE]) helen hea]; dsimp only
      simp only [encodeTermV2, List.length_append, List.length_cons, List.length_nil,
        len_encodeNat32LE, Option.some.injEq, Prod.mk.injEq, true_and]; omega
  | ret val =>
      unfold readTermV2
      simp only [termWireBounded] at hb
      rw [readU8_at (pre := pre) (b := 0x12) (suf := encodeNat32LE val ++ suf)
          (by rw [hbs]; simp [encodeTermV2, List.append_assoc]) hp]; dsimp only
      rw [readTermV2Body_12]
      rw [readNat32LE_at (pre := pre ++ [0x12]) (n := val) (suf := suf)
          (by rw [hbs]; simp [encodeTermV2, List.append_assoc]) (by simp [hp]) hb]; dsimp only
      simp only [encodeTermV2, List.length_append, List.length_cons, List.length_nil,
        len_encodeNat32LE]
  | trap =>
      unfold readTermV2
      rw [readU8_at (pre := pre) (b := 0x13) (suf := suf)
          (by rw [hbs]; simp [encodeTermV2, List.append_assoc]) hp]; dsimp only
      rw [readTermV2Body_13]
      simp only [encodeTermV2, List.length_cons, List.length_nil]

private theorem readBlockV2_at {bs pre suf : List UInt8} {pos : Nat} (b : BlockV2)
    (hbs : bs = pre ++ encodeBlockV2 b ++ suf) (hp : pos = pre.length)
    (hb : blockWireBounded b) :
    readBlockV2 bs pos = some (b, pos + (encodeBlockV2 b).length) := by
  rcases b with ⟨params, instrs, term⟩
  rcases hb with ⟨hplen, hps, hilen, his, ht⟩
  unfold readBlockV2
  rw [readNat32Vec_at params (pre := pre)
      (suf := encodeNat32LE instrs.length ++ encodeInstrList instrs ++ encodeTermV2 term ++ suf)
      (by rw [hbs]; simp [encodeBlockV2, List.append_assoc]) hp hplen hps]; dsimp only
  rw [readNat32LE_at (pre := pre ++ (encodeNat32LE params.length ++ encodeNat32List params))
      (n := instrs.length) (suf := encodeInstrList instrs ++ encodeTermV2 term ++ suf)
      (by rw [hbs]; simp [encodeBlockV2, List.append_assoc])
      (by simp only [hp, List.length_append]) hilen]; dsimp only
  rw [readInstrListN_at instrs
      (pre := pre ++ (encodeNat32LE params.length ++ encodeNat32List params) ++ encodeNat32LE instrs.length)
      (suf := encodeTermV2 term ++ suf)
      (by rw [hbs]; simp [encodeBlockV2, List.append_assoc])
      (by simp only [hp, List.length_append, len_encodeNat32LE]) his]; dsimp only
  rw [readTermV2_at term
      (pre := pre ++ (encodeNat32LE params.length ++ encodeNat32List params) ++
        encodeNat32LE instrs.length ++ encodeInstrList instrs)
      (suf := suf)
      (by rw [hbs]; simp [encodeBlockV2, List.append_assoc])
      (by simp only [hp, List.length_append, len_encodeNat32LE]) ht]; dsimp only
  simp only [encodeBlockV2, List.length_append, len_encodeNat32LE,
    Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem readBlockListN_at :
    ∀ (bsL : List BlockV2) {bs pre suf : List UInt8} {pos : Nat},
      bs = pre ++ encodeBlockList bsL ++ suf → pos = pre.length →
      (∀ b ∈ bsL, blockWireBounded b) →
      readBlockListN bs pos bsL.length = some (bsL, pos + (encodeBlockList bsL).length)
  | [], _, _, _, _, _, _, _ => by simp [readBlockListN, encodeBlockList]
  | b :: rest, bs, pre, suf, pos, hbs, hp, hb => by
      simp only [List.length_cons, readBlockListN]
      rw [readBlockV2_at b (pre := pre) (suf := encodeBlockList rest ++ suf)
          (by rw [hbs]; simp [encodeBlockList, List.append_assoc]) hp (hb b (by simp))]; dsimp only
      rw [readBlockListN_at rest (pre := pre ++ encodeBlockV2 b) (suf := suf)
          (by rw [hbs]; simp [encodeBlockList, List.append_assoc])
          (by rw [hp, List.length_append])
          (fun x hx => hb x (by simp [hx]))]
      simp only [encodeBlockList, List.length_append, Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem readFunctionV2_at {bs pre suf : List UInt8} {pos : Nat} (f : FunctionV2)
    (hbs : bs = pre ++ encodeFunctionV2 f ++ suf) (hp : pos = pre.length)
    (hf : functionWireBounded f) :
    readFunctionV2 bs pos = some (f, pos + (encodeFunctionV2 f).length) := by
  rcases f with ⟨name, valueTypes, paramCount, retTy, blocks⟩
  rcases hf with ⟨hnlen, hvtlen, hpc, hblen, hbsL⟩
  unfold readFunctionV2
  rw [readNat32LE_at (pre := pre) (n := name.length)
      (suf := name ++ encodeNat32LE valueTypes.length ++ encodeIntTyList valueTypes ++
        encodeNat32LE paramCount ++ [encodeIntTy retTy] ++ encodeNat32LE blocks.length ++
        encodeBlockList blocks ++ suf)
      (by rw [hbs]; simp [encodeFunctionV2, List.append_assoc]) hp hnlen]; dsimp only
  rw [readBytesN_at name (pre := pre ++ encodeNat32LE name.length)
      (suf := encodeNat32LE valueTypes.length ++ encodeIntTyList valueTypes ++
        encodeNat32LE paramCount ++ [encodeIntTy retTy] ++ encodeNat32LE blocks.length ++
        encodeBlockList blocks ++ suf)
      (by rw [hbs]; simp [encodeFunctionV2, List.append_assoc])
      (by rw [hp, List.length_append, len_encodeNat32LE])]; dsimp only
  rw [readNat32LE_at (pre := pre ++ encodeNat32LE name.length ++ name) (n := valueTypes.length)
      (suf := encodeIntTyList valueTypes ++ encodeNat32LE paramCount ++ [encodeIntTy retTy] ++
        encodeNat32LE blocks.length ++ encodeBlockList blocks ++ suf)
      (by rw [hbs]; simp [encodeFunctionV2, List.append_assoc])
      (by simp only [hp, List.length_append, len_encodeNat32LE]) hvtlen]; dsimp only
  rw [readIntTyListN_at valueTypes
      (pre := pre ++ encodeNat32LE name.length ++ name ++ encodeNat32LE valueTypes.length)
      (suf := encodeNat32LE paramCount ++ [encodeIntTy retTy] ++ encodeNat32LE blocks.length ++
        encodeBlockList blocks ++ suf)
      (by rw [hbs]; simp [encodeFunctionV2, List.append_assoc])
      (by simp only [hp, List.length_append, len_encodeNat32LE])]; dsimp only
  rw [readNat32LE_at
      (pre := pre ++ encodeNat32LE name.length ++ name ++ encodeNat32LE valueTypes.length ++
        encodeIntTyList valueTypes)
      (n := paramCount)
      (suf := [encodeIntTy retTy] ++ encodeNat32LE blocks.length ++ encodeBlockList blocks ++ suf)
      (by rw [hbs]; simp [encodeFunctionV2, List.append_assoc])
      (by simp only [hp, List.length_append, len_encodeNat32LE]) hpc]; dsimp only
  rw [readIntTy_at
      (pre := pre ++ encodeNat32LE name.length ++ name ++ encodeNat32LE valueTypes.length ++
        encodeIntTyList valueTypes ++ encodeNat32LE paramCount)
      (ty := retTy)
      (suf := encodeNat32LE blocks.length ++ encodeBlockList blocks ++ suf)
      (by rw [hbs]; simp [encodeFunctionV2, List.append_assoc])
      (by simp only [hp, List.length_append, len_encodeNat32LE])]; dsimp only
  rw [readNat32LE_at
      (pre := pre ++ encodeNat32LE name.length ++ name ++ encodeNat32LE valueTypes.length ++
        encodeIntTyList valueTypes ++ encodeNat32LE paramCount ++ [encodeIntTy retTy])
      (n := blocks.length) (suf := encodeBlockList blocks ++ suf)
      (by rw [hbs]; simp [encodeFunctionV2, List.append_assoc])
      (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE]) hblen]; dsimp only
  rw [readBlockListN_at blocks
      (pre := pre ++ encodeNat32LE name.length ++ name ++ encodeNat32LE valueTypes.length ++
        encodeIntTyList valueTypes ++ encodeNat32LE paramCount ++ [encodeIntTy retTy] ++
        encodeNat32LE blocks.length)
      (suf := suf)
      (by rw [hbs]; simp [encodeFunctionV2, List.append_assoc])
      (by simp only [hp, List.length_append, List.length_cons, List.length_nil, len_encodeNat32LE]) hbsL]; dsimp only
  simp only [encodeFunctionV2, List.length_append, List.length_cons, List.length_nil,
    len_encodeNat32LE, Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem readFunctionListN_at :
    ∀ (fs : List FunctionV2) {bs pre suf : List UInt8} {pos : Nat},
      bs = pre ++ encodeFunctionList fs ++ suf → pos = pre.length →
      (∀ f ∈ fs, functionWireBounded f) →
      readFunctionListN bs pos fs.length = some (fs, pos + (encodeFunctionList fs).length)
  | [], _, _, _, _, _, _, _ => by simp [readFunctionListN, encodeFunctionList]
  | f :: rest, bs, pre, suf, pos, hbs, hp, hfs => by
      simp only [List.length_cons, readFunctionListN]
      rw [readFunctionV2_at f (pre := pre) (suf := encodeFunctionList rest ++ suf)
          (by rw [hbs]; simp [encodeFunctionList, List.append_assoc]) hp (hfs f (by simp))]; dsimp only
      rw [readFunctionListN_at rest (pre := pre ++ encodeFunctionV2 f) (suf := suf)
          (by rw [hbs]; simp [encodeFunctionList, List.append_assoc])
          (by rw [hp, List.length_append])
          (fun x hx => hfs x (by simp [hx]))]
      simp only [encodeFunctionList, List.length_append, Option.some.injEq, Prod.mk.injEq, true_and]; omega

/-! ### 5. Top-Level Round-Trip & Fail-Closed Theorems -/

private theorem checkMagic_encodeModuleV2 (m : ModuleV2) :
    checkMagic (encodeModuleV2 m) = true := by
  unfold checkMagic encodeModuleV2
  have hlen : miniIrV2Magic.length = 19 := rfl
  simp only [List.append_assoc]
  rw [List.take_append_of_le_length (by omega)]
  simp only [List.take_of_length_le (Nat.le_of_eq hlen), beq_self_eq_true]

/-- **Exact Wire Round-Trip Theorem:** every wire-bounded `MiniIR v2` module with
    `version = miniIrV2Version` and `featureFlags = 0` encodes and decodes losslessly. -/
theorem decodeModuleV2_encodeModuleV2 (m : ModuleV2) (hm : moduleWireBounded m) :
    decodeModuleV2 (encodeModuleV2 m) = some m := by
  rcases m with ⟨version, featureFlags, memSize, entryFunc, functions⟩
  rcases hm with ⟨hver, hflg, hmem, hent, hflen, hfs⟩
  subst hver
  dsimp only at hflg
  have hFlagLt : featureFlags < 2 ^ 32 := Nat.lt_of_le_of_lt hflg (by decide)
  have hFlagToNat : (UInt32.ofNat featureFlags).toNat = featureFlags := u32_ofNat_toNat_lt hFlagLt
  unfold decodeModuleV2
  rw [checkMagic_encodeModuleV2]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [readU32LE_at (pos := 19) (pre := miniIrV2Magic) (v := UInt32.ofNat miniIrV2Version)
      (suf := encodeNat32LE featureFlags ++ encodeNat32LE memSize ++ encodeNat32LE entryFunc ++
        encodeNat32LE functions.length ++ encodeFunctionList functions)
      (by unfold encodeModuleV2; simp [encodeNat32LE, List.append_assoc]) rfl]; dsimp only
  have hVerOk : ((UInt32.ofNat miniIrV2Version).toNat != miniIrV2Version) = false := by decide
  simp only [hVerOk, Bool.false_eq_true, ↓reduceIte]
  rw [readU32LE_at (pre := miniIrV2Magic ++ encodeNat32LE miniIrV2Version)
      (v := UInt32.ofNat featureFlags)
      (suf := encodeNat32LE memSize ++ encodeNat32LE entryFunc ++
        encodeNat32LE functions.length ++ encodeFunctionList functions)
      (by unfold encodeModuleV2; simp [encodeNat32LE, List.append_assoc])
      (by simp [miniIrV2Magic, len_encodeNat32LE])]; dsimp only
  -- Bit 0 (the trap flag) is the only allocated flag bit, so `featureFlags ≤ 1` clears the
  -- unknown-flag guard.
  have hFlgOk : ((UInt32.ofNat featureFlags &&& ~~~miniIrV2KnownFeatureFlags) != 0) = false := by
    match featureFlags, hflg with
    | 0, _ => decide
    | 1, _ => decide
    | _ + 2, h => omega
  simp only [hFlgOk, Bool.false_eq_true, ↓reduceIte]
  rw [readNat32LE_at
      (pre := miniIrV2Magic ++ encodeNat32LE miniIrV2Version ++ encodeNat32LE featureFlags)
      (n := memSize)
      (suf := encodeNat32LE entryFunc ++ encodeNat32LE functions.length ++ encodeFunctionList functions)
      (by unfold encodeModuleV2; simp [List.append_assoc])
      (by simp [miniIrV2Magic, len_encodeNat32LE]) hmem]; dsimp only
  rw [readNat32LE_at
      (pre := miniIrV2Magic ++ encodeNat32LE miniIrV2Version ++ encodeNat32LE featureFlags ++
        encodeNat32LE memSize)
      (n := entryFunc)
      (suf := encodeNat32LE functions.length ++ encodeFunctionList functions)
      (by unfold encodeModuleV2; simp [List.append_assoc])
      (by simp [miniIrV2Magic, len_encodeNat32LE]) hent]; dsimp only
  rw [readNat32LE_at
      (pre := miniIrV2Magic ++ encodeNat32LE miniIrV2Version ++ encodeNat32LE featureFlags ++
        encodeNat32LE memSize ++ encodeNat32LE entryFunc)
      (n := functions.length) (suf := encodeFunctionList functions)
      (by unfold encodeModuleV2; simp [List.append_assoc])
      (by simp [miniIrV2Magic, len_encodeNat32LE]) hflen]; dsimp only
  rw [readFunctionListN_at functions
      (pre := miniIrV2Magic ++ encodeNat32LE miniIrV2Version ++ encodeNat32LE featureFlags ++
        encodeNat32LE memSize ++ encodeNat32LE entryFunc ++ encodeNat32LE functions.length)
      (suf := [])
      (by unfold encodeModuleV2; simp [List.append_assoc])
      (by simp [miniIrV2Magic, len_encodeNat32LE]) hfs]; dsimp only
  have hEnd : (19 + 4 + 4 + 4 + 4 + 4 + (encodeFunctionList functions).length !=
      (encodeModuleV2 { version := miniIrV2Version, featureFlags := featureFlags, memSize, entryFunc, functions }).length) = false := by
    apply bne_eq_false_iff_eq.mpr
    unfold encodeModuleV2
    simp only [List.length_append, len_encodeNat32LE]
    have h19 : miniIrV2Magic.length = 19 := rfl
    rw [h19]
  simp only [hEnd, Bool.false_eq_true, ↓reduceIte]
  have hv2 : (UInt32.ofNat miniIrV2Version).toNat = miniIrV2Version := by decide
  rw [hv2, hFlagToNat]

/-- **Fail-Closed Version Check:** any encoded module whose `version` differs from
    `miniIrV2Version` is rejected (`none`) by `decodeModuleV2`. -/
theorem decodeModuleV2_rejects_unknown_version (m : ModuleV2)
    (hBound : m.version < 2^32) (hBad : m.version ≠ miniIrV2Version) :
    decodeModuleV2 (encodeModuleV2 m) = none := by
  unfold decodeModuleV2
  rw [checkMagic_encodeModuleV2]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [readU32LE_at (pos := 19) (pre := miniIrV2Magic) (v := UInt32.ofNat m.version)
      (suf := encodeNat32LE m.featureFlags ++ encodeNat32LE m.memSize ++ encodeNat32LE m.entryFunc ++
        encodeNat32LE m.functions.length ++ encodeFunctionList m.functions)
      (by unfold encodeModuleV2; simp [encodeNat32LE, List.append_assoc]) rfl]; dsimp only
  have hNe : ((UInt32.ofNat m.version).toNat != miniIrV2Version) = true := by
    rw [u32_ofNat_toNat_lt hBound]
    exact bne_iff_ne.mpr hBad
  simp only [hNe, ↓reduceIte]

/-- **Fail-Closed Feature-Flag Check:** any encoded module whose `featureFlags` set a bit
    outside `miniIrV2KnownFeatureFlags` (only bit 0, the trap flag, is allocated) is
    rejected (`none`) by `decodeModuleV2`. -/
theorem decodeModuleV2_rejects_unknown_feature_flags (m : ModuleV2)
    (hBound : m.featureFlags < 2^32) (hBad : 1 < m.featureFlags) :
    decodeModuleV2 (encodeModuleV2 m) = none := by
  unfold decodeModuleV2
  rw [checkMagic_encodeModuleV2]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [readU32LE_at (pos := 19) (pre := miniIrV2Magic) (v := UInt32.ofNat m.version)
      (suf := encodeNat32LE m.featureFlags ++ encodeNat32LE m.memSize ++ encodeNat32LE m.entryFunc ++
        encodeNat32LE m.functions.length ++ encodeFunctionList m.functions)
      (by unfold encodeModuleV2; simp [encodeNat32LE, List.append_assoc]) rfl]; dsimp only
  cases hv : ((UInt32.ofNat m.version).toNat != miniIrV2Version) with
  | true => simp
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [readU32LE_at (pre := miniIrV2Magic ++ encodeNat32LE m.version)
          (v := UInt32.ofNat m.featureFlags)
          (suf := encodeNat32LE m.memSize ++ encodeNat32LE m.entryFunc ++
            encodeNat32LE m.functions.length ++ encodeFunctionList m.functions)
          (by unfold encodeModuleV2; simp [encodeNat32LE, List.append_assoc])
          (by simp [miniIrV2Magic, len_encodeNat32LE])]; dsimp only
      -- Normalise the mask so the guard and the arithmetic below talk about `~~~1`.
      simp only [miniIrV2KnownFeatureFlags, miniIrV2FeatureTrap]
      -- `featureFlags ≥ 2` keeps a set bit at some index `i ≥ 1`, and bit `i` survives the
      -- `~~~1` mask, so the masked value cannot be zero: the guard must fire.
      obtain ⟨i, hi1, hibit⟩ :=
        Nat.exists_ge_and_testBit_of_ge_two_pow (n := 1) (x := m.featureFlags) (by omega)
      have hi32 : i < 32 := by
        rcases Nat.lt_or_ge i 32 with h | h
        · exact h
        · have hle : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) h
          have hge : 2 ^ i ≤ m.featureFlags := Nat.ge_two_pow_of_testBit hibit
          omega
      have hmask : (UInt32.ofNat m.featureFlags &&& ~~~(1 : UInt32)).toNat.testBit i = true := by
        have h1 : (UInt32.ofNat m.featureFlags &&& ~~~(1 : UInt32)).toNat.testBit i =
            ((UInt32.ofNat m.featureFlags).toNat.testBit i && (~~~(1 : UInt32)).toNat.testBit i) :=
          Nat.testBit_and _ _ i
        rw [h1]
        have hf : (UInt32.ofNat m.featureFlags).toNat.testBit i = true := by
          rw [u32_ofNat_toNat_lt hBound]; exact hibit
        have hm : (~~~(1 : UInt32)).toNat.testBit i = true := by
          change (2 ^ 32 - 2).testBit i = true
          rw [Nat.testBit_two_pow_sub_succ (x := 1) (n := 32) (by decide)]
          have hlt : decide (i < 32) = true := decide_eq_true hi32
          have hone : (1 : Nat).testBit i = false := by
            have hne : i ≠ 0 := by omega
            cases hb1 : (1 : Nat).testBit i with
            | false => rfl
            | true => exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb1) hne
          rw [hlt, hone]
          rfl
        rw [hf, hm]
        rfl
      have hNe : ((UInt32.ofNat m.featureFlags &&& ~~~(1 : UInt32)) != 0) = true := by
        apply bne_iff_ne.mpr
        intro heq
        have hzero :
            (UInt32.ofNat m.featureFlags &&& ~~~(1 : UInt32)).toNat.testBit i = false := by
          rw [heq]; simp
        rw [hzero] at hmask
        cases hmask
      simp only [hNe, ↓reduceIte]

end Magnetite.Proofs.V2CodecRoundTrip
