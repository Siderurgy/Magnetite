import Magnetite.Proofs.AArch64V2EncodeRoundTrip
import Magnetite.Proofs.AArch64V2Lowering

/-!
# Soundness Proof for Gate 2 (`validateAArch64V2`) on Raw `.text` Machine-Code Bytes

Proves that whenever `validateAArch64V2 m plan codeBytes = true` (Gate 2 accepts an
untrusted compiler's raw AArch64 (`A64`) `.text` byte sequence and verification plan),
executing those exact bytes directly under unified von Neumann AArch64 operational semantics
(`runUntilPcUnified`, where instruction fetch and data loads/stores share the same mutable
64-bit byte-addressed memory `st.mem`) preserves `MiniIR v2` semantics (`evalModuleV2`) for
every admitted input, with:
* arbitrary multi-function calls (including recursion) and arbitrary CFG loops,
* full 8/16/32/64-bit signed/unsigned arithmetic, bitwise, shift, comparison (`subs`/`csinc`),
  and sign/zero extension (`sbfm`) ops,
* byte/half/word/dword little-endian linear memory reads and writes (pinned via `x28`),
* strict isolation of `.text`, 16-byte-aligned stack `[initSp - stackBudget, initSp)`, and
  linear memory `[memBase, memBase + m.memSize)`,
* AAPCS64 calling-convention preservation (`sp`, `x19..=x28`, `x29`, `x30`), `x18` exclusion,
* inline `b .` (`0x14000000`) for `TermV2.trap`,
* zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, standard Lean axioms only.
-/

namespace Magnetite.Proofs.AArch64V2Validator

open Magnetite.MiniIRv2
open Magnetite.AArch64
open Magnetite.AArch64.Encode
open Magnetite.AArch64.Semantics
open Magnetite.AArch64.V2ValidatorSpec
open Magnetite.Proofs.AArch64V2EncodeRoundTrip
open Magnetite.Proofs.AArch64V2Lowering

/-! ## 1. Stack Frame Weight, Disjointness, and Unified Memory Helpers -/

/-- Per-function stack-frame byte weight from an `AArch64Plan`. -/
def planFrameWeightA64 (plan : AArch64Plan) (fi : Nat) : Nat :=
  match plan.funcs[fi]? with
  | some fp => fp.frameBytes
  | none => 0

/-- Half-open byte intervals `[lo1, hi1)` and `[lo2, hi2)` share no byte address. -/
def MemDisjoint64 (lo1 hi1 lo2 hi2 : Nat) : Prop :=
  ∀ a : Nat, ¬(lo1 ≤ a ∧ a < hi1 ∧ lo2 ≤ a ∧ a < hi2)

theorem memDisjoint64_symm {lo1 hi1 lo2 hi2 : Nat} (h : MemDisjoint64 lo1 hi1 lo2 hi2) :
    MemDisjoint64 lo2 hi2 lo1 hi1 :=
  fun a ⟨h1, h2, h3, h4⟩ => h a ⟨h3, h4, h1, h2⟩

theorem memDisjoint64_sub_left {lo1 hi1 lo1' hi1' lo2 hi2 : Nat}
    (h : MemDisjoint64 lo1 hi1 lo2 hi2) (hlo : lo1 ≤ lo1') (hhi : hi1' ≤ hi1) :
    MemDisjoint64 lo1' hi1' lo2 hi2 :=
  fun a ⟨h1, h2, h3, h4⟩ => h a ⟨by omega, by omega, h3, h4⟩

theorem memDisjoint64_sub_right {lo1 hi1 lo2 hi2 lo2' hi2' : Nat}
    (h : MemDisjoint64 lo1 hi1 lo2 hi2) (hlo : lo2 ≤ lo2') (hhi : hi2' ≤ hi2) :
    MemDisjoint64 lo1 hi1 lo2' hi2' :=
  fun a ⟨h1, h2, h3, h4⟩ => h a ⟨h1, h2, by omega, by omega⟩

theorem memEqOutside2_refl (m : Memory) (lo1 hi1 lo2 hi2 : Nat) :
    MemEqOutside2 m m lo1 hi1 lo2 hi2 :=
  fun _ _ _ => rfl

theorem memEqOutside2_trans {m1 m2 m3 : Memory} {lo1 hi1 lo2 hi2 : Nat}
    (h1 : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2)
    (h2 : MemEqOutside2 m2 m3 lo1 hi1 lo2 hi2) :
    MemEqOutside2 m1 m3 lo1 hi1 lo2 hi2 :=
  fun a ha1 ha2 => (h1 a ha1 ha2).trans (h2 a ha1 ha2)

theorem memEqOutside2_mono {m1 m2 : Memory} {lo1 hi1 lo1' hi1' lo2 hi2 lo2' hi2' : Nat}
    (h : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2)
    (hlo1 : lo1' ≤ lo1) (hhi1 : hi1 ≤ hi1')
    (hlo2 : lo2' ≤ lo2) (hhi2 : hi2 ≤ hi2') :
    MemEqOutside2 m1 m2 lo1' hi1' lo2' hi2' :=
  fun a ha1 ha2 => h a (by omega) (by omega)

theorem memEqOutside2_of_eq_outside_left {m1 m2 : Memory} {lo1 hi1 lo2 hi2 : Nat}
    (h : ∀ a : UInt64, (a.toNat < lo1 ∨ hi1 ≤ a.toNat) → m1 a = m2 a) :
    MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2 :=
  fun a ha1 _ => h a ha1

theorem memEqOutside2_of_eq_outside_right {m1 m2 : Memory} {lo1 hi1 lo2 hi2 : Nat}
    (h : ∀ a : UInt64, (a.toNat < lo2 ∨ hi2 ≤ a.toNat) → m1 a = m2 a) :
    MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2 :=
  fun a _ ha2 => h a ha2

theorem u64_add_ofNat_toNat {base : UInt64} {k : Nat}
    (hNoWrap : base.toNat + k < 2 ^ 64) :
    (base + UInt64.ofNat k).toNat = base.toNat + k := by
  rw [UInt64.toNat_add]
  have hk : (UInt64.ofNat k).toNat = k := by
    change k % 2 ^ 64 = k; exact Nat.mod_eq_of_lt (by omega)
  rw [hk]; exact Nat.mod_eq_of_lt hNoWrap

theorem u64_sub_ofNat_toNat {base : UInt64} {k : Nat}
    (hle : k ≤ base.toNat) :
    (base - UInt64.ofNat k).toNat = base.toNat - k := by
  have hk : (UInt64.ofNat k).toNat = k := by
    change k % 2 ^ 64 = k
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle base.toBitVec.isLt)
  have hle' : (UInt64.ofNat k).toNat ≤ base.toNat := by rw [hk]; exact hle
  rw [UInt64.toNat_sub_of_le base (UInt64.ofNat k) hle', hk]

theorem u64_ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  change n % 2 ^ 64 = n; exact Nat.mod_eq_of_lt hn

theorem u64_ofNat_mul4 (idx : Nat) :
    UInt64.ofNat idx * 4 = UInt64.ofNat (4 * idx) := by
  apply u64_eq_of_toNat_eq
  rw [UInt64.toNat_mul]
  change ((idx % 2 ^ 64) * 4) % 2 ^ 64 = (4 * idx) % 2 ^ 64
  rw [Nat.mul_comm, Nat.mul_mod_mod]

theorem u64_add_ofNat_add (base : UInt64) (a b : Nat) :
    (base + UInt64.ofNat a) + UInt64.ofNat b = base + UInt64.ofNat (a + b) := by
  apply u64_eq_of_toNat_eq
  simp only [UInt64.toNat_add]
  change ((base.toNat + a % 2 ^ 64) % 2 ^ 64 + b % 2 ^ 64) % 2 ^ 64 =
    (base.toNat + (a + b) % 2 ^ 64) % 2 ^ 64
  omega

theorem codeLoaded_of_memEqOutside2 {m1 m2 : Memory} {basePc : UInt64}
    {codeBytes : List UInt8} {lo1 hi1 lo2 hi2 : Nat}
    (hBound : basePc.toNat + codeBytes.length ≤ 2 ^ 64)
    (hDisj1 : MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length) lo1 hi1)
    (hDisj2 : MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length) lo2 hi2)
    (hEq : MemEqOutside2 m1 m2 lo1 hi1 lo2 hi2)
    (hCode : CodeLoaded m2 basePc codeBytes) :
    CodeLoaded m1 basePc codeBytes := by
  intro i hi
  have haddr : (basePc + UInt64.ofNat i).toNat = basePc.toNat + i :=
    u64_add_ofNat_toNat (by omega)
  have h1 : (basePc + UInt64.ofNat i).toNat < lo1 ∨ hi1 ≤ (basePc + UInt64.ofNat i).toNat := by
    rw [haddr]
    by_cases hlt : basePc.toNat + i < lo1
    · exact Or.inl hlt
    · right; exact Nat.le_of_not_lt fun hlt2 =>
        hDisj1 (basePc.toNat + i) ⟨by omega, by omega, by omega, hlt2⟩
  have h2 : (basePc + UInt64.ofNat i).toNat < lo2 ∨ hi2 ≤ (basePc + UInt64.ofNat i).toNat := by
    rw [haddr]
    by_cases hlt : basePc.toNat + i < lo2
    · exact Or.inl hlt
    · right; exact Nat.le_of_not_lt fun hlt2 =>
        hDisj2 (basePc.toNat + i) ⟨by omega, by omega, by omega, hlt2⟩
  rw [hEq _ h1 h2]; exact hCode i hi

private theorem codeLoaded_of_mem_eq_outside {m1 m2 : Memory} {basePc : UInt64}
    {codeBytes : List UInt8} {lo hi : Nat}
    (hBound : basePc.toNat + codeBytes.length ≤ 2 ^ 64)
    (hEq : ∀ a : UInt64, (a.toNat < lo ∨ hi ≤ a.toNat) → m1 a = m2 a)
    (hDisj : MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length) lo hi)
    (hCode : CodeLoaded m2 basePc codeBytes) :
    CodeLoaded m1 basePc codeBytes := by
  intro i hi'
  have haddr : (basePc + UInt64.ofNat i).toNat = basePc.toNat + i :=
    u64_add_ofNat_toNat (by omega)
  have h1 : (basePc + UInt64.ofNat i).toNat < lo ∨ hi ≤ (basePc + UInt64.ofNat i).toNat := by
    rw [haddr]
    by_cases hlt : basePc.toNat + i < lo
    · exact Or.inl hlt
    · right; exact Nat.le_of_not_lt fun hlt2 =>
        hDisj (basePc.toNat + i) ⟨by omega, by omega, by omega, hlt2⟩
  rw [hEq _ h1]; exact hCode i hi'

theorem linearMemLoaded_of_memEqOutside2 {m1 m2 : Memory} {memBase : UInt64}
    {linMem : List UInt8} {lo1 hi1 : Nat}
    (hBound : memBase.toNat + linMem.length ≤ 2 ^ 64)
    (hDisj : MemDisjoint64 memBase.toNat (memBase.toNat + linMem.length) lo1 hi1)
    (hEq : MemEqOutside2 m1 m2 lo1 hi1 0 0)
    (hLin : LinearMemLoaded m2 memBase linMem) :
    LinearMemLoaded m1 memBase linMem := by
  intro i hi
  have haddr : (memBase + UInt64.ofNat i).toNat = memBase.toNat + i :=
    u64_add_ofNat_toNat (by omega)
  have h1 : (memBase + UInt64.ofNat i).toNat < lo1 ∨ hi1 ≤ (memBase + UInt64.ofNat i).toNat := by
    rw [haddr]
    by_cases hlt : memBase.toNat + i < lo1
    · exact Or.inl hlt
    · right; exact Nat.le_of_not_lt fun hlt2 =>
        hDisj (memBase.toNat + i) ⟨by omega, by omega, by omega, hlt2⟩
  rw [hEq _ h1 (Or.inr (Nat.zero_le _))]; exact hLin i hi

theorem writeByte_eq_outside (mem : Memory) (addr val : UInt64) :
    ∀ a : UInt64, (a.toNat < addr.toNat ∨ addr.toNat + 1 ≤ a.toNat) → writeByte mem addr val a = mem a := by
  intro a ha
  unfold writeByte
  have hne : a ≠ addr := fun h => by subst h; omega
  simp [hne]

theorem writeHalfLE_eq_outside {mem mem' : Memory} {addr val : UInt64}
    (hw : writeHalfLE mem addr val = some mem') (hNoWrap : addr.toNat + 2 ≤ 2 ^ 64) :
    ∀ a : UInt64, (a.toNat < addr.toNat ∨ addr.toNat + 2 ≤ a.toNat) → mem' a = mem a := by
  unfold writeHalfLE at hw
  split at hw; rotate_left; cases hw
  cases hw; intro a ha
  have h0 : a ≠ addr := fun h => by subst h; omega
  have h1 : a ≠ addr + 1 := fun h => by
    have := congrArg UInt64.toNat h
    rw [show addr + (1 : UInt64) = addr + UInt64.ofNat 1 from rfl,
        u64_add_ofNat_toNat (by omega)] at this; omega
  simp [h0, h1]

theorem writeWordLE_eq_outside {mem mem' : Memory} {addr val : UInt64}
    (hw : writeWordLE mem addr val = some mem') (hNoWrap : addr.toNat + 4 ≤ 2 ^ 64) :
    ∀ a : UInt64, (a.toNat < addr.toNat ∨ addr.toNat + 4 ≤ a.toNat) → mem' a = mem a := by
  unfold writeWordLE at hw
  split at hw; rotate_left; cases hw
  cases hw; intro a ha
  have hne : ∀ k < 4, a ≠ addr + UInt64.ofNat k := fun k hk h => by
    have := congrArg UInt64.toNat h
    rw [u64_add_ofNat_toNat (by omega)] at this; omega
  have h0 : a ≠ addr := by simpa [show UInt64.ofNat 0 = 0 from rfl] using hne 0 (by omega)
  simp [h0, show a ≠ addr + (1 : UInt64) from hne 1 (by omega),
    show a ≠ addr + (2 : UInt64) from hne 2 (by omega),
    show a ≠ addr + (3 : UInt64) from hne 3 (by omega)]

theorem writeDWordLE_eq_outside {mem mem' : Memory} {addr val : UInt64}
    (hw : writeDWordLE mem addr val = some mem') (hNoWrap : addr.toNat + 8 ≤ 2 ^ 64) :
    ∀ a : UInt64, (a.toNat < addr.toNat ∨ addr.toNat + 8 ≤ a.toNat) → mem' a = mem a := by
  unfold writeDWordLE at hw
  split at hw; rotate_left; cases hw
  cases hw; intro a ha
  have hne : ∀ k < 8, a ≠ addr + UInt64.ofNat k := fun k hk h => by
    have := congrArg UInt64.toNat h
    rw [u64_add_ofNat_toNat (by omega)] at this; omega
  have h0 : a ≠ addr := by simpa [show UInt64.ofNat 0 = 0 from rfl] using hne 0 (by omega)
  simp [h0, show a ≠ addr + (1 : UInt64) from hne 1 (by omega),
    show a ≠ addr + (2 : UInt64) from hne 2 (by omega),
    show a ≠ addr + (3 : UInt64) from hne 3 (by omega),
    show a ≠ addr + (4 : UInt64) from hne 4 (by omega),
    show a ≠ addr + (5 : UInt64) from hne 5 (by omega),
    show a ≠ addr + (6 : UInt64) from hne 6 (by omega),
    show a ≠ addr + (7 : UInt64) from hne 7 (by omega)]

private theorem decodeA64BytesAux_length : ∀ {bytes : List UInt8} {prog : List A64Instr},
    decodeA64BytesAux bytes = some prog → prog.length * 4 = bytes.length
  | [], _, h => by simp [decodeA64BytesAux] at h; subst h; rfl
  | [_], _, h => by simp [decodeA64BytesAux] at h
  | [_, _], _, h => by simp [decodeA64BytesAux] at h
  | [_, _, _], _, h => by simp [decodeA64BytesAux] at h
  | b0 :: b1 :: b2 :: b3 :: rest, prog, h => by
      simp only [decodeA64BytesAux] at h
      cases hw : decodeA64Word (bytes4ToWordLE b0 b1 b2 b3) with
      | none => simp [hw] at h
      | some ins =>
          cases ht : decodeA64BytesAux rest with
          | none => simp [hw, ht] at h
          | some tail =>
              simp [hw, ht] at h; subst h
              have ih := decodeA64BytesAux_length ht
              simp only [List.length_cons]; omega

theorem decodeA64Bytes_length {bytes : List UInt8} {prog : List A64Instr}
    (h : decodeA64Bytes bytes = some prog) : prog.length * 4 = bytes.length := by
  unfold decodeA64Bytes at h; split at h
  · cases h
  · exact decodeA64BytesAux_length h

private theorem decodeA64BytesAux_getElem_decode :
    ∀ {bytes : List UInt8} {prog : List A64Instr} {idx : Nat} {ins : A64Instr},
      decodeA64BytesAux bytes = some prog → prog[idx]? = some ins →
      ∃ (h4 : 4 * idx + 4 ≤ bytes.length),
        decodeA64Word (bytes4ToWordLE (bytes[4 * idx]'(by omega)) (bytes[4 * idx + 1]'(by omega))
          (bytes[4 * idx + 2]'(by omega)) (bytes[4 * idx + 3]'(by omega))) = some ins
  | [], _, _, _, h, hi => by simp [decodeA64BytesAux] at h; subst h; cases hi
  | [_], _, _, _, h, _ => by simp [decodeA64BytesAux] at h
  | [_, _], _, _, _, h, _ => by simp [decodeA64BytesAux] at h
  | [_, _, _], _, _, _, h, _ => by simp [decodeA64BytesAux] at h
  | b0 :: b1 :: b2 :: b3 :: rest, prog, idx, ins, h, hi => by
      simp only [decodeA64BytesAux] at h
      cases hw : decodeA64Word (bytes4ToWordLE b0 b1 b2 b3) with
      | none => simp [hw] at h
      | some hd =>
          cases ht : decodeA64BytesAux rest with
          | none => simp [hw, ht] at h
          | some tail =>
              simp [hw, ht] at h; subst h
              cases idx with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
                  refine ⟨by simp only [List.length_cons]; omega, ?_⟩
                  simpa using hw
              | succ k =>
                  simp only [List.getElem?_cons_succ] at hi
                  obtain ⟨h4, hd'⟩ := decodeA64BytesAux_getElem_decode ht hi
                  refine ⟨by simp only [List.length_cons]; omega, ?_⟩
                  have he : ∀ j (hj : j < rest.length),
                      (b0 :: b1 :: b2 :: b3 :: rest)[j + 4]'(by simp only [List.length_cons]; omega) = rest[j]'hj :=
                    fun _ _ => rfl
                  have h0 := he (4 * k) (by omega)
                  have h1 := he (4 * k + 1) (by omega)
                  have h2 := he (4 * k + 2) (by omega)
                  have h3 := he (4 * k + 3) (by omega)
                  simpa only [show 4 * (k + 1) = 4 * k + 4 by omega,
                    show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by omega,
                    show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by omega,
                    show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by omega, h0, h1, h2, h3] using hd'

theorem readWordLE_of_codeLoaded {mem : Memory} {basePc : UInt64}
    {codeBytes : List UInt8} {prog : List A64Instr} {idx : Nat} {ins : A64Instr}
    (hAlign : basePc.toNat % 4 = 0)
    (hBound : basePc.toNat + codeBytes.length ≤ 2 ^ 64)
    (hDec : decodeA64Bytes codeBytes = some prog)
    (hCode : CodeLoaded mem basePc codeBytes)
    (hIns : prog[idx]? = some ins) :
    let pc := basePc + UInt64.ofNat idx * 4
    ∃ w : UInt32, readWordLE mem pc = some w ∧ decodeA64Word w = some ins := by
  have hProgLen : prog.length * 4 = codeBytes.length := decodeA64Bytes_length hDec
  have hIdxLt : idx < prog.length := lt_length_of_getElem?_some hIns
  have h4Bound : 4 * idx + 4 ≤ codeBytes.length := by omega
  have hPcEq : basePc + UInt64.ofNat idx * 4 = basePc + UInt64.ofNat (4 * idx) := by
    rw [u64_ofNat_mul4]
  have hPcNat : (basePc + UInt64.ofNat (4 * idx)).toNat = basePc.toNat + 4 * idx :=
    u64_add_ofNat_toNat (by omega)
  have hPcAlign : (basePc + UInt64.ofNat (4 * idx)).toNat % 4 = 0 := by omega
  have hDecAux : decodeA64BytesAux codeBytes = some prog := by
    unfold decodeA64Bytes at hDec; split at hDec
    · cases hDec
    · exact hDec
  obtain ⟨_, hDecW⟩ := decodeA64BytesAux_getElem_decode hDecAux hIns
  refine ⟨bytes4ToWordLE (codeBytes[4 * idx]'(by omega)) (codeBytes[4 * idx + 1]'(by omega))
      (codeBytes[4 * idx + 2]'(by omega)) (codeBytes[4 * idx + 3]'(by omega)), ?_, hDecW⟩
  rw [hPcEq]
  unfold readWordLE
  simp only [hPcAlign, beq_self_eq_true, ↓reduceIte]
  have hAdd : ∀ k, (basePc + UInt64.ofNat (4 * idx)) + UInt64.ofNat k =
      basePc + UInt64.ofNat (4 * idx + k) := fun k => u64_add_ofNat_add basePc (4 * idx) k
  have h0 : mem (basePc + UInt64.ofNat (4 * idx)) = codeBytes[4 * idx]'(by omega) := hCode (4 * idx) (by omega)
  have h1 : mem (basePc + UInt64.ofNat (4 * idx) + 1) = codeBytes[4 * idx + 1]'(by omega) := by
    have := hAdd 1; simpa only [Nat.add_zero] using (this ▸ hCode (4 * idx + 1) (by omega))
  have h2 : mem (basePc + UInt64.ofNat (4 * idx) + 2) = codeBytes[4 * idx + 2]'(by omega) := by
    have := hAdd 2; simpa only [Nat.add_zero] using (this ▸ hCode (4 * idx + 2) (by omega))
  have h3 : mem (basePc + UInt64.ofNat (4 * idx) + 3) = codeBytes[4 * idx + 3]'(by omega) := by
    have := hAdd 3; simpa only [Nat.add_zero] using (this ▸ hCode (4 * idx + 3) (by omega))
  rw [h0, h1, h2, h3]

private theorem u64_byte_shift_tb (val : UInt64) (k i : Nat) (hk : k < 8) (hi : i < 64) :
    ((((val >>> UInt64.ofNat (k * 8)) &&& 0xFF).toUInt8).toUInt64 <<< UInt64.ofNat (k * 8)).toNat.testBit i =
      (decide (k * 8 ≤ i ∧ i < k * 8 + 8) && val.toNat.testBit i) := by
  have hsh : (UInt64.ofNat (k * 8)).toNat = k * 8 := u64_ofNat_toNat_lt (by omega)
  have hshLt : (UInt64.ofNat (k * 8)).toNat < 64 := by omega
  rw [u64_tb_shl _ _ hshLt hi, hsh]
  by_cases hge : k * 8 ≤ i
  · simp only [hge, decide_true, Bool.true_and]
    have hbyte : (((val >>> UInt64.ofNat (k * 8)) &&& 0xFF).toUInt8).toUInt64.toNat =
        ((val >>> UInt64.ofNat (k * 8)).toNat &&& 255) := by
      simp only [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_and]
      change ((val >>> UInt64.ofNat (k * 8)).toNat &&& (2 ^ 8 - 1)) % 2 ^ 8 =
        (val >>> UInt64.ofNat (k * 8)).toNat &&& (2 ^ 8 - 1)
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 8)
    rw [hbyte, Nat.testBit_and, show (255 : Nat) = 2 ^ 8 - 1 from rfl,
        Nat.testBit_two_pow_sub_one 8, u64_tb_shr _ _ hshLt, hsh]
    by_cases hlt : i - k * 8 < 8
    · have hlt' : i < k * 8 + 8 := by omega
      have hadd : i - k * 8 + k * 8 = i := by omega
      simp [hlt, hlt', hadd]
    · have hge' : ¬(i < k * 8 + 8) := by omega
      simp [hlt, hge']
  · have hnot : ¬(k * 8 ≤ i ∧ i < k * 8 + 8) := fun h => hge h.1
    simp [hge]

theorem readDWordLE_writeDWordLE_self {mem mem' : Memory} {addr val : UInt64}
    (hAlign : addr.toNat % 8 = 0)
    (hNoWrap : addr.toNat + 8 ≤ 2 ^ 64)
    (hw : writeDWordLE mem addr val = some mem') :
    readDWordLE mem' addr = some val := by
  unfold writeDWordLE at hw
  simp only [hAlign, beq_self_eq_true, ↓reduceIte] at hw
  cases hw
  unfold readDWordLE
  simp only [hAlign, beq_self_eq_true, ↓reduceIte]
  have hne : ∀ i j, i < 8 → j < 8 → i ≠ j → addr + UInt64.ofNat i ≠ addr + UInt64.ofNat j := by
    intro i j hi hj hij h
    have := congrArg UInt64.toNat h
    rw [u64_add_ofNat_toNat (by omega), u64_add_ofNat_toNat (by omega)] at this
    omega
  congr 1
  simp only [show addr + (1 : UInt64) = addr + UInt64.ofNat 1 from rfl,
    show addr + (2 : UInt64) = addr + UInt64.ofNat 2 from rfl,
    show addr + (3 : UInt64) = addr + UInt64.ofNat 3 from rfl,
    show addr + (4 : UInt64) = addr + UInt64.ofNat 4 from rfl,
    show addr + (5 : UInt64) = addr + UInt64.ofNat 5 from rfl,
    show addr + (6 : UInt64) = addr + UInt64.ofNat 6 from rfl,
    show addr + (7 : UInt64) = addr + UInt64.ofNat 7 from rfl]
  apply u64_eq_of_testBit; intro i hi
  simp only [u64_tb_or]
  have h0 := u64_byte_shift_tb val 0 i (by omega) hi
  have h1 := u64_byte_shift_tb val 1 i (by omega) hi
  have h2 := u64_byte_shift_tb val 2 i (by omega) hi
  have h3 := u64_byte_shift_tb val 3 i (by omega) hi
  have h4 := u64_byte_shift_tb val 4 i (by omega) hi
  have h5 := u64_byte_shift_tb val 5 i (by omega) hi
  have h6 := u64_byte_shift_tb val 6 i (by omega) hi
  have h7 := u64_byte_shift_tb val 7 i (by omega) hi
  have h0' : (((val &&& 0xFF).toUInt8).toUInt64).toNat.testBit i = (decide (0 ≤ i ∧ i < 8) && val.toNat.testBit i) := by
    simpa [Nat.zero_mul] using h0
  have h1' : (((val >>> 8 &&& 0xFF).toUInt8).toUInt64 <<< 8).toNat.testBit i = (decide (8 ≤ i ∧ i < 16) && val.toNat.testBit i) := by
    simpa using h1
  have h2' : (((val >>> 16 &&& 0xFF).toUInt8).toUInt64 <<< 16).toNat.testBit i = (decide (16 ≤ i ∧ i < 24) && val.toNat.testBit i) := by
    simpa using h2
  have h3' : (((val >>> 24 &&& 0xFF).toUInt8).toUInt64 <<< 24).toNat.testBit i = (decide (24 ≤ i ∧ i < 32) && val.toNat.testBit i) := by
    simpa using h3
  have h4' : (((val >>> 32 &&& 0xFF).toUInt8).toUInt64 <<< 32).toNat.testBit i = (decide (32 ≤ i ∧ i < 40) && val.toNat.testBit i) := by
    simpa using h4
  have h5' : (((val >>> 40 &&& 0xFF).toUInt8).toUInt64 <<< 40).toNat.testBit i = (decide (40 ≤ i ∧ i < 48) && val.toNat.testBit i) := by
    simpa using h5
  have h6' : (((val >>> 48 &&& 0xFF).toUInt8).toUInt64 <<< 48).toNat.testBit i = (decide (48 ≤ i ∧ i < 56) && val.toNat.testBit i) := by
    simpa using h6
  have h7' : (((val >>> 56 &&& 0xFF).toUInt8).toUInt64 <<< 56).toNat.testBit i = (decide (56 ≤ i ∧ i < 64) && val.toNat.testBit i) := by
    simpa using h7
  have hneB : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j → (addr + UInt64.ofNat i == addr + UInt64.ofNat j) = false :=
    fun i j hi hj hij => beq_false_of_ne (hne i j hi hj hij)
  have h0B : ∀ j : Nat, 0 < j → j < 8 → (addr + UInt64.ofNat j == addr) = false :=
    fun j _ hj => beq_false_of_ne (by simpa [show UInt64.ofNat 0 = 0 from rfl] using hne j 0 hj (by omega) (by omega))
  simp only [h0B 1 (by omega) (by omega), h0B 2 (by omega) (by omega),
    h0B 3 (by omega) (by omega), h0B 4 (by omega) (by omega),
    h0B 5 (by omega) (by omega), h0B 6 (by omega) (by omega),
    h0B 7 (by omega) (by omega),
    hneB 2 1 (by omega) (by omega) (by omega),
    hneB 3 1 (by omega) (by omega) (by omega), hneB 3 2 (by omega) (by omega) (by omega),
    hneB 4 1 (by omega) (by omega) (by omega), hneB 4 2 (by omega) (by omega) (by omega), hneB 4 3 (by omega) (by omega) (by omega),
    hneB 5 1 (by omega) (by omega) (by omega), hneB 5 2 (by omega) (by omega) (by omega), hneB 5 3 (by omega) (by omega) (by omega), hneB 5 4 (by omega) (by omega) (by omega),
    hneB 6 1 (by omega) (by omega) (by omega), hneB 6 2 (by omega) (by omega) (by omega), hneB 6 3 (by omega) (by omega) (by omega), hneB 6 4 (by omega) (by omega) (by omega), hneB 6 5 (by omega) (by omega) (by omega),
    hneB 7 1 (by omega) (by omega) (by omega), hneB 7 2 (by omega) (by omega) (by omega), hneB 7 3 (by omega) (by omega) (by omega), hneB 7 4 (by omega) (by omega) (by omega), hneB 7 5 (by omega) (by omega) (by omega), hneB 7 6 (by omega) (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte]
  rw [h0', h1', h2', h3', h4', h5', h6', h7']
  cases val.toNat.testBit i <;> simp <;> omega

theorem readDWordLE_of_eq_outside {m1 m2 : Memory} {addr : UInt64} {lo hi : Nat}
    (hNoWrap : addr.toNat + 8 ≤ 2 ^ 64)
    (hDisj : MemDisjoint64 addr.toNat (addr.toNat + 8) lo hi)
    (hEq : ∀ a : UInt64, (a.toNat < lo ∨ hi ≤ a.toNat) → m1 a = m2 a) :
    readDWordLE m1 addr = readDWordLE m2 addr := by
  unfold readDWordLE
  have hb : ∀ k < 8, m1 (addr + UInt64.ofNat k) = m2 (addr + UInt64.ofNat k) := by
    intro k hk
    apply hEq
    have ha := u64_add_ofNat_toNat (base := addr) (k := k) (by omega)
    rw [ha]
    by_cases hlt : addr.toNat + k < lo
    · exact Or.inl hlt
    · right; exact Nat.le_of_not_lt fun hlt2 =>
        hDisj (addr.toNat + k) ⟨by omega, by omega, by omega, hlt2⟩
  have h0 : m1 addr = m2 addr := by simpa using hb 0 (by omega)
  have h1 : m1 (addr + 1) = m2 (addr + 1) := hb 1 (by omega)
  have h2 : m1 (addr + 2) = m2 (addr + 2) := hb 2 (by omega)
  have h3 : m1 (addr + 3) = m2 (addr + 3) := hb 3 (by omega)
  have h4 : m1 (addr + 4) = m2 (addr + 4) := hb 4 (by omega)
  have h5 : m1 (addr + 5) = m2 (addr + 5) := hb 5 (by omega)
  have h6 : m1 (addr + 6) = m2 (addr + 6) := hb 6 (by omega)
  have h7 : m1 (addr + 7) = m2 (addr + 7) := hb 7 (by omega)
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]

/-! ## 2. Condition Code (`subs` + `csinc`) Equivalence -/

private theorem msb32_eq_ge (x : UInt32) :
    ((x &&& 0x80000000) != 0) = decide (2 ^ 31 ≤ x.toNat) := by
  have hx := x.toBitVec.isLt
  have hmod : (x &&& 0x80000000).toNat = x.toNat &&& 2 ^ 31 := rfl
  by_cases hge : 2 ^ 31 ≤ x.toNat
  · have htb : x.toNat.testBit 31 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      have hx' : x.toNat < 2 ^ 32 := hx
      have hdiv : x.toNat / 2 ^ 31 = 1 := by omega
      rw [hdiv]
    have hne : x.toNat &&& 2 ^ 31 ≠ 0 := by
      intro hz
      have := congrArg (fun n => n.testBit 31) hz
      rw [Nat.testBit_and, Nat.testBit_two_pow_self, htb] at this
      cases this
    simp only [hge, decide_true, bne_iff_ne]
    intro hz
    exact hne (by rw [← hmod, hz]; rfl)
  · have htb : x.toNat.testBit 31 = false := Nat.testBit_lt_two_pow (by omega)
    have hz : x.toNat &&& 2 ^ 31 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases he : 31 = i
      · subst he; rw [htb]; rfl
      · simp [he]
    have h0 : x &&& 0x80000000 = 0 := AArch64V2Lowering.u32_eq_of_toNat_eq (by rw [hmod, hz]; rfl)
    simp [hge, h0]

private theorem msb64_eq_ge (x : UInt64) :
    ((x &&& 0x8000000000000000) != 0) = decide (2 ^ 63 ≤ x.toNat) := by
  have hx := x.toBitVec.isLt
  have hmod : (x &&& 0x8000000000000000).toNat = x.toNat &&& 2 ^ 63 := rfl
  by_cases hge : 2 ^ 63 ≤ x.toNat
  · have htb : x.toNat.testBit 63 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      have hx' : x.toNat < 2 ^ 64 := hx
      have hdiv : x.toNat / 2 ^ 63 = 1 := by omega
      rw [hdiv]
    have hne : x.toNat &&& 2 ^ 63 ≠ 0 := by
      intro hz
      have := congrArg (fun n => n.testBit 63) hz
      rw [Nat.testBit_and, Nat.testBit_two_pow_self, htb] at this
      cases this
    simp only [hge, decide_true, bne_iff_ne]
    intro hz
    exact hne (by rw [← hmod, hz]; rfl)
  · have htb : x.toNat.testBit 63 = false := Nat.testBit_lt_two_pow (by omega)
    have hz : x.toNat &&& 2 ^ 63 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases he : 63 = i
      · subst he; rw [htb]; rfl
      · simp [he]
    have h0 : x &&& 0x8000000000000000 = 0 := u64_eq_of_toNat_eq (by rw [hmod, hz]; rfl)
    simp [hge, h0]

private theorem u64_xor_msb_toNat (x : UInt64) :
    (x ^^^ 0x8000000000000000).toNat =
      if 2 ^ 63 ≤ x.toNat then x.toNat - 2 ^ 63 else x.toNat + 2 ^ 63 := by
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 64
  · rw [u64_tb_xor]
    by_cases hge : 2 ^ 63 ≤ x.toNat
    · rw [ite_eq_left hge]
      by_cases h63 : i = 63
      · subst h63
        have htbX : x.toNat.testBit 63 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
          have : x.toNat / 2 ^ 63 = 1 := by omega
          rw [this]
        have htbM : (0x8000000000000000 : UInt64).toNat.testBit 63 = true := by decide
        have htbR : (x.toNat - 2 ^ 63).testBit 63 = false := Nat.testBit_lt_two_pow (by omega)
        rw [htbX, htbM, htbR]; rfl
      · have hi63 : i < 63 := by omega
        have htbM : (0x8000000000000000 : UInt64).toNat.testBit i = false := by
          revert i hi63; decide
        rw [htbM, Bool.xor_false]
        have hmod : x.toNat % 2 ^ 63 = x.toNat - 2 ^ 63 := by omega
        have := Nat.testBit_mod_two_pow x.toNat 63 i
        rw [hmod] at this; simpa [hi63] using this.symm
    · rw [ite_eq_right hge]
      by_cases h63 : i = 63
      · subst h63
        have htbX : x.toNat.testBit 63 = false := Nat.testBit_lt_two_pow (by omega)
        have htbM : (0x8000000000000000 : UInt64).toNat.testBit 63 = true := by decide
        have htbR : (x.toNat + 2 ^ 63).testBit 63 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
          have : (x.toNat + 2 ^ 63) / 2 ^ 63 = 1 := by omega
          rw [this]
        rw [htbX, htbM, htbR]; rfl
      · have hi63 : i < 63 := by omega
        have htbM : (0x8000000000000000 : UInt64).toNat.testBit i = false := by
          revert i hi63; decide
        rw [htbM, Bool.xor_false]
        have hmod : (x.toNat + 2 ^ 63) % 2 ^ 63 = x.toNat := by omega
        have := Nat.testBit_mod_two_pow (x.toNat + 2 ^ 63) 63 i
        rw [hmod] at this; simpa [hi63] using this
  · have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt1 : (x ^^^ 0x8000000000000000).toNat < 2 ^ 64 := (x ^^^ 0x8000000000000000).toBitVec.isLt
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 hpow)]
    symm; split
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) hpow)
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) hpow)

private theorem u64_xor_msb32_toNat (x : UInt64) :
    ((x &&& 0xFFFFFFFF) ^^^ 0x80000000).toNat =
      if 2 ^ 31 ≤ x.toUInt32.toNat then x.toUInt32.toNat - 2 ^ 31 else x.toUInt32.toNat + 2 ^ 31 := by
  have hx : (x &&& 0xFFFFFFFF).toNat = x.toUInt32.toNat := by
    simp only [UInt64.toNat_and, UInt64.toNat_toUInt32]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  have hlt32 : x.toUInt32.toNat < 2 ^ 32 := x.toUInt32.toBitVec.isLt
  have h2_31 : (2 ^ 31 : Nat) = 2147483648 := rfl
  have h2_32 : (2 ^ 32 : Nat) = 4294967296 := rfl
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 32
  · rw [u64_tb_xor, hx]
    by_cases hge : 2 ^ 31 ≤ x.toUInt32.toNat
    · rw [ite_eq_left hge]
      by_cases h31 : i = 31
      · subst h31
        have htbX : x.toUInt32.toNat.testBit 31 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
          have : x.toUInt32.toNat / 2 ^ 31 = 1 := by omega
          rw [this]
        have htbM : (0x80000000 : UInt64).toNat.testBit 31 = true := by decide
        have htbR : (x.toUInt32.toNat - 2 ^ 31).testBit 31 = false := Nat.testBit_lt_two_pow (by omega)
        rw [htbX, htbM, htbR]; rfl
      · have hi31 : i < 31 := by omega
        have htbM : (0x80000000 : UInt64).toNat.testBit i = false := by revert i hi31; decide
        rw [htbM, Bool.xor_false]
        have hmod : x.toUInt32.toNat % 2 ^ 31 = x.toUInt32.toNat - 2 ^ 31 := by omega
        have := Nat.testBit_mod_two_pow x.toUInt32.toNat 31 i
        rw [hmod] at this; simpa [hi31] using this.symm
    · rw [ite_eq_right hge]
      by_cases h31 : i = 31
      · subst h31
        have htbX : x.toUInt32.toNat.testBit 31 = false := Nat.testBit_lt_two_pow (by omega)
        have htbM : (0x80000000 : UInt64).toNat.testBit 31 = true := by decide
        have htbR : (x.toUInt32.toNat + 2 ^ 31).testBit 31 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
          have : (x.toUInt32.toNat + 2 ^ 31) / 2 ^ 31 = 1 := by omega
          rw [this]
        rw [htbX, htbM, htbR]; rfl
      · have hi31 : i < 31 := by omega
        have htbM : (0x80000000 : UInt64).toNat.testBit i = false := by revert i hi31; decide
        rw [htbM, Bool.xor_false]
        have hmod : (x.toUInt32.toNat + 2 ^ 31) % 2 ^ 31 = x.toUInt32.toNat := by omega
        have := Nat.testBit_mod_two_pow (x.toUInt32.toNat + 2 ^ 31) 31 i
        rw [hmod] at this; simpa [hi31] using this
  · have hpow32 : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    by_cases hi64 : i < 64
    · rw [u64_tb_xor, hx]
      have htbX : x.toUInt32.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt32 hpow32)
      have htbM : (0x80000000 : UInt64).toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (0x80000000 : UInt64).toNat < 2 ^ 32) hpow32)
      rw [htbX, htbM]; symm; split
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) hpow32)
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) hpow32)
    · have hpow64 : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have hlt1 : ((x &&& 0xFFFFFFFF) ^^^ 0x80000000).toNat < 2 ^ 64 := ((x &&& 0xFFFFFFFF) ^^^ 0x80000000).toBitVec.isLt
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 hpow64)]
      symm; split
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) hpow32)
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) hpow32)

private theorem subsFlags64_nv_eq_slt (a b : UInt64) :
    ((subsFlags64 a b).n != (subsFlags64 a b).v) = slt64 a b := by
  unfold subsFlags64 slt64
  dsimp only
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have hsub : (a - b).toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat else a.toNat + 2 ^ 64 - b.toNat := by
    by_cases hle : b.toNat ≤ a.toNat
    · simp only [hle, ↓reduceIte]; exact UInt64.toNat_sub_of_le a b hle
    · simp only [hle, ↓reduceIte]
      have hsubDef : (a - b).toNat = (a.toNat + (2 ^ 64 - b.toNat)) % 2 ^ 64 := by
        change (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = (a.toNat + (2 ^ 64 - b.toNat)) % 2 ^ 64
        rw [Nat.add_comm]
      have hlt : a.toNat + (2 ^ 64 - b.toNat) < 2 ^ 64 := by omega
      rw [hsubDef, Nat.mod_eq_of_lt hlt]; omega
  have hltEq : ((a ^^^ 0x8000000000000000) < (b ^^^ 0x8000000000000000)) ↔
      (a ^^^ 0x8000000000000000).toNat < (b ^^^ 0x8000000000000000).toNat := Iff.rfl
  rw [msb64_eq_ge a, msb64_eq_ge b, msb64_eq_ge (a - b), hsub]
  simp only [hltEq, u64_xor_msb_toNat]
  by_cases haH : 2 ^ 63 ≤ a.toNat <;> by_cases hbH : 2 ^ 63 ≤ b.toNat <;>
    by_cases hle : b.toNat ≤ a.toNat
  · simp only [haH, hbH, hle, ↓reduceIte, decide_true, decide_false, bne_self_eq_false,
      Bool.false_and,
      show ¬(2 ^ 63 ≤ a.toNat - b.toNat) by omega]; simp; omega
  · simp only [haH, hbH, hle, ↓reduceIte, decide_true, bne_self_eq_false,
      Bool.false_and,
      show 2 ^ 63 ≤ a.toNat + 2 ^ 64 - b.toNat by omega]; simp; omega
  · simp only [haH, hbH, hle, ↓reduceIte, decide_true, decide_false]
    by_cases hrH : 2 ^ 63 ≤ a.toNat - b.toNat <;> simp [hrH] <;> omega
  · exfalso; omega
  · exfalso; omega
  · simp only [haH, hbH, hle, ↓reduceIte, decide_true, decide_false]
    by_cases hrH : 2 ^ 63 ≤ a.toNat + 2 ^ 64 - b.toNat <;> simp [hrH] <;> omega
  · simp only [haH, hbH, hle, ↓reduceIte, decide_false, bne_self_eq_false,
      Bool.false_and,
      show ¬(2 ^ 63 ≤ a.toNat - b.toNat) by omega]; simp; omega
  · simp only [haH, hbH, hle, ↓reduceIte, decide_true, decide_false, bne_self_eq_false,
      Bool.false_and,
      show 2 ^ 63 ≤ a.toNat + 2 ^ 64 - b.toNat by omega]; simp; omega

private theorem subsFlags32_nv_eq_slt (a b : UInt64) :
    ((subsFlags32 a b).n != (subsFlags32 a b).v) = slt32 a b := by
  unfold subsFlags32 slt32
  dsimp only
  have ha : a.toUInt32.toNat < 2 ^ 32 := a.toUInt32.toBitVec.isLt
  have hb : b.toUInt32.toNat < 2 ^ 32 := b.toUInt32.toBitVec.isLt
  have h2_31 : (2 ^ 31 : Nat) = 2147483648 := rfl
  have h2_32 : (2 ^ 32 : Nat) = 4294967296 := rfl
  have hsub : (a.toUInt32 - b.toUInt32).toNat =
      if b.toUInt32.toNat ≤ a.toUInt32.toNat then a.toUInt32.toNat - b.toUInt32.toNat
      else a.toUInt32.toNat + 2 ^ 32 - b.toUInt32.toNat := by
    by_cases hle : b.toUInt32.toNat ≤ a.toUInt32.toNat
    · simp only [hle, ↓reduceIte]; exact UInt32.toNat_sub_of_le a.toUInt32 b.toUInt32 hle
    · simp only [hle, ↓reduceIte]
      have hsubDef : (a.toUInt32 - b.toUInt32).toNat = (a.toUInt32.toNat + (2 ^ 32 - b.toUInt32.toNat)) % 2 ^ 32 := by
        change (2 ^ 32 - b.toUInt32.toNat + a.toUInt32.toNat) % 2 ^ 32 = (a.toUInt32.toNat + (2 ^ 32 - b.toUInt32.toNat)) % 2 ^ 32
        rw [Nat.add_comm]
      have hlt : a.toUInt32.toNat + (2 ^ 32 - b.toUInt32.toNat) < 2 ^ 32 := by omega
      rw [hsubDef, Nat.mod_eq_of_lt hlt]; omega
  have hltEq : (((a &&& 0xFFFFFFFF) ^^^ 0x80000000) < ((b &&& 0xFFFFFFFF) ^^^ 0x80000000)) ↔
      ((a &&& 0xFFFFFFFF) ^^^ 0x80000000).toNat < ((b &&& 0xFFFFFFFF) ^^^ 0x80000000).toNat := Iff.rfl
  rw [msb32_eq_ge a.toUInt32, msb32_eq_ge b.toUInt32, msb32_eq_ge (a.toUInt32 - b.toUInt32), hsub]
  simp only [hltEq, u64_xor_msb32_toNat]
  by_cases haH : 2 ^ 31 ≤ a.toUInt32.toNat <;> by_cases hbH : 2 ^ 31 ≤ b.toUInt32.toNat <;>
    by_cases hle : b.toUInt32.toNat ≤ a.toUInt32.toNat
  · simp only [haH, hbH, hle, ↓reduceIte, decide_true, decide_false, bne_self_eq_false,
      show ¬(2 ^ 31 ≤ a.toUInt32.toNat - b.toUInt32.toNat) by omega]; simp; simp only [UInt64.toNat_toUInt32] at *; omega
  · simp only [haH, hbH, hle, ↓reduceIte, decide_true, bne_self_eq_false,
      show 2 ^ 31 ≤ a.toUInt32.toNat + 2 ^ 32 - b.toUInt32.toNat by omega]; simp; simp only [UInt64.toNat_toUInt32] at *; omega
  · simp only [haH, hbH, hle, ↓reduceIte, decide_true, decide_false]
    by_cases hrH : 2 ^ 31 ≤ a.toUInt32.toNat - b.toUInt32.toNat <;> simp  <;> simp only [UInt64.toNat_toUInt32] at * <;> omega
  · exfalso; omega
  · exfalso; omega
  · simp only [haH, hbH, hle, ↓reduceIte, decide_true, decide_false]
    by_cases hrH : 2 ^ 31 ≤ a.toUInt32.toNat + 2 ^ 32 - b.toUInt32.toNat <;> simp  <;> simp only [UInt64.toNat_toUInt32] at * <;> omega
  · simp only [haH, hbH, hle, ↓reduceIte, decide_false, bne_self_eq_false,
      show ¬(2 ^ 31 ≤ a.toUInt32.toNat - b.toUInt32.toNat) by omega]; simp; simp only [UInt64.toNat_toUInt32] at *; omega
  · simp only [haH, hbH, hle, ↓reduceIte, decide_true, decide_false, bne_self_eq_false,
      show 2 ^ 31 ≤ a.toUInt32.toNat + 2 ^ 32 - b.toUInt32.toNat by omega]; simp; simp only [UInt64.toNat_toUInt32] at *; omega

theorem evalCond_subsFlags_eq (sf : Bool) (cond : Nat) (a b : UInt64) (op : A64AluOp)
    (h : condToCmpOp sf cond = some op) :
    (if evalCond (if sf then subsFlags64 a b else subsFlags32 a b) cond then (0 : UInt64) else 1) =
      evalA64Alu op a b := by
  have hsubEq64 : ∀ x y : UInt64, (x - y == 0) = (x == y) := fun x y => by
    by_cases he : x = y
    · subst he; simp
    · have hne : x - y ≠ 0 := fun hz => he (by
        apply AArch64V2Lowering.u64_eq_of_toNat_eq
        have h1 := congrArg UInt64.toNat hz
        rw [UInt64.toNat_zero] at h1
        have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
        have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
        have hy : y.toNat < 2 ^ 64 := y.toBitVec.isLt
        by_cases hle : y.toNat ≤ x.toNat
        · rw [UInt64.toNat_sub_of_le x y hle] at h1; omega
        · have hsub' : (x - y).toNat = (x.toNat + (2 ^ 64 - y.toNat)) % 2 ^ 64 := by
            change (2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 = (x.toNat + (2 ^ 64 - y.toNat)) % 2 ^ 64
            rw [Nat.add_comm]
          have hlt : x.toNat + (2 ^ 64 - y.toNat) < 2 ^ 64 := by omega
          rw [hsub', Nat.mod_eq_of_lt hlt] at h1; omega)
      rw [beq_false_of_ne hne, beq_false_of_ne he]
  have hsubEq32 : ∀ x y : UInt32, (x - y == 0) = (x == y) := fun x y => by
    by_cases he : x = y
    · subst he; simp
    · have hne : x - y ≠ 0 := fun hz => he (by
        apply AArch64V2Lowering.u32_eq_of_toNat_eq
        have h1 := congrArg UInt32.toNat hz
        rw [UInt32.toNat_zero] at h1
        have h2_32 : (2 ^ 32 : Nat) = 4294967296 := rfl
        have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
        have hy : y.toNat < 2 ^ 32 := y.toBitVec.isLt
        by_cases hle : y.toNat ≤ x.toNat
        · rw [UInt32.toNat_sub_of_le x y hle] at h1; omega
        · have hsub' : (x - y).toNat = (x.toNat + (2 ^ 32 - y.toNat)) % 2 ^ 32 := by
            change (2 ^ 32 - y.toNat + x.toNat) % 2 ^ 32 = (x.toNat + (2 ^ 32 - y.toNat)) % 2 ^ 32
            rw [Nat.add_comm]
          have hlt : x.toNat + (2 ^ 32 - y.toNat) < 2 ^ 32 := by omega
          rw [hsub', Nat.mod_eq_of_lt hlt] at h1; omega)
      rw [beq_false_of_ne hne, beq_false_of_ne he]
  have hslt64_eq : ∀ x y : UInt64, slt64 x y = false → slt64 y x = false → x = y := by
    intro x y h1 h2
    have hx : ∀ x y : UInt64, x.toNat = y.toNat → x = y := fun _ _ => AArch64V2Lowering.u64_eq_of_toNat_eq
    unfold slt64 at h1 h2
    simp only [decide_eq_false_iff_not] at h1 h2
    have he : x ^^^ 0x8000000000000000 = y ^^^ 0x8000000000000000 :=
      hx _ _ (Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1))
    have := congrArg (fun z => z ^^^ 0x8000000000000000) he
    simpa [UInt64.xor_assoc] using this
  have hslt32_eq : ∀ x y : UInt64, slt32 x y = false → slt32 y x = false → x.toUInt32 = y.toUInt32 := by
    intro x y h1 h2
    unfold slt32 at h1 h2
    simp only [decide_eq_false_iff_not] at h1 h2
    have hzx : ∀ z : UInt64, (z &&& 0xFFFFFFFF) = z.toUInt32.toUInt64 := fun z =>
      AArch64V2Lowering.u64_eq_of_toNat_eq (by
        simp only [UInt64.toNat_and, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
        exact Nat.and_two_pow_sub_one_eq_mod z.toNat 32)
    have he : x.toUInt32.toUInt64 ^^^ 0x80000000 = y.toUInt32.toUInt64 ^^^ 0x80000000 :=
      AArch64V2Lowering.u64_eq_of_toNat_eq (by
        rw [← hzx x, ← hzx y]
        exact Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1))
    have he' : x.toUInt32.toUInt64 = y.toUInt32.toUInt64 := by
      have := congrArg (fun z => z ^^^ 0x80000000) he
      simpa [UInt64.xor_assoc] using this
    exact AArch64V2Lowering.u32_eq_of_toNat_eq (by
      have := congrArg UInt64.toNat he'
      simpa [UInt32.toNat_toUInt64] using this)
  have hle_of_not_lt64 : ∀ x y : UInt64, slt64 x y = false → slt64 y x = true ∨ x = y := by
    intro x y h1
    by_cases he : x = y
    · exact Or.inr he
    · left
      cases h2 : slt64 y x with
      | true => rfl
      | false => exact absurd (hslt64_eq x y h1 h2) he
  have hle_of_not_lt32 : ∀ x y : UInt64, slt32 x y = false → slt32 y x = true ∨ x.toUInt32 = y.toUInt32 := by
    intro x y h1
    by_cases he : x.toUInt32 = y.toUInt32
    · exact Or.inr he
    · left
      cases h2 : slt32 y x with
      | true => rfl
      | false => exact absurd (hslt32_eq x y h1 h2) he
  have hneq_of_lt64 : ∀ x y : UInt64, slt64 x y = true → x ≠ y ∧ slt64 y x = false := by
    intro x y h1
    unfold slt64 at h1 ⊢
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 ⊢
    have hlt : (x ^^^ 0x8000000000000000).toNat < (y ^^^ 0x8000000000000000).toNat := h1
    exact ⟨fun e => by subst e; exact Nat.lt_irrefl _ hlt, Nat.not_lt_of_ge (Nat.le_of_lt hlt)⟩
  have hneq_of_lt32 : ∀ x y : UInt64, slt32 x y = true → x.toUInt32 ≠ y.toUInt32 ∧ slt32 y x = false := by
    intro x y h1
    unfold slt32 at h1 ⊢
    have hzx : ∀ z : UInt64, (z &&& 0xFFFFFFFF).toNat = z.toUInt32.toNat := fun z => by
      rw [UInt64.toNat_and, UInt64.toNat_toUInt32]; exact Nat.and_two_pow_sub_one_eq_mod z.toNat 32
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 ⊢
    have hlt : ((x &&& 0xFFFFFFFF) ^^^ 0x80000000).toNat < ((y &&& 0xFFFFFFFF) ^^^ 0x80000000).toNat := h1
    refine ⟨fun e => ?_, Nat.not_lt_of_ge (Nat.le_of_lt hlt)⟩
    have heq : ((x &&& 0xFFFFFFFF) ^^^ 0x80000000).toNat = ((y &&& 0xFFFFFFFF) ^^^ 0x80000000).toNat := by
      simp only [UInt64.toNat_xor, hzx, e]
    omega
  unfold condToCmpOp at h
  cases sf with
  | true =>
      simp only [↓reduceIte] at h ⊢
      have hz := hsubEq64 a b
      have hnv := subsFlags64_nv_eq_slt a b
      by_cases c1 : cond == condNe; · simp only [c1, ↓reduceIte, Option.some.injEq] at h; subst h; simp only [beq_iff_eq] at c1; subst c1; simp [evalCond, condNe, evalA64Alu, cmpBool, subsFlags64, hz]
      simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c2 : cond == condEq; · simp only [c2, ↓reduceIte, Option.some.injEq] at h; subst h; simp only [beq_iff_eq] at c2; subst c2; simp [evalCond, condEq, evalA64Alu, cmpBool, subsFlags64, hz]
      simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
      have hnvE : ((subsFlags64 a b).n == (subsFlags64 a b).v) = !slt64 a b := by
        rw [← hnv]; cases (subsFlags64 a b).n <;> cases (subsFlags64 a b).v <;> rfl
      have hzE : (subsFlags64 a b).z = (a == b) := hz
      have hcE : (subsFlags64 a b).c = decide (b ≤ a) := rfl
      have hge_eq : ((subsFlags64 a b).n == (subsFlags64 a b).v) = !slt64 a b := hnvE
      have hltU_eq : decide (a < b) = !decide (b ≤ a) := by
        by_cases hle : b ≤ a
        · simp only [hle, decide_true, Bool.not_true]
          rw [UInt64.le_iff_toNat_le] at hle; exact decide_eq_false (by rw [UInt64.lt_iff_toNat_lt]; omega)
        · simp only [hle, decide_false, Bool.not_false]
          rw [UInt64.le_iff_toNat_le] at hle; exact decide_eq_true (by rw [UInt64.lt_iff_toNat_lt]; omega)
      have hleU_eq : decide (a ≤ b) = (!decide (b ≤ a) || (a == b)) := by
        by_cases he : a = b
        · subst he; simp 
        · have hne : a.toNat ≠ b.toNat := fun hn => he (AArch64V2Lowering.u64_eq_of_toNat_eq hn)
          by_cases hle : b ≤ a
          · have hlt' : ¬(a ≤ b) := by rw [UInt64.le_iff_toNat_le] at hle ⊢; omega
            simp [hle, beq_false_of_ne he, hlt']
          · have hle' : a ≤ b := by rw [UInt64.le_iff_toNat_le] at hle ⊢; omega
            simp [hle, beq_false_of_ne he, hle']
      by_cases c3 : cond == condHs; · rw [ite_eq_left c3] at h; cases Option.some.inj h; have := beq_iff_eq.mp c3; subst this; simp only [evalCond, condHs, evalA64Alu, cmpBool, hcE]; by_cases hle : b ≤ a <;> simp [hle, hltU_eq]
      simp only [c3, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c4 : cond == condHi; · simp only [c4, ↓reduceIte, Option.some.injEq] at h; subst h; simp only [beq_iff_eq] at c4; subst c4; simp only [evalCond, condHi, evalA64Alu, cmpBool, hcE, hzE]; by_cases he : a = b <;> by_cases hle : b ≤ a <;> simp [he, hle, hleU_eq]
      simp only [c4, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c5 : cond == condLs
      · simp only [c5, ↓reduceIte, Option.some.injEq] at h; subst h; simp only [beq_iff_eq] at c5; subst c5
        simp only [evalCond, condLs, evalA64Alu, cmpBool, hcE, hzE]
        by_cases he : a = b
        · subst he; simp 
        · by_cases hle : b ≤ a
          · have hgt : b < a := by
              rw [UInt64.le_iff_toNat_le] at hle
              have hne : a.toNat ≠ b.toNat := fun hn => he (AArch64V2Lowering.u64_eq_of_toNat_eq hn)
              exact UInt64.lt_iff_toNat_lt.mpr (by omega)
            simp [beq_false_of_ne he, hle, hgt]
          · have hgt : ¬(b < a) := by
              rw [UInt64.le_iff_toNat_le] at hle; rw [UInt64.lt_iff_toNat_lt]; omega
            simp [beq_false_of_ne he, hle, hgt]
      simp only [c5, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c6 : cond == condLo; · simp only [c6, ↓reduceIte, Option.some.injEq] at h; subst h; simp only [beq_iff_eq] at c6; subst c6; simp only [evalCond, condLo, evalA64Alu, cmpBool, hcE]; by_cases hle : b ≤ a <;> simp [hle]
      simp only [c6, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c7 : cond == condGe; · simp only [c7, ↓reduceIte, Option.some.injEq] at h; subst h; simp only [beq_iff_eq] at c7; subst c7; simp only [evalCond, condGe, evalA64Alu, cmpBool, hge_eq]; cases hsl : slt64 a b <;> rfl
      simp only [c7, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c8 : cond == condGt; · simp only [c8, ↓reduceIte, Option.some.injEq] at h; subst h; simp only [beq_iff_eq] at c8; subst c8; simp only [evalCond, condGt, evalA64Alu, cmpBool, hge_eq, hzE]; cases hsl : slt64 a b with | true => have ⟨hne, hf⟩ := hneq_of_lt64 a b hsl; simp [hf, beq_false_of_ne hne] | false => cases hle_of_not_lt64 a b hsl with | inl ht => have ⟨hne, _⟩ := hneq_of_lt64 b a ht; simp [ht, beq_false_of_ne hne.symm] | inr heq64 => subst heq64; simp [slt64]
      simp only [c8, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c9 : cond == condLe; · simp only [c9, ↓reduceIte, Option.some.injEq] at h; subst h; simp only [beq_iff_eq] at c9; subst c9; simp only [evalCond, condLe, evalA64Alu, cmpBool, hge_eq, hzE]; cases hsl : slt64 a b with | true => have ⟨hne, hf⟩ := hneq_of_lt64 a b hsl; simp [hf, beq_false_of_ne hne] | false => cases hle_of_not_lt64 a b hsl with | inl ht => have ⟨hne, _⟩ := hneq_of_lt64 b a ht; simp [ht, beq_false_of_ne hne.symm] | inr heq64 => subst heq64; simp [slt64]
      simp only [c9, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c10 : cond == condLt; · simp only [c10, ↓reduceIte, Option.some.injEq] at h; subst h; simp only [beq_iff_eq] at c10; subst c10; simp only [evalCond, condLt, evalA64Alu, cmpBool, hge_eq]; cases hsl : slt64 a b <;> rfl
      simp only [c10, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hz := hsubEq32 a.toUInt32 b.toUInt32
      have hnv := subsFlags32_nv_eq_slt a b
      have hnvE : ((subsFlags32 a b).n == (subsFlags32 a b).v) = !slt32 a b := by
        rw [← hnv]; cases (subsFlags32 a b).n <;> cases (subsFlags32 a b).v <;> rfl
      have hzE : (subsFlags32 a b).z = (a.toUInt32 == b.toUInt32) := hz
      have hcE : (subsFlags32 a b).c = decide (b.toUInt32 ≤ a.toUInt32) := rfl
      have hltU_eq : decide (a.toUInt32 < b.toUInt32) = !decide (b.toUInt32 ≤ a.toUInt32) := by
        by_cases hle : b.toUInt32 ≤ a.toUInt32
        · simp only [hle, decide_true, Bool.not_true, decide_eq_false_iff_not]; rw [UInt32.le_iff_toNat_le] at hle; rw [UInt32.lt_iff_toNat_lt]; omega
        · simp only [hle, decide_false, Bool.not_false, decide_eq_true_eq]; rw [UInt32.le_iff_toNat_le] at hle; rw [UInt32.lt_iff_toNat_lt]; omega
      have hleU_eq : decide (a.toUInt32 ≤ b.toUInt32) = (!decide (b.toUInt32 ≤ a.toUInt32) || (a.toUInt32 == b.toUInt32)) := by
        by_cases he : a.toUInt32 = b.toUInt32
        · simp [he]
        · have hne : a.toUInt32.toNat ≠ b.toUInt32.toNat := fun hn => he (AArch64V2Lowering.u32_eq_of_toNat_eq hn)
          by_cases hle : b.toUInt32 ≤ a.toUInt32
          · have hlt' : ¬(a.toUInt32 ≤ b.toUInt32) := by rw [UInt32.le_iff_toNat_le] at hle ⊢; omega
            simp [hle, beq_false_of_ne he, hlt']
          · have hle' : a.toUInt32 ≤ b.toUInt32 := by rw [UInt32.le_iff_toNat_le] at hle ⊢; omega
            simp [hle, beq_false_of_ne he, hle']
      by_cases c1 : cond == condNe; · rw [ite_eq_left c1] at h; cases Option.some.inj h; have := beq_iff_eq.mp c1; subst this; simp [evalCond, condNe, evalA64Alu, cmpBool, hzE]
      rw [ite_eq_right c1] at h
      by_cases c2 : cond == condEq; · rw [ite_eq_left c2] at h; cases Option.some.inj h; have := beq_iff_eq.mp c2; subst this; simp [evalCond, condEq, evalA64Alu, cmpBool, hzE]
      rw [ite_eq_right c2] at h
      by_cases c3 : cond == condHs
      · rw [ite_eq_left c3] at h; cases Option.some.inj h; have := beq_iff_eq.mp c3; subst this
        simp only [evalCond, condHs, evalA64Alu, cmpBool, hcE]
        by_cases hle : b.toUInt32 ≤ a.toUInt32
        · have hlt' : ¬(a.toUInt32 < b.toUInt32) := by rw [UInt32.le_iff_toNat_le] at hle; rw [UInt32.lt_iff_toNat_lt]; omega
          simp [hle, hlt']
        · have hlt' : a.toUInt32 < b.toUInt32 := by rw [UInt32.le_iff_toNat_le] at hle; rw [UInt32.lt_iff_toNat_lt]; omega
          simp [hle, hlt']
      rw [ite_eq_right c3] at h
      by_cases c4 : cond == condHi
      · rw [ite_eq_left c4] at h; cases Option.some.inj h; have := beq_iff_eq.mp c4; subst this
        simp only [evalCond, condHi, evalA64Alu, cmpBool, hcE, hzE]
        by_cases he : a.toUInt32 = b.toUInt32
        · simp [he]
        · by_cases hle : b.toUInt32 ≤ a.toUInt32
          · have hlt' : ¬(a.toUInt32 ≤ b.toUInt32) := by
              have hne : a.toUInt32.toNat ≠ b.toUInt32.toNat := fun hn => he (AArch64V2Lowering.u32_eq_of_toNat_eq hn)
              rw [UInt32.le_iff_toNat_le] at hle ⊢; omega
            simp [beq_false_of_ne he, hle, hlt']
          · have hlt' : a.toUInt32 ≤ b.toUInt32 := by rw [UInt32.le_iff_toNat_le] at hle ⊢; omega
            simp [beq_false_of_ne he, hle, hlt']
      rw [ite_eq_right c4] at h
      by_cases c5 : cond == condLs
      · rw [ite_eq_left c5] at h; cases Option.some.inj h; have := beq_iff_eq.mp c5; subst this
        simp only [evalCond, condLs, evalA64Alu, cmpBool, hcE, hzE]
        by_cases he : a.toUInt32 = b.toUInt32
        · simp [he]
        · by_cases hle : b.toUInt32 ≤ a.toUInt32
          · have hgt : b.toUInt32 < a.toUInt32 := by
              have hne : a.toUInt32.toNat ≠ b.toUInt32.toNat := fun hn => he (AArch64V2Lowering.u32_eq_of_toNat_eq hn)
              rw [UInt32.le_iff_toNat_le] at hle; exact UInt32.lt_iff_toNat_lt.mpr (by omega)
            simp [beq_false_of_ne he, hle, hgt]
          · have hgt : ¬(b.toUInt32 < a.toUInt32) := by
              rw [UInt32.le_iff_toNat_le] at hle; rw [UInt32.lt_iff_toNat_lt]; omega
            simp [beq_false_of_ne he, hle, hgt]
      rw [ite_eq_right c5] at h
      by_cases c6 : cond == condLo; · rw [ite_eq_left c6] at h; cases Option.some.inj h; have := beq_iff_eq.mp c6; subst this; simp only [evalCond, condLo, evalA64Alu, cmpBool, hcE]; by_cases hle : b.toUInt32 ≤ a.toUInt32 <;> simp [hle]
      rw [ite_eq_right c6] at h
      by_cases c7 : cond == condGe; · rw [ite_eq_left c7] at h; cases Option.some.inj h; have := beq_iff_eq.mp c7; subst this; simp only [evalCond, condGe, evalA64Alu, cmpBool, hnvE]; cases hsl : slt32 a b <;> rfl
      rw [ite_eq_right c7] at h
      by_cases c8 : cond == condGt
      · rw [ite_eq_left c8] at h; cases Option.some.inj h; have := beq_iff_eq.mp c8; subst this
        simp only [evalCond, condGt, evalA64Alu, cmpBool, hnvE, hzE]
        cases hsl : slt32 a b with
        | true => have ⟨hne, hf⟩ := hneq_of_lt32 a b hsl; simp [hf, beq_false_of_ne hne]
        | false =>
          cases hle_of_not_lt32 a b hsl with
          | inl ht => have ⟨hne, _⟩ := hneq_of_lt32 b a ht; simp [ht, beq_false_of_ne hne.symm]
          | inr hEq32 =>
            have hzf : slt32 b a = false := by
              unfold slt32
              have hzx : ∀ z : UInt64, (z &&& 0xFFFFFFFF).toNat = z.toUInt32.toNat := fun z => by
                rw [UInt64.toNat_and, UInt64.toNat_toUInt32]; exact Nat.and_two_pow_sub_one_eq_mod z.toNat 32
              simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
              rw [show ((b &&& 0xFFFFFFFF) ^^^ 0x80000000).toNat = ((a &&& 0xFFFFFFFF) ^^^ 0x80000000).toNat by
                simp [UInt64.toNat_xor, hzx, hEq32]]
              exact Nat.lt_irrefl _
            simp [hEq32, hzf]
      rw [ite_eq_right c8] at h
      by_cases c9 : cond == condLe
      · rw [ite_eq_left c9] at h; cases Option.some.inj h; have := beq_iff_eq.mp c9; subst this
        simp only [evalCond, condLe, evalA64Alu, cmpBool, hnvE, hzE]
        cases hsl : slt32 a b with
        | true => have ⟨hne, hf⟩ := hneq_of_lt32 a b hsl; simp [hf, beq_false_of_ne hne]
        | false =>
          cases hle_of_not_lt32 a b hsl with
          | inl ht => have ⟨hne, _⟩ := hneq_of_lt32 b a ht; simp [ht, beq_false_of_ne hne.symm]
          | inr hEq32 =>
            have hzf : slt32 b a = false := by
              unfold slt32
              have hzx : ∀ z : UInt64, (z &&& 0xFFFFFFFF).toNat = z.toUInt32.toNat := fun z => by
                rw [UInt64.toNat_and, UInt64.toNat_toUInt32]; exact Nat.and_two_pow_sub_one_eq_mod z.toNat 32
              simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
              rw [show ((b &&& 0xFFFFFFFF) ^^^ 0x80000000).toNat = ((a &&& 0xFFFFFFFF) ^^^ 0x80000000).toNat by
                simp [UInt64.toNat_xor, hzx, hEq32]]
              exact Nat.lt_irrefl _
            simp [hEq32, hzf]
      rw [ite_eq_right c9] at h
      by_cases c10 : cond == condLt; · simp only [c10, ↓reduceIte, Option.some.injEq] at h; subst h; simp only [beq_iff_eq] at c10; subst c10; simp only [evalCond, condLt, evalA64Alu, cmpBool, hnvE]; cases hsl : slt32 a b <;> rfl
      simp only [c10, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-! ## 2b. Linear-Memory Load/Store Equivalence (`stepInstr` vs `memLoadLE`/`memStoreLE`) -/

private theorem memLoadLE_go_eq (mem : List UInt8) (n a : Nat) :
    ∀ (i : Nat) (acc : UInt64),
      memLoadLE.go mem n a i acc =
        if i < n then
          memLoadLE.go mem n a (i + 1) (acc ||| ((mem.getD (a + i) 0).toUInt64 <<< UInt64.ofNat (i * 8)))
        else acc := by
  intro i acc; rw [memLoadLE.go]

private theorem memStoreLE_go_eq (val : UInt64) (n a : Nat) :
    ∀ (i : Nat) (cur : List UInt8),
      memStoreLE.go val n a i cur =
        if i < n then
          memStoreLE.go val n a (i + 1) (cur.set (a + i) ((val >>> UInt64.ofNat (i * 8)) &&& 0xFF).toUInt8)
        else cur := by
  intro i cur; rw [memStoreLE.go]

private theorem memLoadLE_ok_bounds {linMem : List UInt8} {off : UInt32} {width : MemWidth} {raw : UInt64}
    (h : memLoadLE linMem off width = .ok raw) :
    off.toNat % width.bytes = 0 ∧ off.toNat + width.bytes ≤ linMem.length ∧
      raw = memLoadLE.go linMem width.bytes off.toNat 0 0 := by
  unfold memLoadLE at h
  dsimp only at h
  by_cases hmod : (off.toNat % width.bytes != 0) = true
  · rw [ite_eq_left hmod] at h; cases h
  · rw [ite_eq_right hmod] at h
    by_cases hbd : (width.bytes > linMem.length || off.toNat > linMem.length - width.bytes) = true
    · rw [ite_eq_left hbd] at h; cases h
    · rw [ite_eq_right hbd] at h
      simp only [Except.ok.injEq] at h
      have hm : off.toNat % width.bytes = 0 := by
        have hf : (off.toNat % width.bytes != 0) = false := Bool.eq_false_iff.mpr hmod
        simpa [bne] using hf
      have hb : off.toNat + width.bytes ≤ linMem.length := by
        have hf : (width.bytes > linMem.length || off.toNat > linMem.length - width.bytes) = false :=
          Bool.eq_false_iff.mpr hbd
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hf
        omega
      exact ⟨hm, hb, h.symm⟩

private theorem memStoreLE_ok_bounds {linMem linMem' : List UInt8} {off : UInt32} {width : MemWidth} {val : UInt64}
    (h : memStoreLE linMem off width val = .ok linMem') :
    off.toNat % width.bytes = 0 ∧ off.toNat + width.bytes ≤ linMem.length ∧
      linMem' = memStoreLE.go val width.bytes off.toNat 0 linMem := by
  unfold memStoreLE at h
  dsimp only at h
  by_cases hmod : (off.toNat % width.bytes != 0) = true
  · rw [ite_eq_left hmod] at h; cases h
  · rw [ite_eq_right hmod] at h
    by_cases hbd : (width.bytes > linMem.length || off.toNat > linMem.length - width.bytes) = true
    · rw [ite_eq_left hbd] at h; cases h
    · rw [ite_eq_right hbd] at h
      simp only [Except.ok.injEq] at h
      have hm : off.toNat % width.bytes = 0 := by
        have hf : (off.toNat % width.bytes != 0) = false := Bool.eq_false_iff.mpr hmod
        simpa [bne] using hf
      have hb : off.toNat + width.bytes ≤ linMem.length := by
        have hf : (width.bytes > linMem.length || off.toNat > linMem.length - width.bytes) = false :=
          Bool.eq_false_iff.mpr hbd
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hf
        omega
      exact ⟨hm, hb, h.symm⟩

private theorem memLoadLE_byte_val {linMem : List UInt8} {off : UInt32} {raw : UInt64}
    (h : memLoadLE linMem off .byte = .ok raw) :
    off.toNat < linMem.length ∧ raw = (linMem[off.toNat]'(by
      have := (memLoadLE_ok_bounds h).2.1; simp only [MemWidth.bytes] at this; omega)).toUInt64 := by
  obtain ⟨_, hlt, hgo⟩ := memLoadLE_ok_bounds h
  simp only [MemWidth.bytes] at hlt hgo
  refine ⟨by omega, ?_⟩
  refine hgo.trans ?_
  rw [memLoadLE_go_eq]
  simp only [Nat.zero_lt_one, ↓reduceIte, Nat.add_zero, Nat.zero_mul]
  rw [memLoadLE_go_eq]
  simp only [Nat.lt_irrefl, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show off.toNat < linMem.length by omega), Option.getD_some]
  simp

private theorem memLoadLE_half_val {linMem : List UInt8} {off : UInt32} {raw : UInt64}
    (h : memLoadLE linMem off .half = .ok raw) :
    off.toNat % 2 = 0 ∧ off.toNat + 2 ≤ linMem.length ∧
      raw = (linMem[off.toNat]'(by
        have := (memLoadLE_ok_bounds h).2.1; simp only [MemWidth.bytes] at this; omega)).toUInt64 |||
        ((linMem[off.toNat + 1]'(by
        have := (memLoadLE_ok_bounds h).2.1; simp only [MemWidth.bytes] at this; omega)).toUInt64 <<< 8) := by
  obtain ⟨hal, hlt, hgo⟩ := memLoadLE_ok_bounds h
  simp only [MemWidth.bytes] at hal hlt hgo
  refine ⟨hal, hlt, ?_⟩
  refine hgo.trans ?_
  rw [memLoadLE_go_eq]
  simp only [show (0 : Nat) < 2 by omega, ↓reduceIte, Nat.add_zero, Nat.zero_mul]
  rw [memLoadLE_go_eq]
  simp only [show (1 : Nat) < 2 by omega, ↓reduceIte]
  rw [memLoadLE_go_eq]
  simp only [show ¬((2 : Nat) < 2) by omega, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show off.toNat < linMem.length by omega),
    List.getElem?_eq_getElem (show off.toNat + 1 < linMem.length by omega), Option.getD_some]
  simp

private theorem memLoadLE_word_val {linMem : List UInt8} {off : UInt32} {raw : UInt64}
    (h : memLoadLE linMem off .word = .ok raw) :
    off.toNat % 4 = 0 ∧ off.toNat + 4 ≤ linMem.length ∧
      raw = (bytes4ToWordLE
        (linMem[off.toNat]'(by have := (memLoadLE_ok_bounds h).2.1; simp only [MemWidth.bytes] at this; omega))
        (linMem[off.toNat + 1]'(by have := (memLoadLE_ok_bounds h).2.1; simp only [MemWidth.bytes] at this; omega))
        (linMem[off.toNat + 2]'(by have := (memLoadLE_ok_bounds h).2.1; simp only [MemWidth.bytes] at this; omega))
        (linMem[off.toNat + 3]'(by have := (memLoadLE_ok_bounds h).2.1; simp only [MemWidth.bytes] at this; omega))).toUInt64 := by
  obtain ⟨hal, hlt, hgo⟩ := memLoadLE_ok_bounds h
  simp only [MemWidth.bytes] at hal hlt hgo
  refine ⟨hal, hlt, ?_⟩
  refine hgo.trans ?_
  rw [memLoadLE_go_eq]
  simp only [show (0 : Nat) < 4 by omega, ↓reduceIte, Nat.add_zero, Nat.zero_mul]
  rw [memLoadLE_go_eq]
  simp only [show (1 : Nat) < 4 by omega, ↓reduceIte]
  rw [memLoadLE_go_eq]
  simp only [show (2 : Nat) < 4 by omega, ↓reduceIte]
  rw [memLoadLE_go_eq]
  simp only [show (3 : Nat) < 4 by omega, ↓reduceIte]
  rw [memLoadLE_go_eq]
  simp only [show ¬((4 : Nat) < 4) by omega, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show off.toNat < linMem.length by omega),
    List.getElem?_eq_getElem (show off.toNat + 1 < linMem.length by omega),
    List.getElem?_eq_getElem (show off.toNat + 2 < linMem.length by omega),
    List.getElem?_eq_getElem (show off.toNat + 3 < linMem.length by omega), Option.getD_some]
  unfold bytes4ToWordLE
  apply u64_eq_of_testBit; intro i hi
  simp only [u64_tb_or, UInt64.zero_or]
  have hb_eq : ∀ (b : UInt8) (sh : Nat), sh ≤ 24 →
      (b.toUInt32 <<< UInt32.ofNat sh).toUInt64.toNat.testBit i =
        (b.toUInt64 <<< UInt64.ofNat sh).toNat.testBit i := by
    intro b sh hsh
    by_cases h32 : i < 32
    · rw [u32_toUInt64_toNat, tb_shl _ _ (by rw [u32_toNat_ofNat_lt (by omega)]; omega) h32,
          u64_tb_shl _ _ (by rw [u64_ofNat_toNat_lt (by omega)]; omega) hi,
          u32_toNat_ofNat_lt (by omega), u64_ofNat_toNat_lt (by omega)]
      simp only [u8_toUInt32_toNat]; rfl
    · have h1 : (b.toUInt32 <<< UInt32.ofNat sh).toUInt64.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (AArch64V2Lowering.u32_toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : (b.toUInt64 <<< UInt64.ofNat sh).toNat.testBit i = false := by
        rw [u64_tb_shl _ _ (by rw [u64_ofNat_toNat_lt (by omega)]; omega) hi, u64_ofNat_toNat_lt (by omega)]
        by_cases hle : sh ≤ i
        · simp only [hle, decide_true, Bool.true_and]
          have hblt : b.toUInt64.toNat < 2 ^ 8 := b.toBitVec.isLt
          have hpow : 2 ^ 8 ≤ 2 ^ (i - sh) := Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hblt hpow)
        · simp [hle]
      rw [h1, h2]
  have h16 : ∀ x y : UInt32, (x ||| y).toUInt64.toNat.testBit i =
      (x.toUInt64.toNat.testBit i || y.toUInt64.toNat.testBit i) := by
    intro x y
    change (x.toNat ||| y.toNat).testBit i = (x.toNat.testBit i || y.toNat.testBit i)
    exact Nat.testBit_or _ _ _
  have h0b : ∀ (b : UInt8), b.toUInt32.toUInt64.toNat.testBit i = b.toUInt64.toNat.testBit i :=
    fun _ => rfl
  simp only [show UInt64.ofNat (1 * 8) = (8 : UInt64) from rfl,
    show UInt64.ofNat (2 * 8) = (16 : UInt64) from rfl,
    show UInt64.ofNat (3 * 8) = (24 : UInt64) from rfl,
    show UInt64.ofNat (0 * 8) = (0 : UInt64) from rfl,
    UInt64.shiftLeft_zero, h16, h0b]
  have hb8 := (hb_eq (linMem[off.toNat + 1]'(by omega)) 8 (by omega)).symm
  have hb16 := (hb_eq (linMem[off.toNat + 2]'(by omega)) 16 (by omega)).symm
  have hb24 := (hb_eq (linMem[off.toNat + 3]'(by omega)) 24 (by omega)).symm
  simp only [show UInt32.ofNat 8 = (8 : UInt32) from rfl,
    show UInt32.ofNat 16 = (16 : UInt32) from rfl,
    show UInt32.ofNat 24 = (24 : UInt32) from rfl,
    show UInt64.ofNat 8 = (8 : UInt64) from rfl,
    show UInt64.ofNat 16 = (16 : UInt64) from rfl,
    show UInt64.ofNat 24 = (24 : UInt64) from rfl] at hb8 hb16 hb24
  rw [hb8, hb16, hb24]

private theorem memLoadLE_dword_val {linMem : List UInt8} {off : UInt32} {raw : UInt64}
    (h : memLoadLE linMem off .dword = .ok raw) :
    off.toNat % 8 = 0 ∧ off.toNat + 8 ≤ linMem.length ∧
      raw =
        (linMem[off.toNat]'(by have := (memLoadLE_ok_bounds h).2.1; simp only [MemWidth.bytes] at this; omega)).toUInt64 |||
        ((linMem[off.toNat + 1]'(by have := (memLoadLE_ok_bounds h).2.1; simp only [MemWidth.bytes] at this; omega)).toUInt64 <<< 8) |||
        ((linMem[off.toNat + 2]'(by have := (memLoadLE_ok_bounds h).2.1; simp only [MemWidth.bytes] at this; omega)).toUInt64 <<< 16) |||
        ((linMem[off.toNat + 3]'(by have := (memLoadLE_ok_bounds h).2.1; simp only [MemWidth.bytes] at this; omega)).toUInt64 <<< 24) |||
        ((linMem[off.toNat + 4]'(by have := (memLoadLE_ok_bounds h).2.1; simp only [MemWidth.bytes] at this; omega)).toUInt64 <<< 32) |||
        ((linMem[off.toNat + 5]'(by have := (memLoadLE_ok_bounds h).2.1; simp only [MemWidth.bytes] at this; omega)).toUInt64 <<< 40) |||
        ((linMem[off.toNat + 6]'(by have := (memLoadLE_ok_bounds h).2.1; simp only [MemWidth.bytes] at this; omega)).toUInt64 <<< 48) |||
        ((linMem[off.toNat + 7]'(by have := (memLoadLE_ok_bounds h).2.1; simp only [MemWidth.bytes] at this; omega)).toUInt64 <<< 56) := by
  obtain ⟨hal, hlt, hgo⟩ := memLoadLE_ok_bounds h
  simp only [MemWidth.bytes] at hal hlt hgo
  refine ⟨hal, hlt, ?_⟩
  refine hgo.trans ?_
  simp only [memLoadLE_go_eq, show (0 : Nat) < 8 by omega, show (1 : Nat) < 8 by omega,
    show (2 : Nat) < 8 by omega, show (3 : Nat) < 8 by omega,
    show (4 : Nat) < 8 by omega, show (5 : Nat) < 8 by omega,
    show (6 : Nat) < 8 by omega, show (7 : Nat) < 8 by omega,
    show ¬((8 : Nat) < 8) by omega, ↓reduceIte, Nat.add_zero, Nat.zero_mul,
    List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show off.toNat < linMem.length by omega),
    List.getElem?_eq_getElem (show off.toNat + 1 < linMem.length by omega),
    List.getElem?_eq_getElem (show off.toNat + 2 < linMem.length by omega),
    List.getElem?_eq_getElem (show off.toNat + 3 < linMem.length by omega),
    List.getElem?_eq_getElem (show off.toNat + 4 < linMem.length by omega),
    List.getElem?_eq_getElem (show off.toNat + 5 < linMem.length by omega),
    List.getElem?_eq_getElem (show off.toNat + 6 < linMem.length by omega),
    List.getElem?_eq_getElem (show off.toNat + 7 < linMem.length by omega),
    Option.getD_some]
  simp

private theorem mem_load_add (memBase : UInt64) (off : UInt32) (k : Nat) :
    (memBase + off.toUInt64) + UInt64.ofNat k = memBase + UInt64.ofNat (off.toNat + k) := by
  have : memBase + off.toUInt64 = memBase + UInt64.ofNat off.toNat := by
    congr 1; exact AArch64V2Lowering.u64_eq_of_toNat_eq (by rw [u32_toUInt64_toNat, u64_ofNat_toNat_lt (Nat.lt_trans (AArch64V2Lowering.u32_toNat_lt off) (by decide))])
  rw [this, u64_add_ofNat_add]

theorem aarch64_load_matches_memLoadLE {mem : Memory} {memBase : UInt64}
    {linMem : List UInt8} {off : UInt32} {width : MemWidth} {signed dst64 : Bool} {raw : UInt64}
    (hMemAlign : memBase.toNat % 8 = 0)
    (hMemBound : memBase.toNat + linMem.length ≤ 2 ^ 64)
    (hLin : LinearMemLoaded mem memBase linMem)
    (hLoad : memLoadLE linMem off width = .ok raw) :
    let addr := memBase + off.toUInt64
    let expected := if signed then maskSf dst64 (sextToU64 width.asIntTy raw) else raw
    match width, signed, dst64 with
    | .byte, false, false =>
        (mem addr).toUInt64 = expected
    | .byte, true, false =>
        sext8To32 (mem addr).toUInt64 = expected
    | .byte, true, true =>
        sext8To64 (mem addr).toUInt64 = expected
    | .half, false, false =>
        readHalfLE mem addr = some expected
    | .half, true, false =>
        ∃ v, readHalfLE mem addr = some v ∧ sext16To32 v = expected
    | .half, true, true =>
        ∃ v, readHalfLE mem addr = some v ∧ sext16To64 v = expected
    | .word, false, false =>
        ∃ v, readWordLE mem addr = some v ∧ v.toUInt64 = expected
    | .word, true, true =>
        ∃ v, readWordLE mem addr = some v ∧ sext32To64 v.toUInt64 = expected
    | .dword, false, true =>
        readDWordLE mem addr = some expected
    | _, _, _ => True := by
  have hsext8_32 : ∀ x : UInt64, sext8To32 x = maskVal .u32 (sextToU64 .u8 x) := by
    intro x
    unfold sext8To32 maskVal IntTy.mask sextToU64
    dsimp only [IntTy.bitWidth]
    have h1 : ∀ y : UInt64, ((y ||| 0xFFFFFF00) &&& 0xFFFFFFFF) = ((y ||| 0xFFFFFFFFFFFFFF00) &&& 0xFFFFFFFF) := by
      intro y; apply AArch64V2Lowering.u64_eq_of_testBit; intro i hi
      simp only [u64_tb_and, u64_tb_or]
      by_cases h32 : i < 32
      · have hm : (0xFFFFFFFF : UInt64).toNat.testBit i = true := by revert i h32; decide
        have hlo : (0xFFFFFF00 : UInt64).toNat.testBit i = (0xFFFFFFFFFFFFFF00 : UInt64).toNat.testBit i := by
          revert i h32; decide
        rw [hm, hlo]
      · have hm : (0xFFFFFFFF : UInt64).toNat.testBit i = false := by revert i hi h32; decide
        rw [hm, Bool.and_false, Bool.and_false]
    have h2 : ∀ y : UInt64, (y &&& 0xFF) &&& 0xFFFFFFFF = (y &&& 0xFF) := by
      intro y; apply AArch64V2Lowering.u64_eq_of_testBit; intro i hi
      simp only [u64_tb_and]
      have : ∀ j < 64, ((0xFF : UInt64).toNat.testBit j && (0xFFFFFFFF : UInt64).toNat.testBit j) =
          (0xFF : UInt64).toNat.testBit j := by decide
      rw [Bool.and_assoc, this i hi]
    by_cases hm : ((x &&& 0xFF) &&& 0x80) != 0
    · simp only [hm, ↓reduceIte]
      have h' : (x &&& 255).toNat.testBit 7 = true := by
        have hne : ((x &&& 0xFF) &&& 0x80) ≠ 0 := bne_iff_ne.mp hm
        cases htb : (x &&& 255).toNat.testBit 7 with
        | true => rfl
        | false =>
            exfalso; apply hne; apply AArch64V2Lowering.u64_eq_of_toNat_eq
            apply Nat.eq_of_testBit_eq; intro i
            change ((x &&& 255).toNat &&& 2 ^ 7).testBit i = (0 : Nat).testBit i
            rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases he : 7 = i
            · subst he; rw [htb]; rfl
            · simp [he]
      rw [show (x &&& IntTy.u8.mask) = x &&& 0xFF from rfl,
          show IntTy.u8.signBit = 0x80 from rfl,
          show ~~~IntTy.u8.mask = 0xFFFFFFFFFFFFFF00 from rfl, ite_eq_left hm]
      exact h1 (x &&& 0xFF)
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      rw [show (x &&& IntTy.u8.mask) = x &&& 0xFF from rfl,
          show IntTy.u8.signBit = 0x80 from rfl,
          show (x &&& 0xFF &&& 0x80 != 0) = false from by simpa [Bool.not_eq_true] using hm]
      exact (h2 x).symm
  have hsext8_64 : ∀ x : UInt64, sext8To64 x = sextToU64 .u8 x := fun _ => rfl
  have hsext16_32 : ∀ x : UInt64, sext16To32 x = maskVal .u32 (sextToU64 .u16 x) := by
    intro x
    unfold sext16To32 maskVal IntTy.mask sextToU64
    dsimp only [IntTy.bitWidth]
    have h1 : ∀ y : UInt64, ((y ||| 0xFFFF0000) &&& 0xFFFFFFFF) = ((y ||| 0xFFFFFFFFFFFF0000) &&& 0xFFFFFFFF) := by
      intro y; apply AArch64V2Lowering.u64_eq_of_testBit; intro i hi
      simp only [u64_tb_and, u64_tb_or]
      by_cases h32 : i < 32
      · have hm : (0xFFFFFFFF : UInt64).toNat.testBit i = true := by revert i h32; decide
        have hlo : (0xFFFF0000 : UInt64).toNat.testBit i = (0xFFFFFFFFFFFF0000 : UInt64).toNat.testBit i := by
          revert i h32; decide
        rw [hm, hlo]
      · have hm : (0xFFFFFFFF : UInt64).toNat.testBit i = false := by revert i hi h32; decide
        rw [hm, Bool.and_false, Bool.and_false]
    have h2 : ∀ y : UInt64, (y &&& 0xFFFF) &&& 0xFFFFFFFF = (y &&& 0xFFFF) := by
      intro y; apply AArch64V2Lowering.u64_eq_of_testBit; intro i hi
      simp only [u64_tb_and]
      have : ∀ j < 64, ((0xFFFF : UInt64).toNat.testBit j && (0xFFFFFFFF : UInt64).toNat.testBit j) =
          (0xFFFF : UInt64).toNat.testBit j := by decide
      rw [Bool.and_assoc, this i hi]
    by_cases hm : ((x &&& 0xFFFF) &&& 0x8000) != 0
    · simp only [hm, ↓reduceIte]
      have h' : (x &&& 65535).toNat.testBit 15 = true := by
        have hne : ((x &&& 0xFFFF) &&& 0x8000) ≠ 0 := bne_iff_ne.mp hm
        cases htb : (x &&& 65535).toNat.testBit 15 with
        | true => rfl
        | false =>
            exfalso; apply hne; apply AArch64V2Lowering.u64_eq_of_toNat_eq
            apply Nat.eq_of_testBit_eq; intro i
            change ((x &&& 65535).toNat &&& 2 ^ 15).testBit i = (0 : Nat).testBit i
            rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases he : 15 = i
            · subst he; rw [htb]; rfl
            · simp [he]
      rw [show (x &&& IntTy.u16.mask) = x &&& 0xFFFF from rfl,
          show IntTy.u16.signBit = 0x8000 from rfl,
          show ~~~IntTy.u16.mask = 0xFFFFFFFFFFFF0000 from rfl, ite_eq_left hm]
      exact h1 (x &&& 0xFFFF)
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      rw [show (x &&& IntTy.u16.mask) = x &&& 0xFFFF from rfl,
          show IntTy.u16.signBit = 0x8000 from rfl,
          show (x &&& 0xFFFF &&& 0x8000 != 0) = false from by simpa [Bool.not_eq_true] using hm]
      exact (h2 x).symm
  have hsext16_64 : ∀ x : UInt64, sext16To64 x = sextToU64 .u16 x := fun _ => rfl
  have hsext32_64 : ∀ x : UInt64, sext32To64 x = sextToU64 .u32 x := fun _ => rfl
  have haddr_nat : (memBase + off.toUInt64).toNat =
      memBase.toNat + off.toNat := by
    have : memBase + off.toUInt64 = memBase + UInt64.ofNat off.toNat := by
      congr 1; exact AArch64V2Lowering.u64_eq_of_toNat_eq (by rw [u32_toUInt64_toNat, u64_ofNat_toNat_lt (Nat.lt_trans (AArch64V2Lowering.u32_toNat_lt off) (by decide))])
    rw [this]; exact u64_add_ofNat_toNat (by
      have := (memLoadLE_ok_bounds hLoad).2.1
      have : 1 ≤ width.bytes := by cases width <;> decide
      omega)
  have hb_at : ∀ k (hk : off.toNat + k < linMem.length),
      mem ((memBase + off.toUInt64) + UInt64.ofNat k) = linMem[off.toNat + k]'hk := by
    intro k hk; rw [mem_load_add]; exact hLin (off.toNat + k) hk
  cases width with
  | byte =>
      obtain ⟨hlt, hraw⟩ := memLoadLE_byte_val hLoad
      have h0 : mem (memBase + off.toUInt64) = linMem[off.toNat]'hlt := by simpa using hb_at 0 (by omega)
      cases signed <;> cases dst64
      · simp only [Bool.false_eq_true, ↓reduceIte, h0, hraw]
      · simp only 
      · simp only [↓reduceIte, h0, hraw, maskSf, MemWidth.asIntTy, Bool.false_eq_true]
        exact (hsext8_32 _).trans (congrArg (maskVal .u32) (sextToU64_eq_of_width_eq (ty1 := .u8) (ty2 := .i8) rfl _))
      · simp only [↓reduceIte, h0, hraw, maskSf, MemWidth.asIntTy]
        exact (hsext8_64 _).trans (sextToU64_eq_of_width_eq (ty1 := .u8) (ty2 := .i8) rfl _)
  | half =>
      obtain ⟨hal, hlt, hraw⟩ := memLoadLE_half_val hLoad
      have h0 : mem (memBase + off.toUInt64) = linMem[off.toNat]'(by omega) := by simpa using hb_at 0 (by omega)
      have h1 : mem (memBase + off.toUInt64 + 1) = linMem[off.toNat + 1]'(by omega) := hb_at 1 (by omega)
      have hrh : readHalfLE mem (memBase + off.toUInt64) = some raw := by
        unfold readHalfLE
        have hal' : (memBase + off.toUInt64).toNat % 2 = 0 := by omega
        simp only [hal', beq_self_eq_true, ↓reduceIte, h0, h1, hraw]
      cases signed <;> cases dst64
      · simpa only [Bool.false_eq_true, ↓reduceIte] using hrh
      · trivial
      · refine ⟨raw, hrh, ?_⟩
        simp only [↓reduceIte, maskSf, MemWidth.asIntTy, Bool.false_eq_true]
        exact (hsext16_32 _).trans (congrArg (maskVal .u32) (sextToU64_eq_of_width_eq (ty1 := .u16) (ty2 := .i16) rfl _))
      · refine ⟨raw, hrh, ?_⟩
        simp only [↓reduceIte, maskSf, MemWidth.asIntTy]
        exact (hsext16_64 _).trans (sextToU64_eq_of_width_eq (ty1 := .u16) (ty2 := .i16) rfl _)
  | word =>
      obtain ⟨hal, hlt, hraw⟩ := memLoadLE_word_val hLoad
      have h0 : mem (memBase + off.toUInt64) = linMem[off.toNat]'(by omega) := by simpa using hb_at 0 (by omega)
      have h1 : mem (memBase + off.toUInt64 + 1) = linMem[off.toNat + 1]'(by omega) := hb_at 1 (by omega)
      have h2 : mem (memBase + off.toUInt64 + 2) = linMem[off.toNat + 2]'(by omega) := hb_at 2 (by omega)
      have h3 : mem (memBase + off.toUInt64 + 3) = linMem[off.toNat + 3]'(by omega) := hb_at 3 (by omega)
      have hal' : (memBase + off.toUInt64).toNat % 4 = 0 := by omega
      have hrw : readWordLE mem (memBase + off.toUInt64) =
          some (bytes4ToWordLE (linMem[off.toNat]'(by omega)) (linMem[off.toNat + 1]'(by omega))
            (linMem[off.toNat + 2]'(by omega)) (linMem[off.toNat + 3]'(by omega))) := by
        unfold readWordLE; simp only [hal', beq_self_eq_true, ↓reduceIte, h0, h1, h2, h3]
      cases signed <;> cases dst64
      · exact ⟨_, hrw, hraw.symm⟩
      · trivial
      · trivial
      · refine ⟨_, hrw, ?_⟩
        simp only [↓reduceIte, maskSf, MemWidth.asIntTy, ← hraw]
        exact (hsext32_64 _).trans (sextToU64_eq_of_width_eq (ty1 := .u32) (ty2 := .i32) rfl _)
  | dword =>
      obtain ⟨hal, hlt, hraw⟩ := memLoadLE_dword_val hLoad
      have h0 : mem (memBase + off.toUInt64) = linMem[off.toNat]'(by omega) := by simpa using hb_at 0 (by omega)
      have h1 : mem (memBase + off.toUInt64 + 1) = linMem[off.toNat + 1]'(by omega) := hb_at 1 (by omega)
      have h2 : mem (memBase + off.toUInt64 + 2) = linMem[off.toNat + 2]'(by omega) := hb_at 2 (by omega)
      have h3 : mem (memBase + off.toUInt64 + 3) = linMem[off.toNat + 3]'(by omega) := hb_at 3 (by omega)
      have h4 : mem (memBase + off.toUInt64 + 4) = linMem[off.toNat + 4]'(by omega) := hb_at 4 (by omega)
      have h5 : mem (memBase + off.toUInt64 + 5) = linMem[off.toNat + 5]'(by omega) := hb_at 5 (by omega)
      have h6 : mem (memBase + off.toUInt64 + 6) = linMem[off.toNat + 6]'(by omega) := hb_at 6 (by omega)
      have h7 : mem (memBase + off.toUInt64 + 7) = linMem[off.toNat + 7]'(by omega) := hb_at 7 (by omega)
      have hal' : (memBase + off.toUInt64).toNat % 8 = 0 := by omega
      cases signed <;> cases dst64
      · trivial
      · unfold readDWordLE
        simp only [Bool.false_eq_true, ↓reduceIte, hal', beq_self_eq_true, h0, h1, h2, h3, h4, h5, h6, h7, hraw]
      · trivial
      · trivial

theorem aarch64_store_matches_memStoreLE {mem : Memory} {memBase : UInt64}
    {linMem linMem' : List UInt8} {off : UInt32} {width : MemWidth} {val : UInt64}
    (hMemAlign : memBase.toNat % 8 = 0)
    (hMemBound : memBase.toNat + linMem.length ≤ 2 ^ 64)
    (hLin : LinearMemLoaded mem memBase linMem)
    (hStore : memStoreLE linMem off width val = .ok linMem') :
    let addr := memBase + off.toUInt64
    ∃ mem' : Memory,
      (match width with
       | .byte  => writeByte mem addr val = mem'
       | .half  => writeHalfLE mem addr val = some mem'
       | .word  => writeWordLE mem addr val = some mem'
       | .dword => writeDWordLE mem addr val = some mem') ∧
      LinearMemLoaded mem' memBase linMem' ∧
      (∀ a : UInt64, (a.toNat < memBase.toNat ∨ memBase.toNat + linMem.length ≤ a.toNat) → mem' a = mem a) := by
  have hLenEq : linMem'.length = linMem.length := memStoreLE_length hStore
  obtain ⟨hMod, hBd, hGo⟩ := memStoreLE_ok_bounds hStore
  have hBounds : off.toNat % width.bytes = 0 ∧ off.toNat + width.bytes ≤ linMem.length := ⟨hMod, hBd⟩
  have haddr_nat : (memBase + off.toUInt64).toNat = memBase.toNat + off.toNat := by
    have : memBase + off.toUInt64 = memBase + UInt64.ofNat off.toNat := by
      congr 1; exact AArch64V2Lowering.u64_eq_of_toNat_eq (by rw [u32_toUInt64_toNat, u64_ofNat_toNat_lt (Nat.lt_trans (AArch64V2Lowering.u32_toNat_lt off) (by decide))])
    rw [this]; exact u64_add_ofNat_toNat (by
      have hwb : 1 ≤ width.bytes := by cases width <;> decide
      omega)
  have hset_ne : ∀ {α : Type} (l : List α) (i j : Nat) (x : α), i ≠ j → (l.set i x)[j]? = l[j]? := by
    intro α l; induction l with
    | nil => intro _ _ _ _; rfl
    | cons _ _ ih => intro i j x hne; cases i with
                     | zero => cases j with | zero => exact absurd rfl hne | succ _ => rfl
                     | succ k => cases j with | zero => rfl | succ j' => exact ih k j' x (fun h => hne (congrArg Nat.succ h))
  have hStore := hGo
  cases width with
  | byte =>
      simp only [MemWidth.bytes] at hGo hBounds
      rw [memStoreLE_go_eq] at hGo; simp only [Nat.zero_lt_one, ↓reduceIte, Nat.add_zero, Nat.zero_mul] at hGo
      rw [memStoreLE_go_eq] at hGo; simp only [Nat.lt_irrefl, ↓reduceIte] at hGo
      refine ⟨writeByte mem (memBase + off.toUInt64) val, rfl, ?_, ?_⟩
      · intro i hi
        have hi' : i < linMem.length := by rw [← hLenEq]; exact hi
        unfold writeByte
        by_cases he : i = off.toNat
        · subst he
          have : memBase + UInt64.ofNat off.toNat = memBase + off.toUInt64 := by
            congr 1; exact AArch64V2Lowering.u64_eq_of_toNat_eq (by rw [u32_toUInt64_toNat, u64_ofNat_toNat_lt (Nat.lt_trans (AArch64V2Lowering.u32_toNat_lt off) (by decide))])
          rw [this]
          simp only [beq_self_eq_true, ↓reduceIte]
          have := congrArg (fun l : List UInt8 => l[off.toNat]?) hGo
          rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by rw [List.length_set]; exact hi'),
              List.getElem_set_self] at this
          exact (Option.some.inj this).symm ▸ rfl
        · have hne : memBase + UInt64.ofNat i ≠ memBase + off.toUInt64 := fun h => by
            have := congrArg UInt64.toNat h
            rw [u64_add_ofNat_toNat (by omega), haddr_nat] at this; omega
          rw [beq_false_of_ne hne]; simp only [Bool.false_eq_true, ↓reduceIte, hLin i hi']
          have := congrArg (fun l : List UInt8 => l[i]?) hGo
          rw [List.getElem?_eq_getElem hi, hset_ne linMem off.toNat i _ (Ne.symm he),
              List.getElem?_eq_getElem hi'] at this
          exact (Option.some.inj this).symm
      · intro a ha; apply writeByte_eq_outside; omega
  | half =>
      simp only [MemWidth.bytes] at hStore hBounds
      rw [memStoreLE_go_eq] at hStore; simp only [show (0 : Nat) < 2 by omega, ↓reduceIte, Nat.add_zero, Nat.zero_mul] at hStore
      rw [memStoreLE_go_eq] at hStore; simp only [show (1 : Nat) < 2 by omega, ↓reduceIte] at hStore
      rw [memStoreLE_go_eq] at hStore; simp only [show ¬((2 : Nat) < 2) by omega, ↓reduceIte] at hStore
      have hal : (memBase + off.toUInt64).toNat % 2 = 0 := by omega
      have hwh : ∃ m', writeHalfLE mem (memBase + off.toUInt64) val = some m' := by
        unfold writeHalfLE; simp only [hal, beq_self_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
      obtain ⟨m', hm'⟩ := hwh
      refine ⟨m', hm', ?_, ?_⟩
      · intro i hi
        have hi' : i < linMem.length := by rw [← hLenEq]; exact hi
        unfold writeHalfLE at hm'; simp only [hal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hm'; subst hm'
        have haddrEq : ∀ k < 2, (memBase + UInt64.ofNat i == (memBase + off.toUInt64) + UInt64.ofNat k) = decide (i = off.toNat + k) := by
          intro k hk
          by_cases he : i = off.toNat + k
          · subst he; rw [mem_load_add, beq_self_eq_true]; simp
          · rw [decide_eq_false he, beq_false_of_ne]; intro h
            have := congrArg UInt64.toNat h
            rw [mem_load_add, u64_add_ofNat_toNat (by omega), u64_add_ofNat_toNat (by omega)] at this; omega
        have hs := congrArg (fun l : List UInt8 => l[i]?) hStore
        by_cases h1 : i = off.toNat + 1
        · subst h1
          have hne0 : (memBase + UInt64.ofNat (off.toNat + 1) == memBase + off.toUInt64) = false := by simp
          have he1 : (memBase + UInt64.ofNat (off.toNat + 1) == memBase + off.toUInt64 + 1) = true := by simpa using haddrEq 1 (by omega)
          simp only [hne0, he1, Bool.false_eq_true, ↓reduceIte]
          rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by simp only [List.length_set]; exact hi'), List.getElem_set_self] at hs
          exact (Option.some.inj hs).symm ▸ rfl
        · by_cases h0 : i = off.toNat
          · subst h0
            have he0 : (memBase + UInt64.ofNat off.toNat == memBase + off.toUInt64) = true := by simp
            simp only [he0, ↓reduceIte]
            rw [List.getElem?_eq_getElem hi, hset_ne _ (off.toNat + 1) off.toNat _ (by omega),
                List.getElem?_eq_getElem (by rw [List.length_set]; exact hi'), List.getElem_set_self] at hs
            exact (Option.some.inj hs).symm ▸ rfl
          · have hne0 : (memBase + UInt64.ofNat i == memBase + off.toUInt64) = false := by simpa [h0] using haddrEq 0 (by omega)
            have hne1 : (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 1) = false := by simpa [h1] using haddrEq 1 (by omega)
            simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte, hLin i hi']
            rw [hset_ne _ (off.toNat + 1) i _ (Ne.symm h1), hset_ne _ off.toNat i _ (Ne.symm h0),
                List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at hs
            exact (Option.some.inj hs).symm
      · intro a ha; exact writeHalfLE_eq_outside hm' (by omega) a (by omega)
  | word =>
      simp only [MemWidth.bytes] at hStore hBounds
      simp only [memStoreLE_go_eq, show (0 : Nat) < 4 by omega, show (1 : Nat) < 4 by omega,
        show (2 : Nat) < 4 by omega, show (3 : Nat) < 4 by omega,
        show ¬((4 : Nat) < 4) by omega, ↓reduceIte, Nat.add_zero, Nat.zero_mul] at hStore
      have hal : (memBase + off.toUInt64).toNat % 4 = 0 := by omega
      have hww : ∃ m', writeWordLE mem (memBase + off.toUInt64) val = some m' := by
        unfold writeWordLE; simp only [hal, beq_self_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
      obtain ⟨m', hm'⟩ := hww
      refine ⟨m', hm', ?_, ?_⟩
      · intro i hi
        have hi' : i < linMem.length := by rw [← hLenEq]; exact hi
        unfold writeWordLE at hm'; simp only [hal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hm'; subst hm'
        have haddrEq : ∀ k < 4, (memBase + UInt64.ofNat i == (memBase + off.toUInt64) + UInt64.ofNat k) = decide (i = off.toNat + k) := by
          intro k hk
          by_cases he : i = off.toNat + k
          · subst he; rw [mem_load_add, beq_self_eq_true]; simp
          · rw [decide_eq_false he, beq_false_of_ne]; intro h
            have := congrArg UInt64.toNat h
            rw [mem_load_add, u64_add_ofNat_toNat (by omega), u64_add_ofNat_toNat (by omega)] at this; omega
        have hs := congrArg (fun l : List UInt8 => l[i]?) hStore
        by_cases h3 : i = off.toNat + 3
        · subst h3
          simp only [show (memBase + UInt64.ofNat (off.toNat + 3) == memBase + off.toUInt64) = false by simp,
            show (memBase + UInt64.ofNat (off.toNat + 3) == memBase + off.toUInt64 + 1) = false by simpa using haddrEq 1 (by omega),
            show (memBase + UInt64.ofNat (off.toNat + 3) == memBase + off.toUInt64 + 2) = false by simpa using haddrEq 2 (by omega),
            show (memBase + UInt64.ofNat (off.toNat + 3) == memBase + off.toUInt64 + 3) = true by simpa using haddrEq 3 (by omega),
            Bool.false_eq_true, ↓reduceIte]
          rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by simp only [List.length_set]; exact hi'), List.getElem_set_self] at hs
          exact (Option.some.inj hs).symm ▸ rfl
        · by_cases h2 : i = off.toNat + 2
          · subst h2
            simp only [show (memBase + UInt64.ofNat (off.toNat + 2) == memBase + off.toUInt64) = false by simp,
              show (memBase + UInt64.ofNat (off.toNat + 2) == memBase + off.toUInt64 + 1) = false by simpa using haddrEq 1 (by omega),
              show (memBase + UInt64.ofNat (off.toNat + 2) == memBase + off.toUInt64 + 2) = true by simpa using haddrEq 2 (by omega),
              Bool.false_eq_true, ↓reduceIte]
            rw [List.getElem?_eq_getElem hi, hset_ne _ (off.toNat + 3) _ _ (by omega),
                List.getElem?_eq_getElem (by simp only [List.length_set]; exact hi'), List.getElem_set_self] at hs
            exact (Option.some.inj hs).symm ▸ rfl
          · by_cases h1 : i = off.toNat + 1
            · subst h1
              simp only [show (memBase + UInt64.ofNat (off.toNat + 1) == memBase + off.toUInt64) = false by simp,
                show (memBase + UInt64.ofNat (off.toNat + 1) == memBase + off.toUInt64 + 1) = true by simpa using haddrEq 1 (by omega),
                Bool.false_eq_true, ↓reduceIte]
              rw [List.getElem?_eq_getElem hi, hset_ne _ (off.toNat + 3) _ _ (by omega), hset_ne _ (off.toNat + 2) _ _ (by omega),
                  List.getElem?_eq_getElem (by simp only [List.length_set]; exact hi'), List.getElem_set_self] at hs
              exact (Option.some.inj hs).symm ▸ rfl
            · by_cases h0 : i = off.toNat
              · subst h0
                simp only [show (memBase + UInt64.ofNat off.toNat == memBase + off.toUInt64) = true by simp, ↓reduceIte]
                rw [List.getElem?_eq_getElem hi, hset_ne _ (off.toNat + 3) _ _ (by omega), hset_ne _ (off.toNat + 2) _ _ (by omega), hset_ne _ (off.toNat + 1) _ _ (by omega),
                    List.getElem?_eq_getElem (by simp only [List.length_set]; exact hi'), List.getElem_set_self] at hs
                exact (Option.some.inj hs).symm ▸ rfl
              · simp only [show (memBase + UInt64.ofNat i == memBase + off.toUInt64) = false by simpa [h0] using haddrEq 0 (by omega),
                  show (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 1) = false by simpa [h1] using haddrEq 1 (by omega),
                  show (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 2) = false by simpa [h2] using haddrEq 2 (by omega),
                  show (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 3) = false by simpa [h3] using haddrEq 3 (by omega),
                  Bool.false_eq_true, ↓reduceIte, hLin i hi']
                rw [hset_ne _ (off.toNat + 3) _ _ (Ne.symm h3), hset_ne _ (off.toNat + 2) _ _ (Ne.symm h2),
                    hset_ne _ (off.toNat + 1) _ _ (Ne.symm h1), hset_ne _ off.toNat _ _ (Ne.symm h0),
                    List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at hs
                exact (Option.some.inj hs).symm
      · intro a ha; exact writeWordLE_eq_outside hm' (by omega) a (by omega)
  | dword =>
      simp only [MemWidth.bytes] at hStore hBounds
      have hal : (memBase + off.toUInt64).toNat % 8 = 0 := by omega
      have hwd : ∃ m', writeDWordLE mem (memBase + off.toUInt64) val = some m' := by
        unfold writeDWordLE; simp only [hal, beq_self_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
      obtain ⟨m', hm'⟩ := hwd
      refine ⟨m', hm', ?_, ?_⟩
      · intro i hi
        have hi' : i < linMem.length := by rw [← hLenEq]; exact hi
        unfold writeDWordLE at hm'; simp only [hal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hm'; subst hm'
        have hgo_spec : ∀ (d : Nat) (k : Nat) (cur : List UInt8),
            d = 8 - k → k ≤ 8 → cur.length = linMem.length →
            (memStoreLE.go val 8 off.toNat k cur)[i]? =
              if off.toNat + k ≤ i ∧ i < off.toNat + 8 then
                some ((val >>> UInt64.ofNat ((i - off.toNat) * 8)) &&& 0xFF).toUInt8
              else cur[i]? := by
          intro d; induction d with
          | zero =>
              intro k cur hd hk _
              have hk8 : k = 8 := by omega
              subst hk8; rw [memStoreLE_go_eq]; simp [show ¬(off.toNat + 8 ≤ i ∧ i < off.toNat + 8) by omega]
          | succ d' ih =>
              intro k cur hd hk hlen
              have hlt : k < 8 := by omega
              rw [memStoreLE_go_eq]; simp only [hlt, ↓reduceIte]
              rw [ih (k + 1) (cur.set (off.toNat + k) _) (by omega) (by omega) (by rw [List.length_set]; exact hlen)]
              by_cases hge : off.toNat + (k + 1) ≤ i ∧ i < off.toNat + 8
              · simp [hge, show off.toNat + k ≤ i ∧ i < off.toNat + 8 by omega]
              · simp only [hge, ↓reduceIte]
                by_cases he : i = off.toNat + k
                · subst he
                  rw [List.getElem?_eq_getElem (by rw [List.length_set]; omega), List.getElem_set_self]
                  simp [show off.toNat + k ≤ off.toNat + k ∧ off.toNat + k < off.toNat + 8 by omega]
                · rw [hset_ne cur (off.toNat + k) i _ (Ne.symm he)]
                  have : ¬(off.toNat + k ≤ i ∧ i < off.toNat + 8) := by omega
                  simp [this]
        have hs := congrArg (fun l : List UInt8 => l[i]?) hStore
        rw [List.getElem?_eq_getElem hi, hgo_spec 8 0 linMem rfl (by omega) rfl] at hs
        have haddrEq : ∀ k < 8, (memBase + UInt64.ofNat i == (memBase + off.toUInt64) + UInt64.ofNat k) = decide (i = off.toNat + k) := by
          intro k hk
          by_cases he : i = off.toNat + k
          · subst he; rw [mem_load_add, beq_self_eq_true]; simp
          · rw [decide_eq_false he, beq_false_of_ne]; intro h
            have := congrArg UInt64.toNat h
            rw [mem_load_add, u64_add_ofNat_toNat (by omega), u64_add_ofNat_toNat (by omega)] at this; omega
        by_cases hwin : off.toNat ≤ i ∧ i < off.toNat + 8
        · have hs' : linMem'[i] = ((val >>> UInt64.ofNat ((i - off.toNat) * 8)) &&& 0xFF).toUInt8 := by
            rw [ite_eq_left ⟨by omega, by omega⟩] at hs
            exact Option.some.inj hs
          rw [hs']
          have haddr_off : ∀ x : Nat, x < 8 →
              (memBase + off.toUInt64 + UInt64.ofNat x).toNat = memBase.toNat + off.toNat + x := by
            intro x hx
            have hmo : memBase + off.toUInt64 = memBase + UInt64.ofNat off.toNat := by
              congr 1; exact AArch64V2Lowering.u64_eq_of_toNat_eq (by
                rw [u32_toUInt64_toNat, u64_ofNat_toNat_lt (by omega)])
            rw [hmo, u64_add_ofNat_add, u64_add_ofNat_toNat (by omega)]; omega
          have he_u : ∀ x y : Nat, x < 8 → y < 8 →
              (memBase + UInt64.ofNat (off.toNat + x) == memBase + off.toUInt64 + UInt64.ofNat y) = decide (x = y) := by
            intro x y hx hy
            by_cases hxy : x = y
            · subst hxy
              have : memBase + UInt64.ofNat (off.toNat + x) = memBase + off.toUInt64 + UInt64.ofNat x :=
                AArch64V2Lowering.u64_eq_of_toNat_eq (by rw [u64_add_ofNat_toNat (by omega), haddr_off x hx]; omega)
              rw [this, beq_self_eq_true]; simp
            · rw [decide_eq_false hxy, beq_false_of_ne]; intro he
              have := congrArg UInt64.toNat he
              rw [u64_add_ofNat_toNat (by omega), haddr_off y hy] at this; omega
          have he_u0 : ∀ x : Nat, x < 8 →
              (memBase + UInt64.ofNat (off.toNat + x) == memBase + off.toUInt64) = decide (x = 0) := fun x hx => by
            simpa using he_u x 0 hx (by omega)
          have hmatch_k : ∀ (k : Nat), k < 8 → i = off.toNat + k →
              (if (memBase + UInt64.ofNat i == memBase + off.toUInt64) = true then (val &&& 0xFF).toUInt8
               else if (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 1) = true then ((val >>> 8) &&& 0xFF).toUInt8
               else if (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 2) = true then ((val >>> 16) &&& 0xFF).toUInt8
               else if (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 3) = true then ((val >>> 24) &&& 0xFF).toUInt8
               else if (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 4) = true then ((val >>> 32) &&& 0xFF).toUInt8
               else if (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 5) = true then ((val >>> 40) &&& 0xFF).toUInt8
               else if (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 6) = true then ((val >>> 48) &&& 0xFF).toUInt8
               else if (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 7) = true then ((val >>> 56) &&& 0xFF).toUInt8
               else mem (memBase + UInt64.ofNat i)) =
              ((val >>> UInt64.ofNat (k * 8)) &&& 0xFF).toUInt8 := by
            intro k hk hik
            rw [hik]
            rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, show (2 : UInt64) = UInt64.ofNat 2 from rfl,
                show (3 : UInt64) = UInt64.ofNat 3 from rfl, show (4 : UInt64) = UInt64.ofNat 4 from rfl,
                show (5 : UInt64) = UInt64.ofNat 5 from rfl, show (6 : UInt64) = UInt64.ofNat 6 from rfl,
                show (7 : UInt64) = UInt64.ofNat 7 from rfl]
            rw [he_u0 k hk, he_u k 1 hk (by omega), he_u k 2 hk (by omega), he_u k 3 hk (by omega),
                he_u k 4 hk (by omega), he_u k 5 hk (by omega), he_u k 6 hk (by omega), he_u k 7 hk (by omega)]
            have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals (simp only [decide_true, ↓reduceIte]; rfl)
          have hk8 : i - off.toNat < 8 := by omega
          exact hmatch_k (i - off.toNat) hk8 (by omega)
        · have hs' : linMem'[i] = linMem[i]'hi' := by
            rw [ite_eq_right (by omega), List.getElem?_eq_getElem hi'] at hs
            exact Option.some.inj hs
          rw [hs', ← hLin i hi']
          simp only [show (memBase + UInt64.ofNat i == memBase + off.toUInt64) = false by simpa [show i ≠ off.toNat by omega] using haddrEq 0 (by omega),
            show (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 1) = false by simpa [show i ≠ off.toNat + 1 by omega] using haddrEq 1 (by omega),
            show (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 2) = false by simpa [show i ≠ off.toNat + 2 by omega] using haddrEq 2 (by omega),
            show (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 3) = false by simpa [show i ≠ off.toNat + 3 by omega] using haddrEq 3 (by omega),
            show (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 4) = false by simpa [show i ≠ off.toNat + 4 by omega] using haddrEq 4 (by omega),
            show (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 5) = false by simpa [show i ≠ off.toNat + 5 by omega] using haddrEq 5 (by omega),
            show (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 6) = false by simpa [show i ≠ off.toNat + 6 by omega] using haddrEq 6 (by omega),
            show (memBase + UInt64.ofNat i == memBase + off.toUInt64 + 7) = false by simpa [show i ≠ off.toNat + 7 by omega] using haddrEq 7 (by omega),
            Bool.false_eq_true, ↓reduceIte]
      · intro a ha; exact writeDWordLE_eq_outside hm' (by omega) a (by omega)

/-! ## 3. Symbolic Machine State Relation & Single-Instruction Soundness -/

/-- Relation linking symbolic validator state `(nodes, sym)` to concrete unified-memory `MachineState`. -/
structure SymMachRel (nodes : List Sym64) (env : Sym64Env) (fplan : AArch64FuncPlan)
    (initSp : UInt64) (sym : SymMachState) (st : MachineState) : Prop where
  regsLen   : sym.regs.length = 32
  spillsLen : sym.spills.length = fplan.spillSlots
  spEq      : st.sp = initSp
  lrNone    : sym.regs[regLr]? = some noSym
  regRel    : ∀ r, r < 32 → ∀ s, sym.regs[r]? = some s → s ≠ noSym →
    r ≠ regZr → r ≠ regX18 → r ≠ regSp →
    ∃ v, evalSym64 env nodes s = some v ∧ readRegZr st r = v
  spillRel  : ∀ k, k < fplan.spillSlots → ∀ s, sym.spills[k]? = some s → s ≠ noSym →
    ∃ v, evalSym64 env nodes s = some v ∧
      readDWordLE st.mem (initSp + UInt64.ofNat (k * 8)) = some v
  flagsRel  : ∀ cmp, sym.flags = some cmp →
    ∃ a b, evalSym64 env nodes cmp.lhs = some a ∧
      evalSym64 env nodes cmp.rhs = some b ∧
      st.flags = (if cmp.sf then subsFlags64 a b else subsFlags32 a b)

theorem symMachRel_ext {nodes nodes' : List Sym64} {env : Sym64Env} {fplan : AArch64FuncPlan}
    {initSp : UInt64} {sym : SymMachState} {st : MachineState}
    (hRel : SymMachRel nodes env fplan initSp sym st)
    (hExt : ArenaExtends nodes nodes') :
    SymMachRel nodes' env fplan initSp sym st where
  regsLen := hRel.regsLen
  spillsLen := hRel.spillsLen
  spEq := hRel.spEq
  lrNone := hRel.lrNone
  regRel := fun r hr s hs hne hz h18 hsp =>
    let ⟨v, hv, hrv⟩ := hRel.regRel r hr s hs hne hz h18 hsp
    ⟨v, evalSym64_ext env hExt hv, hrv⟩
  spillRel := fun k hk s hs hne =>
    let ⟨v, hv, hrv⟩ := hRel.spillRel k hk s hs hne
    ⟨v, evalSym64_ext env hExt hv, hrv⟩
  flagsRel := fun cmp hc =>
    let ⟨a, b, ha, hb, hfl⟩ := hRel.flagsRel cmp hc
    ⟨a, b, evalSym64_ext env hExt ha, evalSym64_ext env hExt hb, hfl⟩

/-- Appending to `env.effects` preserves `SymMachRel`. -/
theorem symMachRel_eff_append {nodes : List Sym64} {params effs extra : List UInt64}
    {memBase : UInt64} {fplan : AArch64FuncPlan} {initSp : UInt64}
    {sym : SymMachState} {st : MachineState}
    (hRel : SymMachRel nodes ⟨params, effs, memBase⟩ fplan initSp sym st) :
    SymMachRel nodes ⟨params, effs ++ extra, memBase⟩ fplan initSp sym st where
  regsLen := hRel.regsLen
  spillsLen := hRel.spillsLen
  spEq := hRel.spEq
  lrNone := hRel.lrNone
  regRel := fun r hr s hs hne hz h18 hsp =>
    let ⟨v, hv, hrv⟩ := hRel.regRel r hr s hs hne hz h18 hsp
    ⟨v, evalSym64_eff_append ⟨params, effs, memBase⟩ nodes extra hv, hrv⟩
  spillRel := fun k hk s hs hne =>
    let ⟨v, hv, hrv⟩ := hRel.spillRel k hk s hs hne
    ⟨v, evalSym64_eff_append ⟨params, effs, memBase⟩ nodes extra hv, hrv⟩
  flagsRel := fun cmp hc =>
    let ⟨a, b, ha, hb, hfl⟩ := hRel.flagsRel cmp hc
    ⟨a, b, evalSym64_eff_append ⟨params, effs, memBase⟩ nodes extra ha,
      evalSym64_eff_append ⟨params, effs, memBase⟩ nodes extra hb, hfl⟩

/-- Helper: `readRegZr` agrees with `writeRegZr` at `rd` (when `rd ≠ 31`) and elsewhere. -/
private theorem readRegZr_writeRegZr_self (st : MachineState) (rd : Reg) (v : UInt64) (h : rd ≠ regZr) :
    readRegZr { st with regs := writeRegZr st rd v } rd = v := by
  have hb : (rd == 31) = false := beq_false_of_ne (by simpa [regZr] using h)
  simp [readRegZr, writeRegZr, hb]

private theorem readRegZr_writeRegZr_ne (st : MachineState) (rd r : Reg) (v : UInt64) (h : r ≠ rd) :
    readRegZr { st with regs := writeRegZr st rd v } r = readRegZr st r := by
  simp only [readRegZr, writeRegZr]
  by_cases h31 : rd == 31
  · simp [h31]
  · simp only [h31, Bool.false_eq_true, ↓reduceIte]
    by_cases hr31 : r == 31
    · simp [hr31]
    · simp [hr31, beq_false_of_ne h]

private theorem writeSymReg_regs_length (st : SymMachState) (rd : Reg) (v : Nat) :
    (writeSymReg st rd v).regs.length = st.regs.length := by
  unfold writeSymReg
  split <;> simp

private theorem readSymReg_sound {nodes nodes' : List Sym64} {env : Sym64Env}
    {fplan : AArch64FuncPlan} {initSp : UInt64}
    {sym : SymMachState} {st : MachineState} {r : Reg} {s : Nat}
    (hWf : Sym64Wf nodes)
    (hRel : SymMachRel nodes env fplan initSp sym st)
    (hRead : readSymReg nodes sym r = some (nodes', s)) :
    ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧
      ∃ v, evalSym64 env nodes' s = some v ∧ readRegZr st r = v := by
  unfold readSymReg at hRead
  by_cases hz : r == regZr
  · simp only [hz, ↓reduceIte] at hRead
    have hPair : c64 nodes 0 = (nodes', s) := Option.some.inj hRead
    have hN : (c64 nodes 0).1 = nodes' := congrArg Prod.fst hPair
    have hS : (c64 nodes 0).2 = s := congrArg Prod.snd hPair
    have hc := c64_spec env nodes 0 hWf
    have hrEq : r = 31 := by simpa [regZr] using beq_iff_eq.mp hz
    subst hrEq
    rw [← hN, ← hS]
    exact ⟨hc.1, hc.2.1, 0, hc.2.2, by simp [readRegZr]⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hRead
    by_cases h18 : r == regX18
    · simp [h18] at hRead
    · simp only [h18, Bool.false_eq_true, ↓reduceIte] at hRead
      cases hr : sym.regs[r]? with
      | none => simp [hr] at hRead
      | some v =>
          simp only [hr] at hRead
          by_cases hno : v == noSym
          · simp [hno] at hRead
          · simp only [hno, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hRead
            obtain ⟨rfl, rfl⟩ := hRead
            have hlt : r < 32 := by
              have h := (List.getElem?_eq_some_iff.mp hr).1
              rw [hRel.regsLen] at h; exact h
            have hneZr : r ≠ regZr := fun e => hz (by simp [e])
            have hne18 : r ≠ regX18 := fun e => h18 (by simp [e])
            have hneSp : r ≠ regSp := by simpa [regSp, regZr] using hneZr
            have hneNo : v ≠ noSym := fun e => hno (by simp [e])
            exact ⟨ArenaExtends.refl nodes, hWf, hRel.regRel r hlt v hr hneNo hneZr hne18 hneSp⟩

private theorem regWritable_ne_invalid {rd : Reg} {savedRegs : List Reg} {hasMem allowX28 : Bool}
    (hw : regWritable rd savedRegs hasMem allowX28 = true) (hz : rd ≠ regZr) :
    rd < 32 ∧ rd ≠ regX18 ∧ rd ≠ regFp ∧ rd ≠ regLr ∧ rd ≠ regSp ∧
    (hasMem = true → allowX28 = false → rd ≠ regX28) ∧
    (isCalleeSavedRegA64 rd = true → savedRegs.contains rd = true) := by
  unfold regWritable at hw
  have hbz : (rd == regZr) = false := beq_false_of_ne hz
  simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hw
  by_cases hbad : rd >= 32 || rd == regX18 || rd == regFp || rd == regLr
  · simp [hbad] at hw
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hw
    have hlt : rd < 32 := Nat.lt_of_not_ge fun hge => hbad (by simp [hge])
    have h18 : rd ≠ regX18 := fun e => hbad (by simp [e])
    have hfp : rd ≠ regFp := fun e => hbad (by simp [e])
    have hlr : rd ≠ regLr := fun e => hbad (by simp [e])
    have hsp : rd ≠ regSp := by simpa [regSp, regZr] using hz
    have hx28 : hasMem = true → allowX28 = false → rd ≠ regX28 := by
      intro hm ha e; subst hm; subst ha; subst e; simp at hw
    have hcs : isCalleeSavedRegA64 rd = true → savedRegs.contains rd = true := by
      intro hc
      by_cases hmx : hasMem && rd == regX28 && !allowX28
      · simp [hmx] at hw
      · simp only [hmx, Bool.false_eq_true, ↓reduceIte, hc, ↓reduceIte] at hw
        exact hw
    exact ⟨hlt, h18, hfp, hlr, hsp, hx28, hcs⟩

private theorem writeSymReg_sound {nodes : List Sym64} {env : Sym64Env}
    {fplan : AArch64FuncPlan} {hasMem allowX28 : Bool} {initSp : UInt64}
    {sym : SymMachState} {st st' : MachineState} {rd : Reg} {s : Nat} {v : UInt64}
    (hRel : SymMachRel nodes env fplan initSp sym st)
    (hW : regWritable rd fplan.savedRegs hasMem allowX28 = true)
    (hEv : evalSym64 env nodes s = some v)
    (hRegs : st'.regs = writeRegZr st rd v)
    (hSp : st'.sp = st.sp)
    (hMem : st'.mem = st.mem)
    (hFl : st'.flags = st.flags) :
    SymMachRel nodes env fplan initSp (writeSymReg sym rd s) st' := by
  by_cases hz : rd = regZr
  · subst hz
    have hbw : writeSymReg sym regZr s = sym := by unfold writeSymReg; simp
    rw [hbw]
    refine ⟨hRel.regsLen, hRel.spillsLen, hSp.trans hRel.spEq, hRel.lrNone, ?_, ?_, ?_⟩
    · intro r hr s' hs' hne hzr h18 hsp
      obtain ⟨v', hv', hr'⟩ := hRel.regRel r hr s' hs' hne hzr h18 hsp
      exact ⟨v', hv', by simpa [readRegZr, hRegs, writeRegZr, regZr] using hr'⟩
    · intro k hk s' hs' hne
      simpa [hMem] using hRel.spillRel k hk s' hs' hne
    · intro cmp hc
      simpa [hFl] using hRel.flagsRel cmp hc
  · have ⟨hlt, _, _, hlr, _, _, _⟩ := regWritable_ne_invalid hW hz
    have hltLen : rd < sym.regs.length := by rw [hRel.regsLen]; exact hlt
    have hneZrB : (rd != regZr) = true := by simp [hz]
    have hbw : writeSymReg sym rd s = { sym with regs := sym.regs.set rd s } := by
      unfold writeSymReg; simp [hneZrB, hltLen]
    rw [hbw]
    refine ⟨by rw [List.length_set, hRel.regsLen], hRel.spillsLen, hSp.trans hRel.spEq,
      by rw [List.getElem?_set_ne hlr]; exact hRel.lrNone, ?_, ?_, ?_⟩
    · intro r hr s' hs' hne hzr h18 hsp
      by_cases heq : r = rd
      · subst heq
        rw [List.getElem?_set_self hltLen] at hs'
        cases Option.some.inj hs'
        refine ⟨v, hEv, ?_⟩
        rw [show readRegZr st' r = readRegZr { st with regs := writeRegZr st r v } r by simp [readRegZr, hRegs]]
        exact readRegZr_writeRegZr_self st r v hzr
      · rw [List.getElem?_set_ne (Ne.symm heq)] at hs'
        obtain ⟨v', hv', hr'⟩ := hRel.regRel r hr s' hs' hne hzr h18 hsp
        refine ⟨v', hv', ?_⟩
        rw [show readRegZr st' r = readRegZr { st with regs := writeRegZr st rd v } r by simp [readRegZr, hRegs]]
        rw [readRegZr_writeRegZr_ne st rd r v heq]
        exact hr'
    · intro k hk s' hs' hne
      simpa [hMem] using hRel.spillRel k hk s' hs' hne
    · intro cmp hc
      simpa [hFl] using hRel.flagsRel cmp hc

private theorem clobberCallerSavedAux_length : ∀ (l : List Nat) (r : Nat),
    (clobberCallerSavedAux l r).length = l.length
  | [], _ => rfl
  | _ :: rest, r => by simp [clobberCallerSavedAux, clobberCallerSavedAux_length rest (r + 1)]

private theorem clobberCallerSavedAux_getElem? : ∀ (l : List Nat) (start i : Nat),
    (clobberCallerSavedAux l start)[i]? =
      match l[i]? with
      | none => none
      | some v => some (if isCallerSavedRegA64 (start + i) then noSym else v)
  | [], _, _ => by simp [clobberCallerSavedAux]
  | v :: rest, start, 0 => by simp [clobberCallerSavedAux]
  | v :: rest, start, i + 1 => by
      simp only [clobberCallerSavedAux, List.getElem?_cons_succ]
      rw [clobberCallerSavedAux_getElem? rest (start + 1) i]
      rw [show start + 1 + i = start + (i + 1) by omega]

private theorem extractA64MemOffset_sound {nodes nodes' : List Sym64} {env : Sym64Env}
    {addrSym offSym : Nat} {addrVal : UInt64}
    (hWf : Sym64Wf nodes)
    (hExt : extractA64MemOffset nodes addrSym = some (nodes', offSym))
    (hAddr : evalSym64 env nodes addrSym = some addrVal) :
    ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧
      ∃ offVal, evalSym64 env nodes' offSym = some offVal ∧
        addrVal = env.memBase + offVal.toUInt32.toUInt64 := by
  unfold extractA64MemOffset at hExt
  cases hn : nodes[addrSym]? with
  | none => simp [hn] at hExt
  | some node =>
      simp only [hn] at hExt
      cases node with
      | memBase =>
          have hPair : c64 nodes 0 = (nodes', offSym) := Option.some.inj hExt
          have hN : (c64 nodes 0).1 = nodes' := congrArg Prod.fst hPair
          have hS : (c64 nodes 0).2 = offSym := congrArg Prod.snd hPair
          have hc := c64_spec env nodes 0 hWf
          have ha : addrVal = env.memBase := by
            rw [evalSym64_memBase_eq env hn] at hAddr
            cases Option.some.inj hAddr; rfl
          rw [← hN, ← hS]
          exact ⟨hc.1, hc.2.1, 0, hc.2.2, by rw [ha]; simp⟩
      | op op lhs rhs =>
          cases op with
          | addExtUxtw =>
              simp only at hExt
              cases hl : nodes[lhs]? with
              | none => simp [hl] at hExt
              | some ln =>
                  simp only [hl] at hExt
                  cases ln with
                  | memBase =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hExt
                      obtain ⟨rfl, rfl⟩ := hExt
                      obtain ⟨v1, v2, hv1, hv2, hvEq⟩ := evalSym64_op_inv env hWf hn hAddr
                      have hv1Eq : v1 = env.memBase := by
                        rw [evalSym64_memBase_eq env hl] at hv1
                        exact (Option.some.inj hv1).symm
                      refine ⟨ArenaExtends.refl nodes, hWf, v2, hv2, ?_⟩
                      rw [hvEq, hv1Eq]; rfl
                  | _ => simp at hExt
          | _ => simp at hExt
      | _ => simp at hExt

private theorem readAbiCallArgs_sound {env : Sym64Env} {fplan : AArch64FuncPlan}
    {initSp : UInt64} {sym : SymMachState} {st : MachineState} :
    ∀ {count startReg : Nat} {nodes nodes' : List Sym64} {argSyms : List Nat},
      Sym64Wf nodes →
      SymMachRel nodes env fplan initSp sym st →
      readAbiCallArgs nodes sym startReg count = some (nodes', argSyms) →
      ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧ argSyms.length = count ∧
        ∀ i (hi : i < argSyms.length), ∃ v,
          evalSym64 env nodes' argSyms[i] = some v ∧ readRegZr st (startReg + i) = v
  | 0, _, nodes, nodes', argSyms, hWf, _, hRead => by
      simp only [readAbiCallArgs, Option.some.injEq, Prod.mk.injEq] at hRead
      obtain ⟨rfl, rfl⟩ := hRead
      exact ⟨ArenaExtends.refl nodes, hWf, rfl, fun _ hi => by cases hi⟩
  | count + 1, startReg, nodes, nodes', argSyms, hWf, hRel, hRead => by
      simp only [readAbiCallArgs] at hRead
      cases h1 : readSymReg nodes sym startReg with
      | none => simp [h1] at hRead
      | some p1 =>
          simp only [h1] at hRead
          cases h2 : readAbiCallArgs p1.1 sym (startReg + 1) count with
          | none => simp [h2] at hRead
          | some p2 =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at hRead
              obtain ⟨rfl, rfl⟩ := hRead
              obtain ⟨he1, hw1, v0, hv0, hr0⟩ := readSymReg_sound hWf hRel h1
              obtain ⟨he2, hw2, hlen, hrest⟩ :=
                readAbiCallArgs_sound hw1 (symMachRel_ext hRel he1) h2
              refine ⟨he1.trans he2, hw2, by simp [hlen], fun i hi => ?_⟩
              cases i with
              | zero => exact ⟨v0, evalSym64_ext env he2 hv0, by simpa using hr0⟩
              | succ j =>
                  have hj : j < p2.2.length := by simpa using hi
                  obtain ⟨vj, hvj, hrj⟩ := hrest j hj
                  refine ⟨vj, hvj, ?_⟩
                  rwa [show startReg + (j + 1) = startReg + 1 + j by omega]

/-! ### 32-bit bit-width agreement helpers (`Semantics` vs `V2ValidatorSpec`) -/

private theorem zext32_add_eq (a b : UInt64) :
    zext32 (a + b) = (a.toUInt32 + b.toUInt32).toUInt64 := by
  apply AArch64V2Lowering.u64_eq_of_toNat_eq
  simp only [zext32, UInt64.toNat_and, UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_add,
    UInt64.toNat_toUInt32]
  change (a.toNat + b.toNat) % 2 ^ 64 &&& (2 ^ 32 - 1) = (a.toNat % 2 ^ 32 + b.toNat % 2 ^ 32) % 2 ^ 32
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mod]

private theorem zext32_sub_eq (a b : UInt64) :
    zext32 (a - b) = (a.toUInt32 - b.toUInt32).toUInt64 := by
  apply AArch64V2Lowering.u64_eq_of_toNat_eq
  simp only [zext32, UInt64.toNat_and, UInt64.toNat_sub, UInt32.toNat_toUInt64, UInt32.toNat_sub,
    UInt64.toNat_toUInt32]
  change (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 &&& (2 ^ 32 - 1) =
    (2 ^ 32 - b.toNat % 2 ^ 32 + a.toNat % 2 ^ 32) % 2 ^ 32
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have h2_32 : (2 ^ 32 : Nat) = 4294967296 := rfl
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  omega

private theorem zext32_and_eq (a b : UInt64) :
    zext32 (a &&& b) = (a.toUInt32 &&& b.toUInt32).toUInt64 := by
  apply AArch64V2Lowering.u64_eq_of_testBit; intro i hi
  simp only [zext32, u64_tb_and, u32_toUInt64_toNat, UInt32.toNat_and, UInt64.toNat_toUInt32,
    Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases h32 : i < 32
  · have hm : (0xFFFFFFFF : UInt64).toNat.testBit i = true := by revert i h32; decide
    rw [hm]; simp [h32]
  · have hm : (0xFFFFFFFF : UInt64).toNat.testBit i = false := by revert i hi h32; decide
    rw [hm]; simp [h32]

private theorem zext32_or_eq (a b : UInt64) :
    zext32 (a ||| b) = (a.toUInt32 ||| b.toUInt32).toUInt64 := by
  apply AArch64V2Lowering.u64_eq_of_testBit; intro i hi
  simp only [zext32, u64_tb_and, u64_tb_or, u32_toUInt64_toNat, UInt32.toNat_or, UInt64.toNat_toUInt32,
    Nat.testBit_or, Nat.testBit_mod_two_pow]
  by_cases h32 : i < 32
  · have hm : (0xFFFFFFFF : UInt64).toNat.testBit i = true := by revert i h32; decide
    rw [hm]; simp [h32]
  · have hm : (0xFFFFFFFF : UInt64).toNat.testBit i = false := by revert i hi h32; decide
    rw [hm]; simp [h32]

private theorem zext32_xor_eq (a b : UInt64) :
    zext32 (a ^^^ b) = (a.toUInt32 ^^^ b.toUInt32).toUInt64 := by
  apply AArch64V2Lowering.u64_eq_of_testBit; intro i hi
  simp only [zext32, u64_tb_and, u64_tb_xor, u32_toUInt64_toNat, UInt32.toNat_xor, UInt64.toNat_toUInt32,
    Nat.testBit_xor, Nat.testBit_mod_two_pow]
  by_cases h32 : i < 32
  · have hm : (0xFFFFFFFF : UInt64).toNat.testBit i = true := by revert i h32; decide
    rw [hm]; simp [h32]
  · have hm : (0xFFFFFFFF : UInt64).toNat.testBit i = false := by revert i hi h32; decide
    rw [hm]; simp [h32]

private theorem zext32_shl_eq (a b : UInt64) :
    zext32 (a <<< (b &&& 31)) = (a.toUInt32 <<< (b.toUInt32 &&& 31)).toUInt64 := by
  have hsh : (b &&& 31).toNat = (b.toUInt32 &&& 31).toNat := by
    simp only [UInt64.toNat_and, UInt32.toNat_and, UInt64.toNat_toUInt32]
    change b.toNat &&& (2 ^ 5 - 1) = (b.toNat % 2 ^ 32) &&& (2 ^ 5 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 5 ∣ 2 ^ 32)]
  have hshLt : (b &&& 31).toNat < 32 := by
    change b.toNat &&& (2 ^ 5 - 1) < 32
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  apply AArch64V2Lowering.u64_eq_of_testBit; intro i hi
  simp only [zext32, u64_tb_and, u32_toUInt64_toNat]
  rw [u64_tb_shl a (b &&& 31) (by omega) hi]
  by_cases h32 : i < 32
  · have hm : (0xFFFFFFFF : UInt64).toNat.testBit i = true := by revert i h32; decide
    rw [hm, Bool.and_true]
    rw [tb_shl a.toUInt32 (b.toUInt32 &&& 31) (by omega) h32, ← hsh]
    by_cases hge : (b &&& 31).toNat ≤ i
    · simp only [hge, decide_true, Bool.true_and, UInt64.toNat_toUInt32]
      rw [Nat.testBit_mod_two_pow, decide_eq_true (show i - (b &&& 31).toNat < 32 by omega), Bool.true_and]
    · simp only [hge, decide_false, Bool.false_and]
  · have hm : (0xFFFFFFFF : UInt64).toNat.testBit i = false := by revert i hi h32; decide
    rw [hm, Bool.and_false]
    symm
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (AArch64V2Lowering.u32_toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem zext32_shrU_eq (a b : UInt64) :
    (a &&& 0xFFFFFFFF) >>> (b &&& 31) = (a.toUInt32 >>> (b.toUInt32 &&& 31)).toUInt64 := by
  have hsh : (b &&& 31).toNat = (b.toUInt32 &&& 31).toNat := by
    simp only [UInt64.toNat_and, UInt32.toNat_and, UInt64.toNat_toUInt32]
    change b.toNat &&& (2 ^ 5 - 1) = (b.toNat % 2 ^ 32) &&& (2 ^ 5 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 5 ∣ 2 ^ 32)]
  have hshLt : (b &&& 31).toNat < 32 := by
    change b.toNat &&& (2 ^ 5 - 1) < 32
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  apply AArch64V2Lowering.u64_eq_of_testBit; intro i hi
  rw [u64_tb_shr (a &&& 0xFFFFFFFF) (b &&& 31) (by omega), u64_tb_and, u32_toUInt64_toNat]
  by_cases h32 : i < 32
  · change (a.toNat.testBit (i + (b &&& 31).toNat) && (0xFFFFFFFF : UInt64).toNat.testBit (i + (b &&& 31).toNat)) =
      ((a.toUInt32 >>> (b.toUInt32 &&& 31)).toNat).testBit i
    have hsh32 : (b.toUInt32 &&& 31).toNat < 32 := by rw [← hsh]; exact hshLt
    rw [show (a.toUInt32 >>> (b.toUInt32 &&& 31)).toNat = a.toUInt32.toNat >>> (b.toUInt32 &&& 31).toNat by
          rw [UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hsh32],
        Nat.testBit_shiftRight, ← hsh, UInt64.toNat_toUInt32, Nat.testBit_mod_two_pow]
    by_cases hlt : (b &&& 31).toNat + i < 32
    · have hm : (0xFFFFFFFF : UInt64).toNat.testBit ((b &&& 31).toNat + i) = true := by
        generalize (b &&& 31).toNat + i = j at hlt ⊢; revert j hlt; decide
      rw [Nat.add_comm i (b &&& 31).toNat, hm, decide_eq_true hlt, Bool.and_true, Bool.true_and]
    · have hge : 32 ≤ (b &&& 31).toNat + i := by omega
      have hlt64 : (b &&& 31).toNat + i < 64 := by omega
      have hm : (0xFFFFFFFF : UInt64).toNat.testBit ((b &&& 31).toNat + i) = false := by
        have : (0xFFFFFFFF : UInt64).toNat < 2 ^ 32 := by decide
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) hge))
      rw [Nat.add_comm i (b &&& 31).toNat, hm, decide_eq_false hlt, Bool.and_false, Bool.false_and]
  · have hge : 32 ≤ (b &&& 31).toNat + i := by omega
    have h1 : (0xFFFFFFFF : UInt64).toNat.testBit (i + (b &&& 31).toNat) = false := by
      have : (0xFFFFFFFF : UInt64).toNat < 2 ^ 32 := by decide
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1, Bool.and_false]
    symm
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (AArch64V2Lowering.u32_toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))

/-! ### Step-level soundness lemmas -/

private theorem symStepRR_sound {nodes nodes' : List Sym64} {env : Sym64Env}
    {fplan : AArch64FuncPlan} {hasMem allowX28 : Bool} {initSp : UInt64}
    {sym sym' : SymMachState} {st st' : MachineState} {op : A64AluOp} {rd rn rm : Reg}
    (hWf : Sym64Wf nodes)
    (hRel : SymMachRel nodes env fplan initSp sym st)
    (hStep : symStepRR nodes fplan hasMem allowX28 op rd rn rm sym = some (nodes', sym'))
    (hRegs : st'.regs = writeRegZr st rd (evalA64Alu op (readRegZr st rn) (readRegZr st rm)))
    (hSp : st'.sp = st.sp)
    (hMem : st'.mem = st.mem)
    (hFl : st'.flags = st.flags) :
    ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧
      SymMachRel nodes' env fplan initSp sym' st' ∧
      sym'.effects = sym.effects ∧
      (∀ r, r ≠ rd → readRegZr st' r = readRegZr st r) ∧
      (rd = regZr ∨ (rd ≠ regFp ∧ rd ≠ regLr ∧ (isCalleeSavedRegA64 rd = true → fplan.savedRegs.contains rd = true))) := by
  unfold symStepRR at hStep
  cases hw : regWritable rd fplan.savedRegs hasMem allowX28 with
  | false => simp [hw] at hStep
  | true =>
      simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hrn : readSymReg nodes sym rn with
      | none => simp [hrn] at hStep
      | some p1 =>
          simp only [hrn] at hStep
          cases hrm : readSymReg p1.1 sym rm with
          | none => simp [hrm] at hStep
          | some p2 =>
              simp only [hrm, Option.some.injEq, Prod.mk.injEq] at hStep
              obtain ⟨he1, hw1, a, ha, hra⟩ := readSymReg_sound hWf hRel hrn
              obtain ⟨he2, hw2, b, hb, hrb⟩ := readSymReg_sound hw1 (symMachRel_ext hRel he1) hrm
              have hm := mkOp64_spec env p2.1 hw2 op p1.2 p2.2 a b (evalSym64_ext env he2 ha) hb
              obtain ⟨rfl, rfl⟩ := hStep
              have hRel3 := symMachRel_ext hRel ((he1.trans he2).trans hm.1)
              have hEv : evalSym64 env (mkOp64 p2.1 op p1.2 p2.2).1 (mkOp64 p2.1 op p1.2 p2.2).2 =
                  some (evalA64Alu op (readRegZr st rn) (readRegZr st rm)) := by
                rw [hra, hrb]; exact hm.2.2
              have heff : (writeSymReg sym rd (mkOp64 p2.1 op p1.2 p2.2).2).effects = sym.effects := by
                unfold writeSymReg; split <;> rfl
              have hother : ∀ r, r ≠ rd → readRegZr st' r = readRegZr st r := by
                intro r hne
                have hregEq : readRegZr st' r = readRegZr { st with regs := writeRegZr st rd (evalA64Alu op (readRegZr st rn) (readRegZr st rm)) } r := by
                  simp [readRegZr, hRegs]
                rw [hregEq]
                exact readRegZr_writeRegZr_ne st rd r _ hne
              have hwr : rd = regZr ∨ (rd ≠ regFp ∧ rd ≠ regLr ∧
                  (isCalleeSavedRegA64 rd = true → fplan.savedRegs.contains rd = true)) := by
                by_cases hz : rd = regZr
                · exact Or.inl hz
                · have ⟨_, _, hfp, hlr, _, _, hcs⟩ := regWritable_ne_invalid hw hz
                  exact Or.inr ⟨hfp, hlr, hcs⟩
              exact ⟨(he1.trans he2).trans hm.1, hm.2.1,
                writeSymReg_sound hRel3 hw hEv hRegs hSp hMem hFl, heff, hother, hwr⟩


/-- Per-module context carried through validator soundness proofs. -/
structure ProgCtx64 where
  m           : ModuleV2
  plan        : AArch64Plan
  codeBytes   : List UInt8
  prog        : List A64Instr
  basePc      : UInt64
  memBase     : UInt64
  hValMod     : validateModuleV2 m = true
  hFuncLen    : plan.funcs.length = m.functions.length
  hFuncsLt    : m.functions.length < noSym
  hCodeLen    : codeBytes.length ≤ 65536
  hDecode     : decodeA64Bytes codeBytes = some prog
  hValFuncs   : validatePlanFuncsA64Aux m plan prog m.functions.length 0 = true
  hBaseAlign  : basePc.toNat % 4 = 0
  hBaseBound  : basePc.toNat + codeBytes.length ≤ 2 ^ 64
  hMemAlign   : memBase.toNat % 8 = 0
  hMemBound   : memBase.toNat + m.memSize ≤ 2 ^ 64
  hCodeMem    : MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length)
                  memBase.toNat (memBase.toNat + m.memSize)

/-- Exact length relation between decoded A64 instructions and raw `.text` byte vector. -/
theorem ProgCtx64.prog_len_mul4 (ctx : ProgCtx64) : ctx.prog.length * 4 = ctx.codeBytes.length :=
  decodeA64Bytes_length ctx.hDecode

/-- Fetch-decode agreement for any instruction index `idx < ctx.prog.length` when `CodeLoaded`. -/
theorem ProgCtx64.stepUnified_at {ctx : ProgCtx64} {st : MachineState} {idx : Nat} {ins : A64Instr}
    (hCode : CodeLoaded st.mem ctx.basePc ctx.codeBytes)
    (hPc : st.pc = ctx.basePc + UInt64.ofNat (idx * 4))
    (hIns : ctx.prog[idx]? = some ins) :
    stepUnified st = stepInstr st ins := by
  have hlt : idx < ctx.prog.length := (List.getElem?_eq_some_iff.mp hIns).1
  have hlen : ctx.prog.length * 4 = ctx.codeBytes.length := ctx.prog_len_mul4
  have ⟨w, hread, hdec⟩ :=
    readWordLE_of_codeLoaded ctx.hBaseAlign ctx.hBaseBound ctx.hDecode hCode hIns
  unfold stepUnified
  have hPcEq : st.pc = ctx.basePc + UInt64.ofNat idx * 4 := by
    rw [hPc, Nat.mul_comm, ← u64_ofNat_mul4]
  rw [hPcEq, hread]; dsimp only; rw [hdec]

/-- Helper: `stepInstr` for non-branch ALU/mov/csinc/sbfm instructions always preserves `sp`, `mem`, `pc+4`. -/
private theorem stepUnified_nextPc {ctx : ProgCtx64} {idx : Nat} (_hlt : idx < ctx.prog.length) :
    (ctx.basePc + UInt64.ofNat (idx * 4)) + 4 = ctx.basePc + UInt64.ofNat ((idx + 1) * 4) := by
  change (ctx.basePc + UInt64.ofNat (idx * 4)) + UInt64.ofNat 4 = ctx.basePc + UInt64.ofNat ((idx + 1) * 4)
  rw [u64_add_ofNat_add, show idx * 4 + 4 = (idx + 1) * 4 by omega]

/-- Helper: `MemDisjoint64` implies `readDWordLE` is preserved across writes to linear memory. -/
private theorem readDWordLE_preserved_linMem {m1 m2 : Memory} {memBase addr : UInt64} {memLen : Nat}
    (hDisj : MemDisjoint64 memBase.toNat (memBase.toNat + memLen) addr.toNat (addr.toNat + 8))
    (hBound : addr.toNat + 8 ≤ 2 ^ 64)
    (hEq : ∀ a : UInt64, (a.toNat < memBase.toNat ∨ memBase.toNat + memLen ≤ a.toNat) → m1 a = m2 a) :
    readDWordLE m1 addr = readDWordLE m2 addr := by
  apply readDWordLE_of_eq_outside (lo := memBase.toNat) (hi := memBase.toNat + memLen)
  · exact hBound
  · exact memDisjoint64_symm hDisj
  · exact hEq

/-- Helper: writing a spill slot at `[initSp + k * 8, initSp + k * 8 + 8)` preserves `CodeLoaded`
    and `LinearMemLoaded` when stack is disjoint from code and linear memory. -/
private theorem writeDWordLE_spill_preserves {mem mem' : Memory} {codeBytes linMem : List UInt8}
    {basePc memBase initSp val : UInt64} {k stackLo stackHi : Nat}
    (hInStack : stackLo ≤ initSp.toNat + k * 8 ∧ initSp.toNat + k * 8 + 8 ≤ stackHi)
    (hSpBound : initSp.toNat + k * 8 + 8 ≤ 2 ^ 64)
    (hCodeStack : MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length) stackLo stackHi)
    (hMemStack : MemDisjoint64 memBase.toNat (memBase.toNat + linMem.length) stackLo stackHi)
    (hCodeMem : MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length) memBase.toNat (memBase.toNat + linMem.length))
    (hBaseBound : basePc.toNat + codeBytes.length ≤ 2 ^ 64)
    (hMemBound : memBase.toNat + linMem.length ≤ 2 ^ 64)
    (hWrite : writeDWordLE mem (initSp + UInt64.ofNat (k * 8)) val = some mem')
    (hCode : CodeLoaded mem basePc codeBytes)
    (hLin : LinearMemLoaded mem memBase linMem) :
    CodeLoaded mem' basePc codeBytes ∧
    LinearMemLoaded mem' memBase linMem ∧
    MemEqOutside2 mem' mem stackLo stackHi memBase.toNat (memBase.toNat + linMem.length) := by
  have haddrNat : (initSp + UInt64.ofNat (k * 8)).toNat = initSp.toNat + k * 8 :=
    u64_add_ofNat_toNat (by omega)
  have hout : ∀ a : UInt64, (a.toNat < stackLo ∨ stackHi ≤ a.toNat) → mem' a = mem a := by
    intro a ha
    exact writeDWordLE_eq_outside hWrite (by rw [haddrNat]; omega) a (by rw [haddrNat]; omega)
  have hEq2 : MemEqOutside2 mem' mem stackLo stackHi memBase.toNat (memBase.toNat + linMem.length) :=
    memEqOutside2_of_eq_outside_left hout
  refine ⟨codeLoaded_of_memEqOutside2 hBaseBound hCodeStack hCodeMem hEq2 hCode,
          linearMemLoaded_of_memEqOutside2 hMemBound hMemStack
            (memEqOutside2_of_eq_outside_left hout) hLin,
          hEq2⟩

/-- Helper: `writeDWordLE` to a spill slot updates `sym.spills` soundly while preserving all other
    spills, registers, flags, and `sp`. -/
private theorem symStepSpillStore_sound {nodes : List Sym64} {env : Sym64Env}
    {fplan : AArch64FuncPlan} {initSp : UInt64} {codeBytes linMem : List UInt8}
    {basePc memBase : UInt64} {stackLo stackHi : Nat}
    {sym : SymMachState} {st st' : MachineState} {rt : Reg} {imm12 : UInt16}
    {n1 : List Sym64} {valSym : Nat}
    (hWf : Sym64Wf nodes)
    (hRel : SymMachRel nodes env fplan initSp sym st)
    (hSpAlign : initSp.toNat % 16 = 0)
    (_hFrameLe : fplan.spillSlots * 8 ≤ stackHi - stackLo)
    (hStackHi : initSp.toNat + fplan.spillSlots * 8 ≤ stackHi)
    (hStackLo : stackLo ≤ initSp.toNat)
    (hStackBound : stackHi ≤ 2 ^ 64)
    (hCodeStack : MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length) stackLo stackHi)
    (hMemStack : MemDisjoint64 memBase.toNat (memBase.toNat + linMem.length) stackLo stackHi)
    (hCodeMem : MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length) memBase.toNat (memBase.toNat + linMem.length))
    (hBaseBound : basePc.toNat + codeBytes.length ≤ 2 ^ 64)
    (hMemBound : memBase.toNat + linMem.length ≤ 2 ^ 64)
    (hCode : CodeLoaded st.mem basePc codeBytes)
    (hLin : LinearMemLoaded st.mem memBase linMem)
    (hRead : readSymReg nodes sym rt = some (n1, valSym))
    (hLt : imm12.toNat < sym.spills.length)
    (hStep : stepInstr st (.strXImm rt regSp imm12) = .ok st') :
    ArenaExtends nodes n1 ∧ Sym64Wf n1 ∧
      SymMachRel n1 env fplan initSp { sym with spills := sym.spills.set imm12.toNat valSym } st' ∧
      CodeLoaded st'.mem basePc codeBytes ∧
      LinearMemLoaded st'.mem memBase linMem ∧
      MemEqOutside2 st'.mem st.mem stackLo stackHi memBase.toNat (memBase.toNat + linMem.length) ∧
      st'.pc = st.pc + 4 ∧
      (∀ r, readRegZr st' r = readRegZr st r) ∧
      st'.sp = st.sp := by
  obtain ⟨he1, hw1, val, hval, hrv⟩ := readSymReg_sound hWf hRel hRead
  have hltS : imm12.toNat < fplan.spillSlots := by rw [← hRel.spillsLen]; exact hLt
  have haddrEq : readRegSp st regSp + UInt64.ofNat (imm12.toNat * 8) =
      initSp + UInt64.ofNat (imm12.toNat * 8) := by
    simp [readRegSp, regSp, hRel.spEq]
  have haddrNat : (initSp + UInt64.ofNat (imm12.toNat * 8)).toNat =
      initSp.toNat + imm12.toNat * 8 :=
    u64_add_ofNat_toNat (by omega)
  have halign : (initSp + UInt64.ofNat (imm12.toNat * 8)).toNat % 8 = 0 := by
    rw [haddrNat]; omega
  unfold stepInstr at hStep; dsimp only at hStep
  rw [haddrEq, hrv] at hStep
  cases hW : writeDWordLE st.mem (initSp + UInt64.ofNat (imm12.toNat * 8)) val with
  | none =>
      unfold writeDWordLE at hW
      have : ((initSp + UInt64.ofNat (imm12.toNat * 8)).toNat % 8 == 0) = true := by
        rw [halign]; rfl
      rw [ite_eq_left this] at hW; cases hW
  | some mem' =>
      rw [hW] at hStep; dsimp only at hStep
      have hst' := ExecOutcome.ok.inj hStep
      subst hst'
      have hRel1 := symMachRel_ext hRel he1
      have ⟨hCode', hLin', hEq2⟩ := writeDWordLE_spill_preserves
        (k := imm12.toNat) (stackLo := stackLo) (stackHi := stackHi)
        ⟨by omega, by omega⟩ (by omega) hCodeStack hMemStack hCodeMem hBaseBound hMemBound hW hCode hLin
      refine ⟨he1, hw1, ?_, hCode', hLin', hEq2, rfl, fun _ => rfl, rfl⟩
      refine ⟨hRel1.regsLen, by rw [List.length_set, hRel1.spillsLen], hRel1.spEq, hRel1.lrNone,
              hRel1.regRel, ?_, hRel1.flagsRel⟩
      intro k hk s hs hne
      by_cases heq : k = imm12.toNat
      · subst heq
        rw [List.getElem?_set_self hLt] at hs
        cases Option.some.inj hs
        refine ⟨val, hval, ?_⟩
        exact readDWordLE_writeDWordLE_self halign (by omega) hW
      · rw [List.getElem?_set_ne (Ne.symm heq)] at hs
        obtain ⟨vk, hvk, hrm⟩ := hRel1.spillRel k hk s hs hne
        refine ⟨vk, hvk, ?_⟩
        have hkn : (initSp + UInt64.ofNat (k * 8)).toNat = initSp.toNat + k * 8 :=
          u64_add_ofNat_toNat (by omega)
        have hEqRead := readDWordLE_of_eq_outside (m1 := mem') (m2 := st.mem)
          (addr := initSp + UInt64.ofNat (k * 8))
          (lo := initSp.toNat + imm12.toNat * 8)
          (hi := initSp.toNat + imm12.toNat * 8 + 8)
          (by rw [hkn]; omega)
          (by intro a ⟨h1, h2, h3, h4⟩; rw [hkn] at h1 h2; omega)
          (fun a ha => writeDWordLE_eq_outside hW (by rw [haddrNat]; omega) a (by rw [haddrNat]; omega))
        rw [hEqRead]; exact hrm

/-- Helper: `stepInstr` for a spill-slot `ldrXImm rt, sp, #imm12` reads the exact symbolic value. -/
private theorem symStepSpillLoad_sound {nodes : List Sym64} {env : Sym64Env}
    {fplan : AArch64FuncPlan} {hasMem allowX28 : Bool} {initSp : UInt64}
    {sym : SymMachState} {st st' : MachineState} {rt : Reg} {imm12 : UInt16} {s : Nat}
    (hRel : SymMachRel nodes env fplan initSp sym st)
    (hW : regWritable rt fplan.savedRegs hasMem allowX28 = true)
    (hGet : sym.spills[imm12.toNat]? = some s)
    (hNe : s ≠ noSym)
    (hStep : stepInstr st (.ldrXImm rt regSp imm12) = .ok st') :
    SymMachRel nodes env fplan initSp (writeSymReg sym rt s) st' ∧
      st'.mem = st.mem ∧ st'.pc = st.pc + 4 ∧ st'.sp = st.sp ∧
      (∀ r, r ≠ rt → readRegZr st' r = readRegZr st r) ∧
      (rt = regZr ∨ (rt ≠ regFp ∧ rt ≠ regLr ∧
        (isCalleeSavedRegA64 rt = true → fplan.savedRegs.contains rt = true))) := by
  have hlt : imm12.toNat < fplan.spillSlots := by
    have := (List.getElem?_eq_some_iff.mp hGet).1
    rw [hRel.spillsLen] at this; exact this
  obtain ⟨v, hv, hrd⟩ := hRel.spillRel imm12.toNat hlt s hGet hNe
  have haddrEq : readRegSp st regSp + UInt64.ofNat (imm12.toNat * 8) =
      initSp + UInt64.ofNat (imm12.toNat * 8) := by
    simp [readRegSp, regSp, hRel.spEq]
  unfold stepInstr at hStep; dsimp only at hStep
  rw [haddrEq, hrd] at hStep; dsimp only at hStep
  have hst' := ExecOutcome.ok.inj hStep
  subst hst'
  have hother : ∀ r, r ≠ rt → readRegZr { st with regs := writeRegZr st rt v, pc := st.pc + 4, steps := st.steps + 1 } r = readRegZr st r := by
    intro r hne
    simpa [readRegZr] using readRegZr_writeRegZr_ne st rt r v hne
  have hwr : rt = regZr ∨ (rt ≠ regFp ∧ rt ≠ regLr ∧
      (isCalleeSavedRegA64 rt = true → fplan.savedRegs.contains rt = true)) := by
    by_cases hz : rt = regZr
    · exact Or.inl hz
    · have ⟨_, _, hfp, hlr, _, _, hcs⟩ := regWritable_ne_invalid hW hz
      exact Or.inr ⟨hfp, hlr, hcs⟩
  exact ⟨writeSymReg_sound hRel hW hv rfl rfl rfl rfl, rfl, rfl, rfl, hother, hwr⟩

/-- Soundness of a single `symStepInstr` with `allowEffects = false` (used in prologues & edge slices). -/
private theorem symStepInstr_sound_noEff
    {ctx : ProgCtx64} {fplan : AArch64FuncPlan} {allowX28 : Bool}
    {env : Sym64Env} {initSp : UInt64} {stackLo stackHi : Nat} {linMem : List UInt8}
    {idx : Nat} {ins : A64Instr}
    {nodes nodes' : List Sym64} {sym sym' : SymMachState} {st : MachineState}
    (hWf : Sym64Wf nodes)
    (hRel : SymMachRel nodes env fplan initSp sym st)
    (hIns : ctx.prog[idx]? = some ins)
    (hPc : st.pc = ctx.basePc + UInt64.ofNat (idx * 4))
    (hCode : CodeLoaded st.mem ctx.basePc ctx.codeBytes)
    (hLin : LinearMemLoaded st.mem ctx.memBase linMem)
    (hLinLen : linMem.length = ctx.m.memSize)
    (hSpAlign : initSp.toNat % 16 = 0)
    (hStackLo : stackLo ≤ initSp.toNat)
    (hStackHi : initSp.toNat + fplan.spillSlots * 8 ≤ stackHi)
    (hStackBound : stackHi ≤ 2 ^ 64)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length) stackLo stackHi)
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) stackLo stackHi)
    (hStep : symStepInstr nodes ctx.m ctx.plan fplan ctx.prog.length idx ins false allowX28 sym =
      some (nodes', sym')) :
    ∃ st' : MachineState,
      stepUnified st = .ok st' ∧
      st'.pc = ctx.basePc + UInt64.ofNat ((idx + 1) * 4) ∧
      st'.sp = initSp ∧
      ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧
      SymMachRel nodes' env fplan initSp sym' st' ∧
      CodeLoaded st'.mem ctx.basePc ctx.codeBytes ∧
      LinearMemLoaded st'.mem ctx.memBase linMem ∧
      MemEqOutside2 st'.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
      sym'.effects = sym.effects ∧
      (∀ r, r ≠ regFp → r ≠ regLr →
        (isCalleeSavedRegA64 r = true → fplan.savedRegs.contains r = false → readRegZr st' r = readRegZr st r)) ∧
      readRegZr st' regFp = readRegZr st regFp := by
  have hlt : idx < ctx.prog.length := (List.getElem?_eq_some_iff.mp hIns).1
  have hstepU : stepUnified st = stepInstr st ins := ctx.stepUnified_at hCode hPc hIns
  have hnextPc := stepUnified_nextPc (ctx := ctx) hlt
  have hMemStack' : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + linMem.length) stackLo stackHi := by
    rwa [hLinLen]
  have hMemBound' : ctx.memBase.toNat + linMem.length ≤ 2 ^ 64 := by
    rw [hLinLen]; exact ctx.hMemBound
  have hPres : ∀ (st' : MachineState) (rd : Reg),
      (∀ r, r ≠ rd → readRegZr st' r = readRegZr st r) →
      (rd = regZr ∨ (rd ≠ regFp ∧ rd ≠ regLr ∧
        (isCalleeSavedRegA64 rd = true → fplan.savedRegs.contains rd = true))) →
      (∀ r, r ≠ regFp → r ≠ regLr →
        (isCalleeSavedRegA64 r = true → fplan.savedRegs.contains r = false → readRegZr st' r = readRegZr st r)) ∧
      readRegZr st' regFp = readRegZr st regFp := by
    intro st' rd hoth hwr
    refine ⟨fun r _ _ hcs hnc => hoth r (by
        intro e; subst e
        rcases hwr with hz | ⟨_, _, hcs'⟩
        · simp [hz, isCalleeSavedRegA64, regZr, regX19, regX28] at hcs
        · rw [hcs' hcs] at hnc; cases hnc),
      hoth regFp (by
        intro e; subst e
        rcases hwr with hz | ⟨hfp, _, _⟩
        · simp [regFp, regZr] at hz
        · exact hfp rfl)⟩
  have hRR : ∀ (op : A64AluOp) (rd rn rm : Reg) (val : UInt64),
      symStepRR nodes fplan (ctx.m.memSize > 0) allowX28 op rd rn rm sym = some (nodes', sym') →
      val = evalA64Alu op (readRegZr st rn) (readRegZr st rm) →
      stepInstr st ins = .ok { st with regs := writeRegZr st rd val, pc := st.pc + 4, steps := st.steps + 1 } →
      ∃ st' : MachineState,
        stepUnified st = .ok st' ∧
        st'.pc = ctx.basePc + UInt64.ofNat ((idx + 1) * 4) ∧
        st'.sp = initSp ∧
        ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧
        SymMachRel nodes' env fplan initSp sym' st' ∧
        CodeLoaded st'.mem ctx.basePc ctx.codeBytes ∧
        LinearMemLoaded st'.mem ctx.memBase linMem ∧
        MemEqOutside2 st'.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
        sym'.effects = sym.effects ∧
        (∀ r, r ≠ regFp → r ≠ regLr →
          (isCalleeSavedRegA64 r = true → fplan.savedRegs.contains r = false → readRegZr st' r = readRegZr st r)) ∧
        readRegZr st' regFp = readRegZr st regFp := by
    intro op rd rn rm val hsr hval hsi
    let st' : MachineState := { st with regs := writeRegZr st rd val, pc := st.pc + 4, steps := st.steps + 1 }
    have hEq := symStepRR_sound (st' := st') hWf hRel hsr (by dsimp only [st']; rw [hval]) rfl rfl rfl
    obtain ⟨he, hw', hrel', heff, hoth, hwr⟩ := hEq
    have hpr := hPres st' rd hoth hwr
    exact ⟨st', hstepU.trans hsi, by dsimp only [st']; rw [hPc]; exact hnextPc,
      hRel.spEq, he, hw', hrel', hCode, hLin, memEqOutside2_refl _ _ _ _ _, heff, hpr.1, hpr.2⟩
  unfold symStepInstr at hStep
  cases ins with
  | movz sf rd imm16 hw =>
      dsimp only at hStep
      cases hwr : regWritable rd fplan.savedRegs (ctx.m.memSize > 0) allowX28 with
      | false => simp [hwr] at hStep
      | true =>
          simp only [hwr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          by_cases hhw : !sf && hw >= 2
          · simp [hhw] at hStep
          · simp only [hhw, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
            obtain ⟨rfl, rfl⟩ := hStep
            have hc := c64_spec env nodes (maskSf sf (imm16.toUInt64 <<< UInt64.ofNat (hw * 16))) hWf
            have hRel1 := symMachRel_ext hRel hc.1
            have hsi : stepInstr st (.movz sf rd imm16 hw) =
                .ok { st with regs := writeRegZr st rd (maskSf sf (imm16.toUInt64 <<< UInt64.ofNat (hw * 16))),
                              pc := st.pc + 4, steps := st.steps + 1 } := by
              unfold stepInstr; simp [hhw]
            have hoth : ∀ r, r ≠ rd → readRegZr { st with regs := writeRegZr st rd (maskSf sf (imm16.toUInt64 <<< UInt64.ofNat (hw * 16))), pc := st.pc + 4, steps := st.steps + 1 } r = readRegZr st r :=
              fun r hne => by simpa [readRegZr] using readRegZr_writeRegZr_ne st rd r _ hne
            have hwd : rd = regZr ∨ (rd ≠ regFp ∧ rd ≠ regLr ∧
                (isCalleeSavedRegA64 rd = true → fplan.savedRegs.contains rd = true)) := by
              by_cases hz : rd = regZr
              · exact Or.inl hz
              · have ⟨_, _, hfp, hlr, _, _, hcs⟩ := regWritable_ne_invalid hwr hz
                exact Or.inr ⟨hfp, hlr, hcs⟩
            have hpr := hPres _ rd hoth hwd
            refine ⟨_, hstepU.trans hsi, by dsimp only; rw [hPc]; exact hnextPc,
              hRel.spEq, hc.1, hc.2.1,
              writeSymReg_sound hRel1 hwr hc.2.2 rfl rfl rfl rfl,
              hCode, hLin, memEqOutside2_refl _ _ _ _ _,
              by unfold writeSymReg; split <;> rfl, hpr.1, hpr.2⟩
  | movk sf rd imm16 hw =>
      dsimp only at hStep
      cases hwr : regWritable rd fplan.savedRegs (ctx.m.memSize > 0) allowX28 with
      | false => simp [hwr] at hStep
      | true =>
          simp only [hwr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          by_cases hhw : !sf && hw >= 2
          · simp [hhw] at hStep
          · simp only [hhw, Bool.false_eq_true, ↓reduceIte] at hStep
            cases hrd : readSymReg nodes sym rd with
            | none => simp [hrd] at hStep
            | some p1 =>
                simp only [hrd] at hStep
                cases hp : isConstSym64 p1.1[p1.2]? with
                | none => simp [hp] at hStep
                | some prev =>
                    simp only [hp, Option.some.injEq, Prod.mk.injEq] at hStep
                    obtain ⟨rfl, rfl⟩ := hStep
                    obtain ⟨he1, hw1, vprev, hvprev, hrprev⟩ := readSymReg_sound hWf hRel hrd
                    have hprevEq : vprev = prev := by
                      unfold isConstSym64 at hp
                      cases hn : p1.1[p1.2]? with
                      | none => simp [hn] at hp
                      | some nd =>
                          simp only [hn] at hp
                          cases nd with
                          | const cv =>
                              simp only [Option.some.injEq] at hp; subst hp
                              rw [evalSym64_const_eq env hn] at hvprev
                              exact (Option.some.inj hvprev).symm
                          | _ => simp at hp
                    rw [hprevEq] at hrprev
                    let shift := UInt64.ofNat (hw * 16)
                    let val := maskSf sf ((prev &&& ~~~((0xFFFF : UInt64) <<< shift)) ||| (imm16.toUInt64 <<< shift))
                    have hc := c64_spec env p1.1 val hw1
                    have hRel2 := symMachRel_ext hRel (he1.trans hc.1)
                    have hsi : stepInstr st (.movk sf rd imm16 hw) =
                        .ok { st with regs := writeRegZr st rd val, pc := st.pc + 4, steps := st.steps + 1 } := by
                      unfold stepInstr; simp [hhw, hrprev, val, shift]
                    have hoth : ∀ r, r ≠ rd → readRegZr { st with regs := writeRegZr st rd val, pc := st.pc + 4, steps := st.steps + 1 } r = readRegZr st r :=
                      fun r hne => by simpa [readRegZr] using readRegZr_writeRegZr_ne st rd r _ hne
                    have hwd : rd = regZr ∨ (rd ≠ regFp ∧ rd ≠ regLr ∧
                        (isCalleeSavedRegA64 rd = true → fplan.savedRegs.contains rd = true)) := by
                      by_cases hz : rd = regZr
                      · exact Or.inl hz
                      · have ⟨_, _, hfp, hlr, _, _, hcs⟩ := regWritable_ne_invalid hwr hz
                        exact Or.inr ⟨hfp, hlr, hcs⟩
                    have hpr := hPres _ rd hoth hwd
                    refine ⟨_, hstepU.trans hsi, by dsimp only; rw [hPc]; exact hnextPc,
                      hRel.spEq, he1.trans hc.1, hc.2.1,
                      writeSymReg_sound hRel2 hwr hc.2.2 rfl rfl rfl rfl,
                      hCode, hLin, memEqOutside2_refl _ _ _ _ _,
                      by unfold writeSymReg; split <;> rfl, hpr.1, hpr.2⟩
  | orrReg sf rd rn rm =>
      cases sf
      · exact hRR .or32 rd rn rm (zext32 (readRegZr st rn ||| readRegZr st rm)) hStep (by unfold evalA64Alu; exact (zext32_or_eq _ _)) (by unfold stepInstr; rfl)
      · exact hRR .or64 rd rn rm _ hStep rfl (by unfold stepInstr; rfl)
  | andReg sf rd rn rm =>
      cases sf
      · exact hRR .and32 rd rn rm (zext32 (readRegZr st rn &&& readRegZr st rm)) hStep (by unfold evalA64Alu; exact (zext32_and_eq _ _)) (by unfold stepInstr; rfl)
      · exact hRR .and64 rd rn rm _ hStep rfl (by unfold stepInstr; rfl)
  | eorReg sf rd rn rm =>
      cases sf
      · exact hRR .xor32 rd rn rm (zext32 (readRegZr st rn ^^^ readRegZr st rm)) hStep (by unfold evalA64Alu; exact (zext32_xor_eq _ _)) (by unfold stepInstr; rfl)
      · exact hRR .xor64 rd rn rm _ hStep rfl (by unfold stepInstr; rfl)
  | addReg sf rd rn rm =>
      cases sf
      · exact hRR .add32 rd rn rm (zext32 (readRegZr st rn + readRegZr st rm)) hStep (by unfold evalA64Alu; exact (zext32_add_eq _ _)) (by unfold stepInstr; rfl)
      · exact hRR .add64 rd rn rm _ hStep rfl (by unfold stepInstr; rfl)
  | subReg sf rd rn rm =>
      cases sf
      · exact hRR .sub32 rd rn rm (zext32 (readRegZr st rn - readRegZr st rm)) hStep (by unfold evalA64Alu; exact (zext32_sub_eq _ _)) (by unfold stepInstr; rfl)
      · exact hRR .sub64 rd rn rm _ hStep rfl (by unfold stepInstr; rfl)
  | lslv sf rd rn rm =>
      cases sf
      · exact hRR .shl32 rd rn rm (zext32 (readRegZr st rn <<< (readRegZr st rm &&& 31))) hStep (by unfold evalA64Alu; exact (zext32_shl_eq _ _)) (by unfold stepInstr; rfl)
      · exact hRR .shl64 rd rn rm _ hStep rfl (by unfold stepInstr; rfl)
  | lsrv sf rd rn rm =>
      cases sf
      · exact hRR .shrU32 rd rn rm ((readRegZr st rn &&& 0xFFFFFFFF) >>> (readRegZr st rm &&& 31)) hStep (by unfold evalA64Alu; exact (zext32_shrU_eq _ _)) (by unfold stepInstr; rfl)
      · exact hRR .shrU64 rd rn rm _ hStep rfl (by unfold stepInstr; rfl)
  | asrv sf rd rn rm =>
      cases sf
      · exact hRR .shrS32 rd rn rm _ hStep rfl (by unfold stepInstr; rfl)
      · exact hRR .shrS64 rd rn rm _ hStep rfl (by unfold stepInstr; rfl)
  | addExtUxtw rd rn rm =>
      dsimp only at hStep
      by_cases hsp : rd == regSp || rn == regSp
      · simp [hsp] at hStep
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hStep
        have hrd : rd ≠ 31 := fun e => hsp (by simp [e, regSp])
        have hrn : rn ≠ 31 := fun e => hsp (by simp [e, regSp])
        exact hRR .addExtUxtw rd rn rm _ hStep
          (by unfold evalA64Alu; rfl)
          (by
            unfold stepInstr; dsimp only
            simp only [readRegSp, writeRegSp, beq_false_of_ne hrd, beq_false_of_ne hrn, Bool.false_eq_true, ↓reduceIte,
              readRegZr, writeRegZr, zext32]
            congr 2; funext k; by_cases hk : k = rd
            · subst hk; simp only [beq_self_eq_true, ↓reduceIte]
              congr 1; apply AArch64V2Lowering.u64_eq_of_toNat_eq
              rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
            · simp [hk])
  | subsReg sf rd rn rm =>
      dsimp only at hStep
      by_cases hz : rd != regZr
      · simp [hz] at hStep
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hStep
        cases hrn : readSymReg nodes sym rn with
        | none => simp [hrn] at hStep
        | some p1 =>
            simp only [hrn] at hStep
            cases hrm : readSymReg p1.1 sym rm with
            | none => simp [hrm] at hStep
            | some p2 =>
                simp only [hrm, Option.some.injEq, Prod.mk.injEq] at hStep
                obtain ⟨rfl, rfl⟩ := hStep
                obtain ⟨he1, hw1, a, ha, hra⟩ := readSymReg_sound hWf hRel hrn
                obtain ⟨he2, hw2, b, hb, hrb⟩ := readSymReg_sound hw1 (symMachRel_ext hRel he1) hrm
                have hrdEq : rd = regZr := by simpa using hz
                subst hrdEq
                have hsi : stepInstr st (.subsReg sf regZr rn rm) =
                    .ok { st with flags := if sf then subsFlags64 a b else subsFlags32 a b,
                                  pc := st.pc + 4, steps := st.steps + 1 } := by
                  unfold stepInstr; simp [hra, hrb, writeRegZr, regZr]
                have hRel2 := symMachRel_ext hRel (he1.trans he2)
                refine ⟨_, hstepU.trans hsi, by dsimp only; rw [hPc]; exact hnextPc,
                  hRel.spEq, he1.trans he2, hw2,
                  ⟨hRel2.regsLen, hRel2.spillsLen, hRel2.spEq, hRel2.lrNone, hRel2.regRel, hRel2.spillRel,
                    fun cmp hc => by cases Option.some.inj hc; exact ⟨a, b, evalSym64_ext env he2 ha, hb, rfl⟩⟩,
                  hCode, hLin, memEqOutside2_refl _ _ _ _ _, rfl,
                  fun _ _ _ _ _ => rfl, rfl⟩
  | csinc sf rd rn rm cond =>
      dsimp only at hStep
      by_cases hzr : rn != regZr || rm != regZr
      · simp [hzr] at hStep
      · simp only [hzr, Bool.false_eq_true, ↓reduceIte] at hStep
        cases hwr : regWritable rd fplan.savedRegs (ctx.m.memSize > 0) allowX28 with
        | false => simp [hwr] at hStep
        | true =>
            simp only [hwr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
            cases hfl : sym.flags with
            | none => simp [hfl] at hStep
            | some cmp =>
                simp only [hfl] at hStep
                cases hop : condToCmpOp cmp.sf cond with
                | none => rw [hop] at hStep; cases hStep
                | some op =>
                    simp only [hop, Option.some.injEq, Prod.mk.injEq] at hStep
                    obtain ⟨rfl, rfl⟩ := hStep
                    obtain ⟨a, b, ha, hb, hstfl⟩ := hRel.flagsRel cmp hfl
                    have hzrF : (rn != regZr || rm != regZr) = false := by simpa using hzr
                    have hrnEq : rn = regZr := by simpa using (Bool.or_eq_false_iff.mp hzrF).1
                    have hrmEq : rm = regZr := by simpa using (Bool.or_eq_false_iff.mp hzrF).2
                    subst hrnEq; subst hrmEq
                    have hm := mkOp64_spec env nodes hWf op cmp.lhs cmp.rhs a b ha hb
                    have hcondEq : (if evalCond st.flags cond then maskSf sf 0 else maskSf sf 1) =
                        evalA64Alu op a b := by
                      rw [hstfl]
                      have hcf := evalCond_subsFlags_eq cmp.sf cond a b op hop
                      cases hcv : evalCond (if cmp.sf then subsFlags64 a b else subsFlags32 a b) cond <;>
                        simp [hcv, maskSf, zext32] at hcf ⊢ <;> exact hcf
                    have hsi : stepInstr st (.csinc sf rd regZr regZr cond) =
                        .ok { st with regs := writeRegZr st rd (evalA64Alu op a b),
                                      pc := st.pc + 4, steps := st.steps + 1 } := by
                      unfold stepInstr; simp [readRegZr, regZr, hcondEq]
                    have hoth : ∀ r, r ≠ rd → readRegZr { st with regs := writeRegZr st rd (evalA64Alu op a b), pc := st.pc + 4, steps := st.steps + 1 } r = readRegZr st r :=
                      fun r hne => by simpa [readRegZr] using readRegZr_writeRegZr_ne st rd r _ hne
                    have hwd : rd = regZr ∨ (rd ≠ regFp ∧ rd ≠ regLr ∧
                        (isCalleeSavedRegA64 rd = true → fplan.savedRegs.contains rd = true)) := by
                      by_cases hz : rd = regZr
                      · exact Or.inl hz
                      · have ⟨_, _, hfp, hlr, _, _, hcs⟩ := regWritable_ne_invalid hwr hz
                        exact Or.inr ⟨hfp, hlr, hcs⟩
                    have hpr := hPres _ rd hoth hwd
                    refine ⟨_, hstepU.trans hsi, by dsimp only; rw [hPc]; exact hnextPc,
                      hRel.spEq, hm.1, hm.2.1,
                      writeSymReg_sound (symMachRel_ext hRel hm.1) hwr hm.2.2 rfl rfl rfl rfl,
                      hCode, hLin, memEqOutside2_refl _ _ _ _ _,
                      by unfold writeSymReg; split <;> rfl, hpr.1, hpr.2⟩
  | sbfm sf rd rn immr imms =>
      dsimp only at hStep
      by_cases hbad : immr != 0 || !regWritable rd fplan.savedRegs (ctx.m.memSize > 0) allowX28
      · simp [hbad] at hStep
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hStep
        have himmr : immr = 0 := by
          have : (immr != 0) = false := by revert hbad; cases (immr != 0) <;> simp
          simpa using this
        have hwr : regWritable rd fplan.savedRegs (ctx.m.memSize > 0) allowX28 = true := by
          revert hbad; cases regWritable rd fplan.savedRegs (ctx.m.memSize > 0) allowX28 <;> simp
        subst himmr
        have hmatch : ∀ opOpt : Option A64AluOp,
            (match opOpt with
              | none => none
              | some op =>
                  match readSymReg nodes sym rn with
                  | none => none
                  | some (n1, a) =>
                      let (n2, z0) := c64 n1 0
                      let (n3, v) := mkOp64 n2 op a z0
                      some (n3, writeSymReg sym rd v)) = some (nodes', sym') →
            ∃ op, opOpt = some op := fun opOpt hm => by cases opOpt with | none => cases hm | some op => exact ⟨op, rfl⟩
        obtain ⟨op, hop⟩ := hmatch _ hStep
        simp only [hop] at hStep
        cases hrn : readSymReg nodes sym rn with
        | none => simp [hrn] at hStep
        | some p1 =>
            simp only [hrn, Option.some.injEq, Prod.mk.injEq] at hStep
            obtain ⟨rfl, rfl⟩ := hStep
            obtain ⟨he1, hw1, a, ha, hra⟩ := readSymReg_sound hWf hRel hrn
            have hz := c64_spec env p1.1 0 hw1
            have hm := mkOp64_spec env (c64 p1.1 0).1 hz.2.1 op p1.2 (c64 p1.1 0).2 a 0 (evalSym64_ext env hz.1 ha) hz.2.2
            have hsi : stepInstr st (.sbfm sf rd rn 0 imms) =
                .ok { st with regs := writeRegZr st rd (evalA64Alu op a 0),
                              pc := st.pc + 4, steps := st.steps + 1 } := by
              cases sf with
              | false =>
                  by_cases h7 : imms = 7
                  · subst h7; simp at hop; subst hop; unfold stepInstr; simp [hra, evalA64Alu]
                  · by_cases h15 : imms = 15
                    · subst h15; simp at hop; subst hop; unfold stepInstr; simp [hra, evalA64Alu]
                    · exfalso; simp [h7, h15] at hop
              | true =>
                  by_cases h7 : imms = 7
                  · subst h7; simp at hop; subst hop; unfold stepInstr; simp [hra, evalA64Alu]
                  · by_cases h15 : imms = 15
                    · subst h15; simp at hop; subst hop; unfold stepInstr; simp [hra, evalA64Alu]
                    · by_cases h31 : imms = 31
                      · subst h31; simp at hop; subst hop; unfold stepInstr; simp [hra, evalA64Alu]
                      · exfalso; simp [h7, h15, h31] at hop
            have hoth : ∀ r, r ≠ rd → readRegZr { st with regs := writeRegZr st rd (evalA64Alu op a 0), pc := st.pc + 4, steps := st.steps + 1 } r = readRegZr st r :=
              fun r hne => by simpa [readRegZr] using readRegZr_writeRegZr_ne st rd r _ hne
            have hwd : rd = regZr ∨ (rd ≠ regFp ∧ rd ≠ regLr ∧
                (isCalleeSavedRegA64 rd = true → fplan.savedRegs.contains rd = true)) := by
              by_cases hzr : rd = regZr
              · exact Or.inl hzr
              · have ⟨_, _, hfp, hlr, _, _, hcs⟩ := regWritable_ne_invalid hwr hzr
                exact Or.inr ⟨hfp, hlr, hcs⟩
            have hpr := hPres _ rd hoth hwd
            refine ⟨_, hstepU.trans hsi, by dsimp only; rw [hPc]; exact hnextPc,
              hRel.spEq, (he1.trans hz.1).trans hm.1, hm.2.1,
              writeSymReg_sound (symMachRel_ext hRel ((he1.trans hz.1).trans hm.1)) hwr hm.2.2 rfl rfl rfl rfl,
              hCode, hLin, memEqOutside2_refl _ _ _ _ _,
              by unfold writeSymReg; split <;> rfl, hpr.1, hpr.2⟩
  | ldrb _ _ | ldrh _ _ | ldrW _ _ | ldrsbW _ _ | ldrshW _ _ | ldrsbX _ _ | ldrshX _ _ | ldrswX _ _ =>
      simp [symStepMemLoad] at hStep
  | strb _ _ | strh _ _ | strW _ _ =>
      simp [symStepMemStore] at hStep
  | bl _ =>
      simp [symStepCall] at hStep
  | ldrXImm rt rn imm12 =>
      dsimp only at hStep
      by_cases hsp : rn == regSp
      · simp only [hsp, ↓reduceIte] at hStep
        have hrnEq : rn = regSp := beq_iff_eq.mp hsp
        subst hrnEq
        cases hwr : regWritable rt fplan.savedRegs (ctx.m.memSize > 0) allowX28 with
        | false => simp [hwr] at hStep
        | true =>
            simp only [hwr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
            cases hget : sym.spills[imm12.toNat]? with
            | none => simp [hget] at hStep
            | some s =>
                simp only [hget] at hStep
                by_cases hno : s == noSym
                · simp [hno] at hStep
                · simp only [hno, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
                  obtain ⟨rfl, rfl⟩ := hStep
                  have hne : s ≠ noSym := fun e => hno (by simp [e])
                  have hltS : imm12.toNat < fplan.spillSlots := by
                    have := (List.getElem?_eq_some_iff.mp hget).1
                    rw [hRel.spillsLen] at this; exact this
                  obtain ⟨v, _, hrd⟩ := hRel.spillRel imm12.toNat hltS s hget hne
                  let st' : MachineState := { st with regs := writeRegZr st rt v, pc := st.pc + 4, steps := st.steps + 1 }
                  have hsi : stepInstr st (.ldrXImm rt regSp imm12) = .ok st' := by
                    unfold stepInstr; dsimp only
                    rw [show readRegSp st regSp + UInt64.ofNat (imm12.toNat * 8) = initSp + UInt64.ofNat (imm12.toNat * 8) by simp [readRegSp, regSp, hRel.spEq], hrd]
                  obtain ⟨hRel', hmem', hpc', hsp', hoth, hwd⟩ := symStepSpillLoad_sound hRel hwr hget hne hsi
                  have hpr := hPres st' rt hoth hwd
                  refine ⟨st', hstepU.trans hsi, by rw [hpc', hPc]; exact hnextPc,
                    hsp'.trans hRel.spEq, ArenaExtends.refl nodes, hWf, hRel',
                    by rwa [hmem'], by rwa [hmem'], by rw [hmem']; exact memEqOutside2_refl _ _ _ _ _,
                    by unfold writeSymReg; split <;> rfl, hpr.1, hpr.2⟩
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hStep
        split at hStep <;> simp [symStepMemLoad] at hStep
  | strXImm rt rn imm12 =>
      dsimp only at hStep
      by_cases hsp : rn == regSp
      · simp only [hsp, ↓reduceIte] at hStep
        have hrnEq : rn = regSp := beq_iff_eq.mp hsp
        subst hrnEq
        cases hrd : readSymReg nodes sym rt with
        | none => simp [hrd] at hStep
        | some p1 =>
            simp only [hrd] at hStep
            by_cases hltS : imm12.toNat < sym.spills.length
            · simp only [hltS, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
              obtain ⟨rfl, rfl⟩ := hStep
              have hltF : imm12.toNat < fplan.spillSlots := by rw [← hRel.spillsLen]; exact hltS
              obtain ⟨_, _, val, _, hrv⟩ := readSymReg_sound hWf hRel hrd
              have haddrNat : (initSp + UInt64.ofNat (imm12.toNat * 8)).toNat = initSp.toNat + imm12.toNat * 8 :=
                u64_add_ofNat_toNat (by omega)
              have halign : (initSp + UInt64.ofNat (imm12.toNat * 8)).toNat % 8 = 0 := by
                rw [haddrNat]; omega
              cases hW : writeDWordLE st.mem (initSp + UInt64.ofNat (imm12.toNat * 8)) val with
              | none =>
                  unfold writeDWordLE at hW
                  have : ((initSp + UInt64.ofNat (imm12.toNat * 8)).toNat % 8 == 0) = true := by rw [halign]; rfl
                  rw [ite_eq_left this] at hW; cases hW
              | some mem' =>
                  let st' : MachineState := { st with mem := mem', pc := st.pc + 4, steps := st.steps + 1 }
                  have hsi : stepInstr st (.strXImm rt regSp imm12) = .ok st' := by
                    unfold stepInstr; dsimp only
                    rw [show readRegSp st regSp + UInt64.ofNat (imm12.toNat * 8) = initSp + UInt64.ofNat (imm12.toNat * 8) by simp [readRegSp, regSp, hRel.spEq], hrv, hW]
                  obtain ⟨he1, hw1, hRel1, hCode', hLin', hEq2, hpc', hoth, hsp'⟩ :=
                    symStepSpillStore_sound hWf hRel hSpAlign (by omega) hStackHi hStackLo hStackBound
                      hCodeStack hMemStack' (by rw [hLinLen]; exact ctx.hCodeMem) ctx.hBaseBound hMemBound' hCode hLin hrd hltS hsi
                  refine ⟨st', hstepU.trans hsi, by rw [hpc', hPc]; exact hnextPc,
                    hsp'.trans hRel.spEq, he1, hw1, hRel1, hCode',
                    hLin', by rwa [← hLinLen], rfl, fun _ _ _ _ _ => hoth _, hoth _⟩
            · simp [hltS] at hStep
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hStep
        split at hStep <;> simp [symStepMemStore] at hStep
  | addImm _ _ _ _ | subImm _ _ _ _ | b _ | cbz _ _ _ | cbnz _ _ _ | ret =>
      simp at hStep

/-- Multi-step soundness of `symExecRange` with `allowEffects = false`. -/
private theorem symExecRangeAux_sound_noEff
    {ctx : ProgCtx64} {fplan : AArch64FuncPlan} {allowX28 : Bool}
    {env : Sym64Env} {initSp : UInt64} {stackLo stackHi : Nat} {linMem : List UInt8}
    (hLinLen : linMem.length = ctx.m.memSize)
    (hSpAlign : initSp.toNat % 16 = 0)
    (hStackLo : stackLo ≤ initSp.toNat)
    (hStackHi : initSp.toNat + fplan.spillSlots * 8 ≤ stackHi)
    (hStackBound : stackHi ≤ 2 ^ 64)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length) stackLo stackHi)
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) stackLo stackHi) :
    ∀ {count cur : Nat} {nodes nodes' : List Sym64} {sym sym' : SymMachState} {st : MachineState},
      Sym64Wf nodes →
      SymMachRel nodes env fplan initSp sym st →
      st.pc = ctx.basePc + UInt64.ofNat (cur * 4) →
      CodeLoaded st.mem ctx.basePc ctx.codeBytes →
      LinearMemLoaded st.mem ctx.memBase linMem →
      symExecRangeAux ctx.m ctx.plan fplan ctx.prog false allowX28 count cur nodes sym = some (nodes', sym') →
      ∃ st' : MachineState,
        runStepsUnified count st = .ok st' ∧
        st'.pc = ctx.basePc + UInt64.ofNat ((cur + count) * 4) ∧
        st'.sp = initSp ∧
        ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧
        SymMachRel nodes' env fplan initSp sym' st' ∧
        CodeLoaded st'.mem ctx.basePc ctx.codeBytes ∧
        LinearMemLoaded st'.mem ctx.memBase linMem ∧
        MemEqOutside2 st'.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
        sym'.effects = sym.effects ∧
        (∀ r, r ≠ regFp → r ≠ regLr →
          (isCalleeSavedRegA64 r = true → fplan.savedRegs.contains r = false → readRegZr st' r = readRegZr st r)) ∧
        readRegZr st' regFp = readRegZr st regFp
  | 0, cur, nodes, nodes', sym, sym', st, hWf, hRel, hPc, hCode, hLin, hExec => by
      simp only [symExecRangeAux, Option.some.injEq, Prod.mk.injEq] at hExec
      obtain ⟨rfl, rfl⟩ := hExec
      exact ⟨st, rfl, by simpa using hPc, hRel.spEq, ArenaExtends.refl nodes, hWf, hRel,
        hCode, hLin, memEqOutside2_refl _ _ _ _ _, rfl, fun _ _ _ _ _ => rfl, rfl⟩
  | count + 1, cur, nodes, nodes', sym, sym', st, hWf, hRel, hPc, hCode, hLin, hExec => by
      simp only [symExecRangeAux] at hExec
      cases hIns : ctx.prog[cur]? with
      | none => simp [hIns] at hExec
      | some ins =>
          simp only [hIns] at hExec
          cases h1 : symStepInstr nodes ctx.m ctx.plan fplan ctx.prog.length cur ins false allowX28 sym with
          | none => simp [h1] at hExec
          | some p1 =>
              simp only [h1] at hExec
              obtain ⟨st1, hstep1, hpc1, hsp1, he1, hw1, hrel1, hcode1, hlin1, heq1, heff1, hcs1, hfp1⟩ :=
                symStepInstr_sound_noEff hWf hRel hIns hPc hCode hLin hLinLen hSpAlign
                  hStackLo hStackHi hStackBound hCodeStack hMemStack h1
              obtain ⟨st2, hrun2, hpc2, hsp2, he2, hw2, hrel2, hcode2, hlin2, heq2, heff2, hcs2, hfp2⟩ :=
                symExecRangeAux_sound_noEff hLinLen hSpAlign hStackLo hStackHi hStackBound hCodeStack hMemStack
                  hw1 hrel1 hpc1 hcode1 hlin1 hExec
              refine ⟨st2, by simp [runStepsUnified, hstep1, hrun2],
                by rwa [show cur + 1 + count = cur + (count + 1) by omega] at hpc2,
                hsp2, he1.trans he2, hw2, hrel2, hcode2, hlin2,
                memEqOutside2_trans heq2 heq1, heff2.trans heff1,
                fun r hfp hlr hcs hnc => (hcs2 r hfp hlr hcs hnc).trans (hcs1 r hfp hlr hcs hnc),
                hfp2.trans hfp1⟩

private theorem symExecRange_sound_noEff
    {ctx : ProgCtx64} {fplan : AArch64FuncPlan} {allowX28 : Bool}
    {env : Sym64Env} {initSp : UInt64} {stackLo stackHi : Nat} {linMem : List UInt8}
    {start endIdx : Nat} {nodes nodes' : List Sym64} {sym sym' : SymMachState} {st : MachineState}
    (hLe : start ≤ endIdx)
    (hWf : Sym64Wf nodes)
    (hRel : SymMachRel nodes env fplan initSp sym st)
    (hPc : st.pc = ctx.basePc + UInt64.ofNat (start * 4))
    (hCode : CodeLoaded st.mem ctx.basePc ctx.codeBytes)
    (hLin : LinearMemLoaded st.mem ctx.memBase linMem)
    (hLinLen : linMem.length = ctx.m.memSize)
    (hSpAlign : initSp.toNat % 16 = 0)
    (hStackLo : stackLo ≤ initSp.toNat)
    (hStackHi : initSp.toNat + fplan.spillSlots * 8 ≤ stackHi)
    (hStackBound : stackHi ≤ 2 ^ 64)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length) stackLo stackHi)
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) stackLo stackHi)
    (hExec : symExecRange nodes ctx.m ctx.plan fplan ctx.prog start endIdx false allowX28 sym = some (nodes', sym')) :
    ∃ st' : MachineState,
      runStepsUnified (endIdx - start) st = .ok st' ∧
      st'.pc = ctx.basePc + UInt64.ofNat (endIdx * 4) ∧
      st'.sp = initSp ∧
      ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧
      SymMachRel nodes' env fplan initSp sym' st' ∧
      CodeLoaded st'.mem ctx.basePc ctx.codeBytes ∧
      LinearMemLoaded st'.mem ctx.memBase linMem ∧
      MemEqOutside2 st'.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
      sym'.effects = sym.effects ∧
      (∀ r, r ≠ regFp → r ≠ regLr →
        (isCalleeSavedRegA64 r = true → fplan.savedRegs.contains r = false → readRegZr st' r = readRegZr st r)) ∧
      readRegZr st' regFp = readRegZr st regFp := by
  unfold symExecRange at hExec
  obtain ⟨st', hr, hp, hsp, he, hw, hrl, hc, hl, heq, heff, hcs, hfp⟩ :=
    symExecRangeAux_sound_noEff hLinLen hSpAlign hStackLo hStackHi hStackBound hCodeStack hMemStack
      hWf hRel hPc hCode hLin hExec
  exact ⟨st', hr, by rwa [show start + (endIdx - start) = endIdx by omega] at hp,
    hsp, he, hw, hrl, hc, hl, heq, heff, hcs, hfp⟩

/-! ### Branch target arithmetic & `runUntilPcUnified` composition -/

private theorem u64_shift2_pc_eq {basePc : UInt64} {cur progLen : Nat} {off : UInt64}
    (hcur : cur < progLen) (hBound : basePc.toNat + progLen * 4 ≤ 2 ^ 64)
    (htgt : (UInt64.ofNat cur + off).toNat ≤ progLen) :
    (basePc + UInt64.ofNat (cur * 4)) + (off <<< 2) =
      basePc + UInt64.ofNat ((UInt64.ofNat cur + off).toNat * 4) := by
  have hcurNat : (UInt64.ofNat cur).toNat = cur := u64_ofNat_toNat_lt (by omega)
  have htgtLt : (UInt64.ofNat cur + off).toNat * 4 ≤ progLen * 4 := Nat.mul_le_mul_right 4 htgt
  have hwrap : basePc.toNat + (UInt64.ofNat cur + off).toNat * 4 ≤ 2 ^ 64 := by omega
  apply AArch64V2Lowering.u64_eq_of_toNat_eq
  simp only [UInt64.toNat_add, UInt64.toNat_shiftLeft,
    show (2 : UInt64).toNat = 2 by decide, Nat.mod_eq_of_lt (by decide : 2 < 64)]
  rw [show (UInt64.ofNat (cur * 4)).toNat = cur * 4 from u64_ofNat_toNat_lt (by omega)]
  have hsum : ((UInt64.ofNat cur).toNat + off.toNat) % 2 ^ 64 = (UInt64.ofNat cur + off).toNat := rfl
  rw [hsum, show (UInt64.ofNat ((UInt64.ofNat cur + off).toNat * 4)).toNat =
      ((UInt64.ofNat cur + off).toNat * 4) % 2 ^ 64 from rfl]
  rw [Nat.shiftLeft_eq]
  rw [UInt64.toNat_add, hcurNat] at *
  have hpow : (2 ^ 64 : Nat) = 2 ^ 62 * 4 := by decide
  omega

private theorem runStepsUnified_add (n m : Nat) (st st1 : MachineState)
    (h1 : runStepsUnified n st = .ok st1) :
    runStepsUnified (n + m) st = runStepsUnified m st1 := by
  induction n generalizing st with
  | zero => simp [runStepsUnified] at h1; subst h1; simp
  | succ k ih =>
      simp only [runStepsUnified] at h1 ⊢
      cases hs : stepUnified st with
      | ok s =>
          simp only [hs] at h1
          rw [show k + 1 + m = (k + m) + 1 by omega]
          simp only [runStepsUnified, hs]
          exact ih s h1
      | trap r => simp [hs] at h1
      | outOfFuel => simp [hs] at h1

/-- Convert a `runStepsUnified` execution whose intermediate PCs all satisfy `P` (implying `pc ≠ stopPc`)
    to a `runUntilPcUnified stopPc` execution. -/
private theorem runStepsUnified_to_runUntilPc (stopPc : UInt64) :
    ∀ {n : Nat} {st st' : MachineState},
      runStepsUnified n st = .ok st' →
      (∀ k, k < n → ∀ s, runStepsUnified k st = .ok s → s.pc ≠ stopPc) →
      st'.pc = stopPc →
      ∀ stepFuel, n ≤ stepFuel → runUntilPcUnified stopPc stepFuel st = .ok st'
  | 0, st, st', hrun, _, hpc, stepFuel, _ => by
      simp [runStepsUnified] at hrun; subst hrun
      unfold runUntilPcUnified; simp [hpc]
  | n + 1, st, st', hrun, hne, hpc, stepFuel, hle => by
      have hne0 : st.pc ≠ stopPc := hne 0 (by omega) st rfl
      unfold runUntilPcUnified
      simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte]
      cases stepFuel with
      | zero => omega
      | succ f =>
          simp only [runStepsUnified] at hrun
          cases hs : stepUnified st with
          | ok s =>
              simp only [hs] at hrun
              exact runStepsUnified_to_runUntilPc stopPc hrun
                (fun k hk s' hr => hne (k + 1) (by omega) s' (by simp [runStepsUnified, hs, hr]))
                hpc f (by omega)
          | trap r => simp [hs] at hrun
          | outOfFuel => simp [hs] at hrun

/-- Convert a `runStepsUnified` execution ending at `stopPc` to a `runUntilPcUnified stopPc`
    execution preserving any step-wise state invariant `Inv` (even if `stopPc` was reached earlier). -/
private theorem runStepsUnified_exists_runUntilPc_inv (stopPc : UInt64) (Inv : MachineState → Prop) :
    ∀ {n : Nat} {st stEnd : MachineState},
      runStepsUnified n st = .ok stEnd →
      stEnd.pc = stopPc →
      Inv st →
      (∀ k, k < n → ∀ s s', runStepsUnified k st = .ok s → stepUnified s = .ok s' → Inv s') →
      ∃ k stFinal, k ≤ n ∧
        (∀ f, k ≤ f → runUntilPcUnified stopPc f st = .ok stFinal) ∧
        stFinal.pc = stopPc ∧ Inv stFinal
  | 0, st, stEnd, hrun, hpc, hinv, _ => by
      simp [runStepsUnified] at hrun; subst hrun
      exact ⟨0, st, Nat.le_refl _, fun f _ => by unfold runUntilPcUnified; simp [hpc], hpc, hinv⟩
  | n + 1, st, stEnd, hrun, hpc, hinv, hstepInv => by
      by_cases heq : st.pc = stopPc
      · exact ⟨0, st, Nat.zero_le _, fun f _ => by unfold runUntilPcUnified; simp [heq], heq, hinv⟩
      · simp only [runStepsUnified] at hrun
        cases hs : stepUnified st with
        | ok s =>
            simp only [hs] at hrun
            have hinvS : Inv s := hstepInv 0 (by omega) st s rfl hs
            obtain ⟨k, stFinal, hk, hrunU, hpcF, hinvF⟩ :=
              runStepsUnified_exists_runUntilPc_inv stopPc Inv hrun hpc hinvS
                (fun j hj s1 s2 hr1 hs1 => hstepInv (j + 1) (by omega) s1 s2 (by simp [runStepsUnified, hs, hr1]) hs1)
            refine ⟨k + 1, stFinal, by omega, fun f hf => ?_, hpcF, hinvF⟩
            cases f with
            | zero => omega
            | succ f' =>
                unfold runUntilPcUnified
                simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, hs]
                exact hrunU f' (by omega)
        | trap r => simp [hs] at hrun
        | outOfFuel => simp [hs] at hrun

/-- Contract for a verified function call inside `symStepCall` (expressed via `runStepsUnified`
    so recursive calls compose cleanly without early-exit interference). -/
def CalleeContract64 (ctx : ProgCtx64) (fw : Nat → Nat) (peakBound : Nat) (maxFuel : Nat) : Prop :=
  ∀ {callee : Nat} {cf : FunctionV2} {cfp : AArch64FuncPlan} {cb0 : BlockV2}
    {args : List UInt64} {cenv : List UInt64} {initMem finalMem : List UInt8}
    {retVal : UInt64} {fuel remFuel : Nat} {st0 : MachineState} {stackBudget : Nat},
    fuel < maxFuel →
    ctx.m.functions[callee]? = some cf →
    ctx.plan.funcs[callee]? = some cfp →
    cf.blocks[0]? = some cb0 →
    bindParams cf.valueTypes.length cf.valueTypes cb0.params args = .ok cenv →
    (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      cb0.params[j]? = some p → args[j]? = some v → cf.valueTypes[p]? = some ty → maskVal ty v = v) →
    initMem.length = ctx.m.memSize →
    evalV2Core ctx.m fuel initMem (.block callee 0 cenv) = .ok (retVal, finalMem, remFuel) →
    fw callee + evalV2CorePeak fw ctx.m fuel initMem (.block callee 0 cenv) ≤ peakBound →
    stackBudget ≤ st0.sp.toNat →
    fw callee + evalV2CorePeak fw ctx.m fuel initMem (.block callee 0 cenv) ≤ stackBudget →
    st0.sp.toNat % 16 = 0 →
    (readRegZr st0 regLr).toNat % 4 = 0 →
    MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length)
      (st0.sp.toNat - stackBudget) st0.sp.toNat →
    MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)
      (st0.sp.toNat - stackBudget) st0.sp.toNat →
    CodeLoaded st0.mem ctx.basePc ctx.codeBytes →
    LinearMemLoaded st0.mem ctx.memBase initMem →
    st0.pc = ctx.basePc + UInt64.ofNat (cfp.entryIdx * 4) →
    (ctx.m.memSize > 0 → readRegZr st0 regX0 = ctx.memBase) →
    (∀ (k : Nat) (v : UInt64), args[k]? = some v →
      readRegZr st0 ((if ctx.m.memSize > 0 then regX1 else regX0) + k) = v) →
    args.length = cb0.params.length →
    ∃ (steps : Nat) (stFinal : MachineState),
      runStepsUnified steps st0 = .ok stFinal ∧
      (∀ k, k < steps → ∀ s, runStepsUnified k st0 = .ok s →
        ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
      (∀ k, k ≤ steps → ∀ s, runStepsUnified k st0 = .ok s →
        CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
        MemEqOutside2 s.mem st0.mem
          (st0.sp.toNat - stackBudget) st0.sp.toNat
          ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
      stFinal.pc = readRegZr st0 regLr ∧
      stFinal.sp = st0.sp ∧
      (∀ r, isCalleeSavedRegA64 r = true → readRegZr stFinal r = readRegZr st0 r) ∧
      readRegZr stFinal regFp = readRegZr st0 regFp ∧
      readRegZr stFinal regX0 = retVal ∧
      CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
      LinearMemLoaded stFinal.mem ctx.memBase finalMem ∧
      MemEqOutside2 stFinal.mem st0.mem
        (st0.sp.toNat - stackBudget) st0.sp.toNat
        ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)

/-- Trapping contract for a verified callee call (`evalV2Core ... = .error .trapped`). -/
def CalleeContractTrap64 (ctx : ProgCtx64) (maxFuel : Nat) : Prop :=
  ∀ {callee : Nat} {cf : FunctionV2} {cfp : AArch64FuncPlan} {cb0 : BlockV2}
    {args : List UInt64} {cenv : List UInt64} {initMem : List UInt8}
    {fuel : Nat} {st0 : MachineState} {stackBudget : Nat},
    fuel < maxFuel →
    ctx.m.functions[callee]? = some cf →
    ctx.plan.funcs[callee]? = some cfp →
    cf.blocks[0]? = some cb0 →
    bindParams cf.valueTypes.length cf.valueTypes cb0.params args = .ok cenv →
    (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      cb0.params[j]? = some p → args[j]? = some v → cf.valueTypes[p]? = some ty → maskVal ty v = v) →
    initMem.length = ctx.m.memSize →
    evalV2Core ctx.m fuel initMem (.block callee 0 cenv) = .error .trapped →
    stackBudget ≤ st0.sp.toNat →
    planFrameWeightA64 ctx.plan callee +
      evalV2CorePeak (planFrameWeightA64 ctx.plan) ctx.m fuel initMem (.block callee 0 cenv) ≤ stackBudget →
    st0.sp.toNat % 16 = 0 →
    (readRegZr st0 regLr).toNat % 4 = 0 →
    MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length)
      (st0.sp.toNat - stackBudget) st0.sp.toNat →
    MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)
      (st0.sp.toNat - stackBudget) st0.sp.toNat →
    CodeLoaded st0.mem ctx.basePc ctx.codeBytes →
    LinearMemLoaded st0.mem ctx.memBase initMem →
    st0.pc = ctx.basePc + UInt64.ofNat (cfp.entryIdx * 4) →
    (ctx.m.memSize > 0 → readRegZr st0 regX0 = ctx.memBase) →
    (∀ (k : Nat) (v : UInt64), args[k]? = some v →
      readRegZr st0 ((if ctx.m.memSize > 0 then regX1 else regX0) + k) = v) →
    args.length = cb0.params.length →
    ∃ (steps : Nat) (trapPc : UInt64) (stFinal : MachineState),
      trapPc.toNat % 4 = 0 ∧
      ctx.basePc.toNat ≤ trapPc.toNat ∧
      trapPc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length ∧
      runStepsUnified steps st0 = .ok stFinal ∧
      (∀ k, k ≤ steps → ∀ s, runStepsUnified k st0 = .ok s →
        CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
        MemEqOutside2 s.mem st0.mem
          (st0.sp.toNat - stackBudget) st0.sp.toNat
          ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
      stFinal.pc = trapPc ∧
      CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
      MemEqOutside2 stFinal.mem st0.mem
        (st0.sp.toNat - stackBudget) st0.sp.toNat
        ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
      readWordLE stFinal.mem trapPc = some 0x14000000 ∧
      decodeA64Word 0x14000000 = some (.b 0) ∧
      stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 }

/-- Helper: `findCalleeByEntryAux` returns an index whose `entryIdx` matches `targetIdx`. -/
private theorem findCalleeByEntryAux_spec :
    ∀ {funcs : List AArch64FuncPlan} {targetIdx start idx : Nat},
      findCalleeByEntryAux targetIdx funcs start = some idx →
      ∃ fp, funcs[idx - start]? = some fp ∧ start ≤ idx ∧ fp.entryIdx = targetIdx
  | [], _, _, _, h => by simp [findCalleeByEntryAux] at h
  | fp :: rest, targetIdx, start, idx, h => by
      simp only [findCalleeByEntryAux] at h
      by_cases he : fp.entryIdx == targetIdx
      · simp only [he, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨fp, by simp, Nat.le_refl _, beq_iff_eq.mp he⟩
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨fp', hget, hle, hent⟩ := findCalleeByEntryAux_spec h
        refine ⟨fp', ?_, by omega, hent⟩
        rw [show idx - start = (idx - (start + 1)) + 1 by omega]
        simpa using hget

private theorem findCalleeByEntry_spec {funcs : List AArch64FuncPlan} {targetIdx idx : Nat}
    (h : findCalleeByEntry funcs targetIdx = some idx) :
    ∃ fp, funcs[idx]? = some fp ∧ fp.entryIdx = targetIdx := by
  obtain ⟨fp, hget, _, hent⟩ := findCalleeByEntryAux_spec h
  exact ⟨fp, by simpa using hget, hent⟩

/-! ### Effectful symbolic execution soundness (`load`, `store`, `call`) -/

/-- Helper: `writeRegZr` into a writable register for a `load64` effect. -/
private theorem symStepMemLoad_sound_core
    {nodes nodes' : List Sym64} {params effs : List UInt64} {memBase initSp : UInt64}
    {fplan : AArch64FuncPlan} {hasMem : Bool} {linMem : List UInt8}
    {sym sym' : SymMachState} {st : MachineState}
    {width : MemWidth} {signed dst64 : Bool} {rt rn : Reg}
    {offSym : Nat} {offVal raw : UInt64} {nodesEnd : List Sym64}
    (hWf : Sym64Wf nodes)
    (hExtEnd : ArenaExtends nodesEnd nodes)
    (hRel : SymMachRel nodes ⟨params, effs, memBase⟩ fplan initSp sym st)
    (hEffLen : effs.length = sym.effects.length)
    (_hMemAlign : memBase.toNat % 8 = 0)
    (_hMemBound : memBase.toNat + linMem.length ≤ 2 ^ 64)
    (_hLin : LinearMemLoaded st.mem memBase linMem)
    (hStep : symStepMemLoad nodes fplan hasMem true false width signed dst64 rt rn sym = some (nodes', sym'))
    (hOffEv : evalSym64 ⟨params, effs, memBase⟩ nodesEnd offSym = some offVal)
    (hLoad : memLoadLE linMem offVal.toUInt32 width = .ok raw)
    (hEffMatch : sym'.effects = sym.effects ++ [.load64 width signed dst64 offSym]) :
    let resVal := if signed then maskSf dst64 (sextToU64 width.asIntTy raw) else raw
    ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧
      SymMachRel nodes' ⟨params, effs ++ [resVal], memBase⟩ fplan initSp sym' { st with regs := writeRegZr st rt resVal, pc := st.pc + 4, steps := st.steps + 1 } := by
  intro resVal
  unfold symStepMemLoad at hStep
  by_cases hbad : (!true || !hasMem || rn == regSp || !regWritable rt fplan.savedRegs hasMem false) = true
  · rw [ite_eq_left hbad] at hStep; cases hStep
  · rw [ite_eq_right hbad] at hStep
    have hW : regWritable rt fplan.savedRegs hasMem false = true := by
      revert hbad; cases regWritable rt fplan.savedRegs hasMem false <;> simp
    have hRnSp : rn ≠ regSp := by
      intro e; exact hbad (by simp [e])
    cases hrn : readSymReg nodes sym rn with
    | none => simp [hrn] at hStep
    | some p1 =>
        simp only [hrn] at hStep
        cases hext : extractA64MemOffset p1.1 p1.2 with
        | none => simp [hext] at hStep
        | some p2 =>
            simp only [hext, Option.some.injEq, Prod.mk.injEq] at hStep
            obtain ⟨rfl, rfl⟩ := hStep
            have hEffEq : p2.2 = offSym := by
              have hew : (writeSymReg
                  { sym with effects := sym.effects ++ [.load64 width signed dst64 p2.2] }
                  rt (intern64 p2.1 (.eff sym.effects.length)).2).effects =
                  sym.effects ++ [.load64 width signed dst64 p2.2] := by
                unfold writeSymReg; split <;> rfl
              rw [hew] at hEffMatch
              have h := congrArg List.getLast? hEffMatch
              simp at h; exact h
            subst hEffEq
            obtain ⟨he1, hw1, addrVal, haddrEv, haddrReg⟩ := readSymReg_sound hWf hRel hrn
            obtain ⟨he2, hw2, offVal', hoffEv, haddrEq⟩ := extractA64MemOffset_sound hw1 hext haddrEv
            have hoffEvEnd := evalSym64_ext ⟨params, effs, memBase⟩ (hExtEnd.trans (he1.trans he2)) hOffEv
            have hoffEq : offVal' = offVal := by rw [hoffEvEnd] at hoffEv; exact (Option.some.inj hoffEv).symm
            subst hoffEq
            have hint := intern64_spec p2.1 (.eff sym.effects.length) hw2
              (by simp )
            have hEvEff : evalSym64 ⟨params, effs ++ [resVal], memBase⟩
                (intern64 p2.1 (.eff sym.effects.length)).1
                (intern64 p2.1 (.eff sym.effects.length)).2 = some resVal := by
              rw [evalSym64_eff_eq _ hint.2.2.2]
              simp [← hEffLen]
            have hRel' := symMachRel_eff_append (extra := [resVal])
              (symMachRel_ext hRel ((he1.trans he2).trans hint.1))
            have hRelEff : SymMachRel (intern64 p2.1 (.eff sym.effects.length)).1
                ⟨params, effs ++ [resVal], memBase⟩ fplan initSp
                { sym with effects := sym.effects ++ [.load64 width signed dst64 p2.2] } st :=
              ⟨hRel'.regsLen, hRel'.spillsLen, hRel'.spEq, hRel'.lrNone,
               hRel'.regRel, hRel'.spillRel, hRel'.flagsRel⟩
            refine ⟨(he1.trans he2).trans hint.1, hint.2.1, ?_⟩
            exact writeSymReg_sound hRelEff hW hEvEff rfl rfl rfl rfl

/-- Single-instruction soundness with `allowEffects = true, allowX28 = false`,
    consuming head effects from `ExecA64MachEffects`. -/
private theorem symStepInstr_sound_eff
    {ctx : ProgCtx64} {fplan : AArch64FuncPlan} {fw : Nat → Nat} {peakBound maxFuel : Nat}
    {params effs effsEnd : List UInt64} {curMem finalMem : List UInt8}
    {curFuel finalFuel : Nat} {remEffs remEffs' : List A64MachEffect}
    {initSp : UInt64} {stackLo stackHi stackBudget : Nat}
    {idx : Nat} {ins : A64Instr}
    {nodesEnd nodes nodes' : List Sym64} {sym sym' : SymMachState} {st : MachineState}
    (hWf : Sym64Wf nodes)
    (hExtEnd : ArenaExtends nodesEnd nodes)
    (hRel : SymMachRel nodes ⟨params, effs, ctx.memBase⟩ fplan initSp sym st)
    (hEffLen : effs.length = sym.effects.length)
    (hCurMemLen : curMem.length = ctx.m.memSize)
    (hIns : ctx.prog[idx]? = some ins)
    (hPc : st.pc = ctx.basePc + UInt64.ofNat (idx * 4))
    (hCode : CodeLoaded st.mem ctx.basePc ctx.codeBytes)
    (hLin : LinearMemLoaded st.mem ctx.memBase curMem)
    (hSpAlign : initSp.toNat % 16 = 0)
    (hStackLo : stackLo ≤ initSp.toNat)
    (hStackHi : initSp.toNat + fplan.spillSlots * 8 ≤ stackHi)
    (hStackBound : stackHi ≤ 2 ^ 64)
    (hBudgetLe : stackBudget ≤ initSp.toNat)
    (hBudgetLo : stackLo ≤ initSp.toNat - stackBudget)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length) stackLo stackHi)
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) stackLo stackHi)
    (hCallPeak : peakBound ≤ stackBudget)
    (hFuelLe : curFuel ≤ maxFuel)
    (hCallee : CalleeContract64 ctx fw peakBound maxFuel)
    (hStep : symStepInstr nodes ctx.m ctx.plan fplan ctx.prog.length idx ins true false sym =
      some (nodes', sym'))
    (hExec : ExecA64MachEffects fw peakBound ctx.m nodesEnd params ctx.memBase remEffs
      effs curMem curFuel effsEnd finalMem finalFuel)
    (hPrefix : sym'.effects = sym.effects ++ remEffs.take (sym'.effects.length - sym.effects.length))
    (hRem' : remEffs' = remEffs.drop (sym'.effects.length - sym.effects.length)) :
    ∃ (steps : Nat) (st' : MachineState) (effs' : List UInt64) (curMem' : List UInt8) (curFuel' : Nat),
      1 ≤ steps ∧
      curFuel' ≤ curFuel ∧
      runStepsUnified steps st = .ok st' ∧
      (∀ k, k < steps → ∀ s, runStepsUnified k st = .ok s →
        ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
      (∀ k, k ≤ steps → ∀ s, runStepsUnified k st = .ok s →
        CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
        MemEqOutside2 s.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
      st'.pc = ctx.basePc + UInt64.ofNat ((idx + 1) * 4) ∧
      st'.sp = initSp ∧
      ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧
      SymMachRel nodes' ⟨params, effs', ctx.memBase⟩ fplan initSp sym' st' ∧
      effs'.length = sym'.effects.length ∧
      curMem'.length = ctx.m.memSize ∧
      CodeLoaded st'.mem ctx.basePc ctx.codeBytes ∧
      LinearMemLoaded st'.mem ctx.memBase curMem' ∧
      MemEqOutside2 st'.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
      ExecA64MachEffects fw peakBound ctx.m nodesEnd params ctx.memBase remEffs'
        effs' curMem' curFuel' effsEnd finalMem finalFuel ∧
      (∀ r, r ≠ regFp → r ≠ regLr →
        (isCalleeSavedRegA64 r = true → fplan.savedRegs.contains r = false → readRegZr st' r = readRegZr st r)) ∧
      readRegZr st' regFp = readRegZr st regFp := by
  have hlt : idx < ctx.prog.length := (List.getElem?_eq_some_iff.mp hIns).1
  have hstepU : stepUnified st = stepInstr st ins := ctx.stepUnified_at hCode hPc hIns
  have hnextPc := stepUnified_nextPc (ctx := ctx) hlt
  have hMemBound' : ctx.memBase.toNat + curMem.length ≤ 2 ^ 64 := by
    rw [hCurMemLen]; exact ctx.hMemBound
  have hPcIn : ctx.basePc.toNat ≤ st.pc.toNat ∧ st.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length := by
    have hlen : ctx.prog.length * 4 = ctx.codeBytes.length := ctx.prog_len_mul4
    rw [hPc, u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]
    omega
  let Goal : Prop :=
    ∃ (steps : Nat) (st' : MachineState) (effs' : List UInt64) (curMem' : List UInt8) (curFuel' : Nat),
      1 ≤ steps ∧
      curFuel' ≤ curFuel ∧
      runStepsUnified steps st = .ok st' ∧
      (∀ k, k < steps → ∀ s, runStepsUnified k st = .ok s →
        ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
      (∀ k, k ≤ steps → ∀ s, runStepsUnified k st = .ok s →
        CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
        MemEqOutside2 s.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
      st'.pc = ctx.basePc + UInt64.ofNat ((idx + 1) * 4) ∧
      st'.sp = initSp ∧
      ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧
      SymMachRel nodes' ⟨params, effs', ctx.memBase⟩ fplan initSp sym' st' ∧
      effs'.length = sym'.effects.length ∧
      curMem'.length = ctx.m.memSize ∧
      CodeLoaded st'.mem ctx.basePc ctx.codeBytes ∧
      LinearMemLoaded st'.mem ctx.memBase curMem' ∧
      MemEqOutside2 st'.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
      ExecA64MachEffects fw peakBound ctx.m nodesEnd params ctx.memBase remEffs'
        effs' curMem' curFuel' effsEnd finalMem finalFuel ∧
      (∀ r, r ≠ regFp → r ≠ regLr →
        (isCalleeSavedRegA64 r = true → fplan.savedRegs.contains r = false → readRegZr st' r = readRegZr st r)) ∧
      readRegZr st' regFp = readRegZr st regFp
  -- Helper for non-effect instructions (delegate directly to `symStepInstr_sound_noEff`).
  have hNoEff : symStepInstr nodes ctx.m ctx.plan fplan ctx.prog.length idx ins false false sym =
      some (nodes', sym') → Goal := by
    intro hne
    obtain ⟨st', hs1, hpc', hsp', he', hw', hrel', hcode', hlin', heq', heff', hcs', hfp'⟩ :=
      symStepInstr_sound_noEff hWf hRel hIns hPc hCode hLin hCurMemLen hSpAlign
        hStackLo hStackHi hStackBound hCodeStack hMemStack hne
    have hdrop0 : sym'.effects.length - sym.effects.length = 0 := by rw [heff']; omega
    refine ⟨1, st', effs, curMem, curFuel, Nat.le_refl _, Nat.le_refl _,
      by simp [runStepsUnified, hs1],
      fun k hk s hr => by
        have hk0 : k = 0 := by omega
        subst hk0; simp [runStepsUnified] at hr; subst hr; exact hPcIn,
      fun k hk s hr => by
        cases k with
        | zero => simp [runStepsUnified] at hr; subst hr; exact ⟨hCode, memEqOutside2_refl _ _ _ _ _⟩
        | succ j =>
            have hj0 : j = 0 := by omega
            subst hj0; simp [runStepsUnified, hs1] at hr; subst hr; exact ⟨hcode', heq'⟩,
      hpc', hsp', he', hw', hrel', by rw [heff']; exact hEffLen, hCurMemLen, hcode', hlin', heq',
      by rw [hRem', hdrop0]; simpa using hExec, hcs', hfp'⟩
  -- Helper for any `symStepMemLoad` instruction.
  have hLoadCase : ∀ (width : MemWidth) (signed dst64 : Bool) (rt rn : Reg),
      symStepMemLoad nodes fplan (ctx.m.memSize > 0) true false width signed dst64 rt rn sym =
        some (nodes', sym') →
      (match width, signed, dst64 with
       | .byte, false, false => ins = .ldrb rt rn
       | .byte, true, false  => ins = .ldrsbW rt rn
       | .byte, true, true   => ins = .ldrsbX rt rn
       | .half, false, false => ins = .ldrh rt rn
       | .half, true, false  => ins = .ldrshW rt rn
       | .half, true, true   => ins = .ldrshX rt rn
       | .word, false, false => ins = .ldrW rt rn
       | .word, true, true   => ins = .ldrswX rt rn
       | .dword, false, true => ins = .ldrXImm rt rn 0
       | _, _, _ => False) → Goal := by
    intro width signed dst64 rt rn hld hins
    have hEffGrow : ∃ offSym, sym'.effects = sym.effects ++ [.load64 width signed dst64 offSym] := by
      unfold symStepMemLoad at hld
      split at hld
      · cases hld
      · cases hrn : readSymReg nodes sym rn with
        | none => simp [hrn] at hld
        | some p1 =>
            simp only [hrn] at hld
            cases hext : extractA64MemOffset p1.1 p1.2 with
            | none => simp [hext] at hld
            | some p2 =>
                simp only [hext, Option.some.injEq, Prod.mk.injEq] at hld
                obtain ⟨_, rfl⟩ := hld
                refine ⟨p2.2, ?_⟩
                unfold writeSymReg; split <;> rfl
    obtain ⟨offSym, he⟩ := hEffGrow
    have hdiff : sym'.effects.length - sym.effects.length = 1 := by rw [he]; simp
    cases remEffs with
    | nil =>
        rw [hdiff] at hPrefix; simp [he] at hPrefix
    | cons hd tl =>
        rw [hdiff] at hPrefix hRem'
        simp only [List.take_succ_cons, List.take_zero, he, List.append_cancel_left_eq,
          List.cons.injEq, and_true] at hPrefix
        subst hPrefix
        have htl : remEffs' = tl := by simpa using hRem'
        subst htl
        cases hExec with
        | load64 haddr hload hrest =>
            -- Recover concrete load step using `aarch64_load_matches_memLoadLE`.
            rename_i offVal raw
            let resVal := if signed then maskSf dst64 (sextToU64 width.asIntTy raw) else raw
            have hRnSp : rn ≠ regSp := by
              unfold symStepMemLoad at hld; split at hld; cases hld
              rename_i hnb; intro e; exact hnb (by simp [e])
            have hW : regWritable rt fplan.savedRegs (ctx.m.memSize > 0) false = true := by
              unfold symStepMemLoad at hld; split at hld; cases hld
              rename_i hnb; revert hnb; cases regWritable rt fplan.savedRegs (ctx.m.memSize > 0) false <;> simp
            have haddrRead : readRegSp st rn = ctx.memBase + offVal.toUInt32.toUInt64 := by
              unfold symStepMemLoad at hld; split at hld; cases hld
              cases hrn : readSymReg nodes sym rn with
              | none => simp [hrn] at hld
              | some p1 =>
                  simp only [hrn] at hld
                  cases hext : extractA64MemOffset p1.1 p1.2 with
                  | none => simp [hext] at hld
                  | some p2 =>
                      simp only [hext, Option.some.injEq, Prod.mk.injEq] at hld
                      obtain ⟨_, rfl⟩ := hld
                      have hp2 : p2.2 = offSym := by
                        have hh := congrArg List.getLast? he
                        have hew : (writeSymReg { sym with effects := sym.effects ++ [.load64 width signed dst64 p2.2] } rt
                            (intern64 p2.1 (.eff sym.effects.length)).2).effects =
                            sym.effects ++ [.load64 width signed dst64 p2.2] := by
                          unfold writeSymReg; split <;> rfl
                        rw [hew] at hh; simp at hh; exact hh
                      obtain ⟨he1, hw1, a, ha, hra⟩ := readSymReg_sound hWf hRel hrn
                      obtain ⟨he2, _, ov, hov, haeq⟩ := extractA64MemOffset_sound hw1 hext ha
                      have hoffEnd := evalSym64_ext ⟨params, effs, ctx.memBase⟩ (hExtEnd.trans (he1.trans he2)) haddr
                      rw [hp2] at hov
                      have hovEq : ov = offVal := by rw [hoffEnd] at hov; exact (Option.some.inj hov).symm
                      subst hovEq
                      have hrn31 : rn ≠ 31 := by simpa [regSp] using hRnSp
                      simp only [readRegSp, beq_false_of_ne hrn31, Bool.false_eq_true, ↓reduceIte]
                      have hregEq : readRegZr st rn = st.regs rn := by
                        simp [readRegZr, beq_false_of_ne hrn31]
                      rw [← hregEq, hra, haeq]
            have hmatch := aarch64_load_matches_memLoadLE (width := width) (signed := signed)
              (dst64 := dst64) ctx.hMemAlign hMemBound' hLin hload
            let st' : MachineState := { st with regs := writeRegZr st rt resVal, pc := st.pc + 4, steps := st.steps + 1 }
            have hsi : stepInstr st ins = .ok st' := by
              cases width <;> cases signed <;> cases dst64 <;> dsimp only at hins hmatch resVal <;> try exact absurd hins id
              · subst hins; unfold stepInstr; dsimp only; rw [haddrRead, hmatch]
              · subst hins; unfold stepInstr; dsimp only; rw [haddrRead, hmatch]
              · subst hins; unfold stepInstr; dsimp only; rw [haddrRead, hmatch]
              · subst hins; unfold stepInstr; dsimp only; rw [haddrRead, hmatch]
              · subst hins; unfold stepInstr; dsimp only; rw [haddrRead]
                obtain ⟨v, hv, hse⟩ := hmatch; rw [hv]; dsimp only; rw [hse]
              · subst hins; unfold stepInstr; dsimp only; rw [haddrRead]
                obtain ⟨v, hv, hse⟩ := hmatch; rw [hv]; dsimp only; rw [hse]
              · subst hins; unfold stepInstr; dsimp only; rw [haddrRead]
                obtain ⟨v, hv, hse⟩ := hmatch; rw [hv]; dsimp only; rw [hse]
              · subst hins; unfold stepInstr; dsimp only; rw [haddrRead]
                obtain ⟨v, hv, hse⟩ := hmatch; rw [hv]; dsimp only; rw [hse]
              · subst hins; unfold stepInstr; dsimp only; rw [haddrRead]
                have hadd0 : ctx.memBase + offVal.toUInt32.toUInt64 + UInt64.ofNat ((0 : UInt16).toNat * 8) =
                    ctx.memBase + offVal.toUInt32.toUInt64 := by simp
                rw [hadd0, hmatch]
            have hcore := symStepMemLoad_sound_core hWf hExtEnd hRel hEffLen ctx.hMemAlign hMemBound' hLin
              hld haddr hload he
            have hoth : ∀ r, r ≠ rt → readRegZr st' r = readRegZr st r :=
              fun r hne => by simpa [readRegZr, st'] using readRegZr_writeRegZr_ne st rt r _ hne
            have hwd : rt = regZr ∨ (rt ≠ regFp ∧ rt ≠ regLr ∧
                (isCalleeSavedRegA64 rt = true → fplan.savedRegs.contains rt = true)) := by
              by_cases hz : rt = regZr
              · exact Or.inl hz
              · have ⟨_, _, hfp, hlr, _, _, hcs⟩ := regWritable_ne_invalid hW hz
                exact Or.inr ⟨hfp, hlr, hcs⟩
            refine ⟨1, st', effs ++ [resVal], curMem, curFuel, Nat.le_refl _, Nat.le_refl _,
              by simp [runStepsUnified, hstepU, hsi],
              fun k hk s hr => by
                have hk0 : k = 0 := by omega
                subst hk0; simp [runStepsUnified] at hr; subst hr; exact hPcIn,
              fun k hk s hr => by
                cases k with
                | zero => simp [runStepsUnified] at hr; subst hr; exact ⟨hCode, memEqOutside2_refl _ _ _ _ _⟩
                | succ j =>
                    have hj0 : j = 0 := by omega
                    subst hj0; simp [runStepsUnified, hstepU, hsi] at hr; subst hr
                    exact ⟨hCode, memEqOutside2_refl _ _ _ _ _⟩,
              by dsimp only [st']; rw [hPc]; exact hnextPc,
              hRel.spEq, hcore.1, hcore.2.1, hcore.2.2,
              by rw [he]; simp [hEffLen], hCurMemLen, hCode, hLin, memEqOutside2_refl _ _ _ _ _,
              hrest,
              fun r _ _ hcs hnc => hoth r (by
                intro e'; subst e'
                rcases hwd with hz | ⟨_, _, hcs'⟩
                · simp [hz, isCalleeSavedRegA64, regZr, regX19, regX28] at hcs
                · rw [hcs' hcs] at hnc; cases hnc),
              hoth regFp (by
                intro e'; subst e'
                rcases hwd with hz | ⟨hfp, _, _⟩
                · simp [regFp, regZr] at hz
                · exact hfp rfl)⟩
  -- Helper for any `symStepMemStore` instruction.
  have hStoreCase : ∀ (width : MemWidth) (rt rn : Reg),
      symStepMemStore nodes (ctx.m.memSize > 0) true width rt rn sym = some (nodes', sym') →
      (match width with
       | .byte  => ins = .strb rt rn
       | .half  => ins = .strh rt rn
       | .word  => ins = .strW rt rn
       | .dword => ins = .strXImm rt rn 0) → Goal := by
    intro width rt rn hst hins
    have hEffGrow : ∃ offSym valSym, sym'.effects = sym.effects ++ [.store64 width offSym valSym] ∧
        ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧
        sym' = { sym with effects := sym.effects ++ [.store64 width offSym valSym] } ∧
        ∃ offVal val,
          evalSym64 ⟨params, effs, ctx.memBase⟩ nodes' offSym = some offVal ∧
          evalSym64 ⟨params, effs, ctx.memBase⟩ nodes' valSym = some val ∧
          readRegSp st rn = ctx.memBase + offVal.toUInt32.toUInt64 ∧
          readRegZr st rt = val := by
      unfold symStepMemStore at hst
      split at hst
      · cases hst
      · rename_i hnb
        have hRnSp : rn ≠ regSp := by intro e; exact hnb (by simp [e])
        cases hrn : readSymReg nodes sym rn with
        | none => simp [hrn] at hst
        | some p1 =>
            simp only [hrn] at hst
            cases hrt : readSymReg p1.1 sym rt with
            | none => simp [hrt] at hst
            | some p2 =>
                simp only [hrt] at hst
                cases hext : extractA64MemOffset p2.1 p1.2 with
                | none => simp [hext] at hst
                | some p3 =>
                    simp only [hext, Option.some.injEq, Prod.mk.injEq] at hst
                    obtain ⟨rfl, rfl⟩ := hst
                    obtain ⟨he1, hw1, a, ha, hra⟩ := readSymReg_sound hWf hRel hrn
                    obtain ⟨he2, hw2, v, hv, hrv⟩ := readSymReg_sound hw1 (symMachRel_ext hRel he1) hrt
                    obtain ⟨he3, hw3, ov, hov, haeq⟩ := extractA64MemOffset_sound hw2 hext (evalSym64_ext ⟨params, effs, ctx.memBase⟩ he2 ha)
                    refine ⟨p3.2, p2.2, rfl, (he1.trans he2).trans he3, hw3, rfl, ov, v, hov,
                      evalSym64_ext ⟨params, effs, ctx.memBase⟩ he3 hv, ?_, hrv⟩
                    have hrn31 : rn ≠ 31 := by simpa [regSp] using hRnSp
                    simp only [readRegSp, beq_false_of_ne hrn31, Bool.false_eq_true, ↓reduceIte]
                    have hregEq : readRegZr st rn = st.regs rn := by
                      simp [readRegZr, beq_false_of_ne hrn31]
                    rw [← hregEq, hra, haeq]
    obtain ⟨offSym, valSym, he, he', hw', hsymEq, offVal, val, hoffEv, hvalEv, haddrRead, hvalRead⟩ := hEffGrow
    have hdiff : sym'.effects.length - sym.effects.length = 1 := by rw [he]; simp
    cases remEffs with
    | nil => rw [hdiff] at hPrefix; simp [he] at hPrefix
    | cons hd tl =>
        rw [hdiff] at hPrefix hRem'
        simp only [List.take_succ_cons, List.take_zero, he, List.append_cancel_left_eq,
          List.cons.injEq, and_true] at hPrefix
        subst hPrefix
        have htl : remEffs' = tl := by simpa using hRem'
        subst htl
        cases hExec with
        | store64 haddr hval hstore hrest =>
            rename_i curMem' offVal' val'
            have hoffEnd := evalSym64_ext ⟨params, effs, ctx.memBase⟩ (hExtEnd.trans he') haddr
            have hvalEnd := evalSym64_ext ⟨params, effs, ctx.memBase⟩ (hExtEnd.trans he') hval
            have hoffEq : offVal = offVal' := by rw [hoffEnd] at hoffEv; exact (Option.some.inj hoffEv).symm
            have hvalEq : val = val' := by rw [hvalEnd] at hvalEv; exact (Option.some.inj hvalEv).symm
            subst hoffEq; subst hvalEq
            obtain ⟨mem', hwrite, hLin', hout⟩ :=
              aarch64_store_matches_memStoreLE ctx.hMemAlign hMemBound' hLin hstore
            let st' : MachineState := { st with mem := mem', pc := st.pc + 4, steps := st.steps + 1 }
            have hsi : stepInstr st ins = .ok st' := by
              cases width <;> dsimp only at hins hwrite
              · subst hins; unfold stepInstr; dsimp only; rw [haddrRead, hvalRead, hwrite]
              · subst hins; unfold stepInstr; dsimp only; rw [haddrRead, hvalRead, hwrite]
              · subst hins; unfold stepInstr; dsimp only; rw [haddrRead, hvalRead, hwrite]
              · subst hins; unfold stepInstr; dsimp only; rw [haddrRead, hvalRead]
                have hadd0 : ctx.memBase + offVal.toUInt32.toUInt64 + UInt64.ofNat ((0 : UInt16).toNat * 8) =
                    ctx.memBase + offVal.toUInt32.toUInt64 := by simp
                rw [hadd0, hwrite]
            have hMemEq2 : MemEqOutside2 mem' st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) :=
              memEqOutside2_of_eq_outside_right (by rwa [← hCurMemLen])
            have hCode' : CodeLoaded mem' ctx.basePc ctx.codeBytes :=
              codeLoaded_of_memEqOutside2 ctx.hBaseBound hCodeStack
                ctx.hCodeMem hMemEq2 hCode
            have hCurMemLen' : curMem'.length = ctx.m.memSize :=
              (memStoreLE_length hstore).trans hCurMemLen
            have hRel' : SymMachRel nodes' ⟨params, effs ++ [0], ctx.memBase⟩ fplan initSp sym' st' := by
              rw [hsymEq]
              have hBase := symMachRel_eff_append (extra := [0]) (symMachRel_ext hRel he')
              refine ⟨hBase.regsLen, hBase.spillsLen, hBase.spEq, hBase.lrNone, hBase.regRel, ?_, hBase.flagsRel⟩
              intro k hk s hs hne
              obtain ⟨vk, hvk, hrm⟩ := hBase.spillRel k hk s hs hne
              refine ⟨vk, hvk, ?_⟩
              have hkn : (initSp + UInt64.ofNat (k * 8)).toNat = initSp.toNat + k * 8 :=
                u64_add_ofNat_toNat (by omega)
              have hEqR := readDWordLE_of_eq_outside (m1 := mem') (m2 := st.mem)
                (addr := initSp + UInt64.ofNat (k * 8))
                (lo := ctx.memBase.toNat) (hi := ctx.memBase.toNat + curMem.length)
                (by rw [hkn]; omega)
                (by intro a ⟨h1, h2, h3, h4⟩; rw [hkn] at h1 h2; rw [hCurMemLen] at h4
                    exact hMemStack a ⟨h3, h4, by omega, by omega⟩)
                hout
              rw [hEqR]; exact hrm
            refine ⟨1, st', effs ++ [0], curMem', curFuel, Nat.le_refl _, Nat.le_refl _,
              by simp [runStepsUnified, hstepU, hsi],
              fun k hk s hr => by
                have hk0 : k = 0 := by omega
                subst hk0; simp [runStepsUnified] at hr; subst hr; exact hPcIn,
              fun k hk s hr => by
                cases k with
                | zero => simp [runStepsUnified] at hr; subst hr; exact ⟨hCode, memEqOutside2_refl _ _ _ _ _⟩
                | succ j =>
                    have hj0 : j = 0 := by omega
                    subst hj0; simp [runStepsUnified, hstepU, hsi] at hr; subst hr
                    exact ⟨hCode', hMemEq2⟩,
              by dsimp only [st']; rw [hPc]; exact hnextPc,
              hRel.spEq, he', hw', hRel',
              by rw [he]; simp [hEffLen], hCurMemLen', hCode', hLin', hMemEq2,
              hrest, fun _ _ _ _ _ => rfl, rfl⟩
  cases ins with
  | movz _ _ _ _ | movk _ _ _ _ | orrReg _ _ _ _ | andReg _ _ _ _ | eorReg _ _ _ _
  | addReg _ _ _ _ | subReg _ _ _ _ | subsReg _ _ _ _ | addExtUxtw _ _ _
  | lslv _ _ _ _ | lsrv _ _ _ _ | asrv _ _ _ _ | csinc _ _ _ _ _ | sbfm _ _ _ _ _ =>
      exact hNoEff hStep
  | ldrb rt rn => exact hLoadCase .byte false false rt rn hStep rfl
  | ldrsbW rt rn => exact hLoadCase .byte true false rt rn hStep rfl
  | ldrsbX rt rn => exact hLoadCase .byte true true rt rn hStep rfl
  | ldrh rt rn => exact hLoadCase .half false false rt rn hStep rfl
  | ldrshW rt rn => exact hLoadCase .half true false rt rn hStep rfl
  | ldrshX rt rn => exact hLoadCase .half true true rt rn hStep rfl
  | ldrW rt rn => exact hLoadCase .word false false rt rn hStep rfl
  | ldrswX rt rn => exact hLoadCase .word true true rt rn hStep rfl
  | strb rt rn => exact hStoreCase .byte rt rn hStep rfl
  | strh rt rn => exact hStoreCase .half rt rn hStep rfl
  | strW rt rn => exact hStoreCase .word rt rn hStep rfl
  | ldrXImm rt rn imm12 =>
      by_cases hsp : rn == regSp
      · exact hNoEff (by unfold symStepInstr at hStep ⊢; simp [hsp] at hStep ⊢; exact hStep)
      · by_cases him0 : imm12 == 0
        · have hiEq : imm12 = 0 := beq_iff_eq.mp him0
          subst hiEq
          exact hLoadCase .dword false true rt rn (by unfold symStepInstr at hStep; simp [hsp] at hStep; exact hStep) rfl
        · unfold symStepInstr at hStep; simp [hsp, him0] at hStep
  | strXImm rt rn imm12 =>
      by_cases hsp : rn == regSp
      · exact hNoEff (by unfold symStepInstr at hStep ⊢; simp [hsp] at hStep ⊢; exact hStep)
      · by_cases him0 : imm12 == 0
        · have hiEq : imm12 = 0 := beq_iff_eq.mp him0
          subst hiEq
          exact hStoreCase .dword rt rn (by unfold symStepInstr at hStep; simp [hsp] at hStep; exact hStep) rfl
        · unfold symStepInstr at hStep; simp [hsp, him0] at hStep
  | bl imm26 =>
      unfold symStepInstr at hStep; dsimp only at hStep
      unfold symStepCall at hStep; dsimp only at hStep
      by_cases hge : (UInt64.ofNat idx + sext26 imm26).toNat ≥ ctx.prog.length
      · rw [ite_eq_left hge] at hStep; cases hStep
      · rw [ite_eq_right hge] at hStep
        cases hfc : findCalleeByEntry ctx.plan.funcs (UInt64.ofNat idx + sext26 imm26).toNat with
        | none => rw [hfc] at hStep; cases hStep
        | some callee =>
            simp only [hfc] at hStep
            cases hcf : ctx.m.functions[callee]? with
            | none => simp [hcf] at hStep
            | some cf =>
                simp only [hcf] at hStep
                cases hcb : cf.blocks[0]? with
                | none => simp [hcb] at hStep
                | some cb0 =>
                    simp only [hcb] at hStep
                    have hstart : ∃ n1 startReg,
                        ArenaExtends nodes n1 ∧ Sym64Wf n1 ∧
                        startReg = (if ctx.m.memSize > 0 then regX1 else regX0) ∧
                        cb0.params.length ≤ (if ctx.m.memSize > 0 then 7 else 8) ∧
                        (ctx.m.memSize > 0 → readRegZr st regX0 = ctx.memBase) ∧
                        (match readAbiCallArgs n1 sym startReg cb0.params.length with
                         | none => none
                         | some (n2, callArgs) =>
                             let (n3, effId) := intern64 n2 (.eff sym.effects.length)
                             some (n3, { sym with
                               regs := (clobberCallerSaved sym.regs).set regX0 effId
                               effects := sym.effects ++ [.call callee callArgs]
                               flags := none })) = some (nodes', sym') := by
                      by_cases hm : ctx.m.memSize > 0
                      · simp only [hm, ↓reduceIte] at hStep
                        cases hx0 : readSymReg nodes sym regX0 with
                        | none => simp [hx0] at hStep
                        | some p0 =>
                            simp only [hx0] at hStep
                            cases hmb : p0.1[p0.2]? with
                            | some nd =>
                                cases nd with
                                | memBase =>
                                    simp only [hmb] at hStep
                                    by_cases hle7 : cb0.params.length ≤ 7
                                    · simp only [hle7, ↓reduceIte] at hStep
                                      obtain ⟨he0, hw0, v0, hv0, hr0⟩ := readSymReg_sound hWf hRel hx0
                                      have hv0Eq : v0 = ctx.memBase := by
                                        rw [evalSym64_memBase_eq ⟨params, effs, ctx.memBase⟩ hmb] at hv0
                                        exact (Option.some.inj hv0).symm
                                      exact ⟨p0.1, regX1, he0, hw0, by simp [hm], by simpa [hm] using hle7,
                                        fun _ => by rw [hr0, hv0Eq], hStep⟩
                                    · simp [hle7] at hStep
                                | _ => simp [hmb] at hStep
                            | none => simp [hmb] at hStep
                      · simp only [hm, ↓reduceIte] at hStep
                        by_cases hle8 : cb0.params.length ≤ 8
                        · simp only [hle8, ↓reduceIte] at hStep
                          exact ⟨nodes, regX0, ArenaExtends.refl nodes, hWf, by simp [hm], by simpa [hm] using hle8,
                            fun h => absurd h hm, hStep⟩
                        · simp [hle8] at hStep
                    obtain ⟨n1, startReg, he1, hw1, hsrEq, hparamLe, hX0Mem, hCall⟩ := hstart
                    cases hra : readAbiCallArgs n1 sym startReg cb0.params.length with
                    | none => simp [hra] at hCall
                    | some p2 =>
                        simp only [hra, Option.some.injEq, Prod.mk.injEq] at hCall
                        obtain ⟨rfl, rfl⟩ := hCall
                        obtain ⟨he2, hw2, hargLen, hargsRead⟩ :=
                          readAbiCallArgs_sound hw1 (symMachRel_ext hRel he1) hra
                        have hdiff : (sym.effects ++ [A64MachEffect.call callee p2.2]).length - sym.effects.length = 1 := by simp
                        cases remEffs with
                        | nil => rw [hdiff] at hPrefix; simp at hPrefix
                        | cons hd tl =>
                            rw [hdiff] at hPrefix hRem'
                            simp only [List.take_succ_cons, List.take_zero, List.append_cancel_left_eq,
                              List.cons.injEq, and_true] at hPrefix
                            subst hPrefix
                            have htl : remEffs' = tl := by simpa using hRem'
                            subst htl
                            cases hExec with
                            | call hargSyms hvalLen hcalleeEx hrest =>
                                rename_i mem2 fuel' remFuel argVals retVal
                                obtain ⟨cf', cb0', cenv, hcf', hcb', hbp, hargMk, hevC, hpkC⟩ := hcalleeEx
                                rw [hcf] at hcf'; cases Option.some.inj hcf'
                                rw [hcb] at hcb'; cases Option.some.inj hcb'
                                obtain ⟨cfp, hcfp, hentry⟩ := findCalleeByEntry_spec hfc
                                have hArgsEq : ∀ (k : Nat) (v : UInt64), argVals[k]? = some v →
                                    readRegZr st (startReg + k) = v := by
                                  intro k v hv
                                  have hkLt : k < p2.2.length := by
                                    have := (List.getElem?_eq_some_iff.mp hv).1; omega
                                  obtain ⟨v1, hv1, hr1⟩ := hargsRead k hkLt
                                  obtain ⟨v2, hv2, hv2'⟩ := hargSyms k hkLt
                                  have hv2E := evalSym64_ext ⟨params, effs, ctx.memBase⟩ (hExtEnd.trans (he1.trans he2)) hv2
                                  rw [hv2E] at hv1; have hvEq : v2 = v1 := Option.some.inj hv1
                                  rw [hv] at hv2'; have hvEq2 : v = v2 := Option.some.inj hv2'
                                  rw [hr1, ← hvEq, ← hvEq2]
                                -- Step 1: execute `bl imm26` -> `st1` at callee entry with `lr = nextPc`.
                                have hlenProg : ctx.prog.length * 4 = ctx.codeBytes.length := ctx.prog_len_mul4
                                have htgtLt : (UInt64.ofNat idx + sext26 imm26).toNat < ctx.prog.length :=
                                  Nat.lt_of_not_ge hge
                                have hblTgt : st.pc + (sext26 imm26 <<< 2) =
                                    ctx.basePc + UInt64.ofNat (cfp.entryIdx * 4) := by
                                  rw [hPc, hentry]
                                  exact u64_shift2_pc_eq hlt (by have := ctx.hBaseBound; omega) (Nat.le_of_lt htgtLt)
                                have hblAlign : (st.pc + (sext26 imm26 <<< 2)).toNat % 4 = 0 := by
                                  rw [hblTgt, u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]
                                  have := ctx.hBaseAlign; omega
                                let st1 : MachineState :=
                                  { st with
                                    regs := writeRegZr st regLr (st.pc + 4)
                                    pc := ctx.basePc + UInt64.ofNat (cfp.entryIdx * 4)
                                    steps := st.steps + 1 }
                                have hblStep : stepUnified st = .ok st1 := by
                                  rw [hstepU]; unfold stepInstr; dsimp only
                                  rw [hblTgt]
                                  have hblAl' : ((ctx.basePc + UInt64.ofNat (cfp.entryIdx * 4)).toNat % 4 == 0) = true := by
                                    have h0 : (ctx.basePc + UInt64.ofNat (cfp.entryIdx * 4)).toNat % 4 = 0 := by
                                      rwa [← hblTgt]
                                    rw [h0]; rfl
                                  rw [ite_eq_left hblAl']
                                have hLr1 : readRegZr st1 regLr = ctx.basePc + UInt64.ofNat ((idx + 1) * 4) := by
                                  change readRegZr { st with regs := writeRegZr st regLr (st.pc + 4) } regLr = _
                                  rw [readRegZr_writeRegZr_self st regLr _ (by decide)]
                                  rw [hPc]; exact hnextPc
                                have hLr1Align : (readRegZr st1 regLr).toNat % 4 = 0 := by
                                  rw [hLr1]
                                  have hbound' : ctx.basePc.toNat + (idx + 1) * 4 ≤ 2 ^ 64 := by
                                    have := ctx.hBaseBound; have := ctx.prog_len_mul4; omega
                                  change ((ctx.basePc.toNat + ((idx + 1) * 4) % 2 ^ 64) % 2 ^ 64) % 4 = 0
                                  have := ctx.hBaseAlign
                                  have h264 : (2 ^ 64 : Nat) % 4 = 0 := rfl
                                  omega
                                have hSp1 : st1.sp = initSp := hRel.spEq
                                have hX01 : ctx.m.memSize > 0 → readRegZr st1 regX0 = ctx.memBase := by
                                  intro hm
                                  have := readRegZr_writeRegZr_ne st regLr regX0 (st.pc + 4) (by decide)
                                  change readRegZr { st with regs := writeRegZr st regLr (st.pc + 4) } regX0 = _
                                  simpa [readRegZr, st1] using this.trans (hX0Mem hm)
                                have hArgs1 : ∀ (k : Nat) (v : UInt64), argVals[k]? = some v →
                                    readRegZr st1 ((if ctx.m.memSize > 0 then regX1 else regX0) + k) = v := by
                                  intro k v hv
                                  have hkLt : k < cb0.params.length := by
                                    have := (List.getElem?_eq_some_iff.mp hv).1; omega
                                  have hneLr : (if ctx.m.memSize > 0 then regX1 else regX0) + k ≠ regLr := by
                                    by_cases hm : ctx.m.memSize > 0
                                    · simp only [hm, ↓reduceIte] at hparamLe ⊢; change 1 + k ≠ 30; omega
                                    · simp only [hm, ↓reduceIte] at hparamLe ⊢; change 0 + k ≠ 30; omega
                                  have hne := readRegZr_writeRegZr_ne st regLr ((if ctx.m.memSize > 0 then regX1 else regX0) + k) (st.pc + 4) hneLr
                                  rw [← hsrEq] at hne
                                  have hst1eq : readRegZr st1 (startReg + k) = readRegZr st (startReg + k) := by
                                    rw [hsrEq]; simpa [readRegZr, st1, ← hsrEq] using hne
                                  rw [← hsrEq]; exact hst1eq.trans (hArgsEq k v hv)
                                -- Step 2: invoke `CalleeContract64`!
                                obtain ⟨cSteps, st2, hCrun, hCpcIn, hCinv, hCpc, hCsp, hCcs, hCfp, hCx0, hCcode, hClin, hCmemEq⟩ :=
                                  hCallee (by omega) hcf hcfp hcb hbp hargMk hCurMemLen hevC hpkC (by rw [hSp1]; exact hBudgetLe)
                                    (by omega) (by rw [hSp1]; exact hSpAlign) hLr1Align
                                    (memDisjoint64_sub_right hCodeStack (by rw [hSp1]; exact hBudgetLo) (by rw [hSp1]; omega))
                                    (memDisjoint64_sub_right hMemStack (by rw [hSp1]; exact hBudgetLo) (by rw [hSp1]; omega))
                                    hCode hLin rfl hX01 hArgs1 (by rw [hvalLen, hargLen])
                                have hTotalRun : runStepsUnified (1 + cSteps) st = .ok st2 := by
                                  rw [show 1 + cSteps = cSteps + 1 by omega]
                                  simp [runStepsUnified, hblStep, hCrun]
                                have hEq2 : MemEqOutside2 st2.mem st.mem stackLo stackHi
                                    ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) :=
                                  memEqOutside2_mono hCmemEq (by rw [hSp1]; exact hBudgetLo) (by rw [hSp1]; omega)
                                    (Nat.le_refl _) (Nat.le_refl _)
                                have hint := intern64_spec p2.1 (.eff sym.effects.length) hw2
                                  (by simp)
                                have hEffEv : evalSym64 ⟨params, effs ++ [retVal], ctx.memBase⟩
                                    (intern64 p2.1 (.eff sym.effects.length)).1
                                    (intern64 p2.1 (.eff sym.effects.length)).2 = some retVal := by
                                  rw [evalSym64_eff_eq _ hint.2.2.2]
                                  simp [← hEffLen]
                                have hRel2 := symMachRel_ext hRel ((he1.trans he2).trans hint.1)
                                have hSpillDisj : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)
                                    initSp.toNat (initSp.toNat + fplan.spillSlots * 8) :=
                                  memDisjoint64_sub_right hMemStack hStackLo hStackHi
                                have hRelFinal : SymMachRel (intern64 p2.1 (.eff sym.effects.length)).1
                                    ⟨params, effs ++ [retVal], ctx.memBase⟩ fplan initSp
                                    { sym with
                                      regs := (clobberCallerSaved sym.regs).set regX0 (intern64 p2.1 (.eff sym.effects.length)).2
                                      effects := sym.effects ++ [A64MachEffect.call callee p2.2]
                                      flags := none } st2 := by
                                  have hlenC : (clobberCallerSaved sym.regs).length = 32 := by
                                    unfold clobberCallerSaved; rw [clobberCallerSavedAux_length, hRel2.regsLen]
                                  refine ⟨by rw [List.length_set, hlenC], hRel2.spillsLen, hCsp.trans hSp1,
                                    by
                                      rw [List.getElem?_set_ne (by decide : regX0 ≠ regLr)]
                                      unfold clobberCallerSaved
                                      rw [clobberCallerSavedAux_getElem?, Nat.zero_add, hRel2.lrNone]
                                      simp [isCallerSavedRegA64, regLr]
                                      try rfl,
                                    ?_, ?_, fun _ h => by cases h⟩
                                  · intro r hr s hs hne hz h18 hsp
                                    by_cases hx0 : r = regX0
                                    · subst hx0
                                      rw [List.getElem?_set_self (by rw [hlenC]; decide)] at hs
                                      cases Option.some.inj hs
                                      exact ⟨retVal, hEffEv, hCx0⟩
                                    · rw [List.getElem?_set_ne (Ne.symm hx0)] at hs
                                      unfold clobberCallerSaved at hs
                                      rw [clobberCallerSavedAux_getElem?, Nat.zero_add] at hs
                                      cases hget : sym.regs[r]? with
                                      | none => simp [hget] at hs
                                      | some s0 =>
                                          simp only [hget, Option.some.injEq] at hs
                                          by_cases hcaller : isCallerSavedRegA64 r = true
                                          · simp [hcaller] at hs; exact absurd hs.symm hne
                                          · simp only [hcaller, Bool.false_eq_true, ↓reduceIte] at hs; subst hs
                                            obtain ⟨v, hv, hr0⟩ := hRel2.regRel r hr s0 hget hne hz h18 hsp
                                            refine ⟨v, evalSym64_eff_append ⟨params, effs, _⟩ _ [retVal] hv, ?_⟩
                                            by_cases hfp : r = regFp
                                            · subst hfp
                                              rw [hCfp]
                                              have hne := readRegZr_writeRegZr_ne st regLr regFp (st.pc + 4) (by decide)
                                              exact (by simpa [readRegZr, st1] using hne : readRegZr st1 regFp = readRegZr st regFp).trans hr0
                                            · by_cases hlr : r = regLr
                                              · subst hlr; rw [hRel2.lrNone] at hget
                                                cases Option.some.inj hget; exact absurd rfl hne
                                              · have hcs : isCalleeSavedRegA64 r = true := by
                                                  unfold isCallerSavedRegA64 at hcaller
                                                  have hne18 : r ≠ 18 := by simpa [regX18] using h18
                                                  have hne29 : r ≠ 29 := by simpa [regFp] using hfp
                                                  have hne30 : r ≠ 30 := by simpa [regLr] using hlr
                                                  have hne31 : r ≠ 31 := by simpa [regZr] using hz
                                                  have hnot : ¬(r ≤ 17) := by
                                                    intro hle; exact hcaller (by unfold regX17; exact decide_eq_true hle)
                                                  have h19 : 19 ≤ r := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hnot) (Ne.symm hne18))
                                                  have h28 : r ≤ 28 := by
                                                    by_cases h29 : r < 29
                                                    · exact Nat.le_of_lt_succ h29
                                                    · exfalso
                                                      have hge29 : 29 ≤ r := Nat.le_of_not_lt h29
                                                      rcases Nat.eq_or_lt_of_le hge29 with e | gt29
                                                      · exact hne29 e.symm
                                                      · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt gt29) with e | gt30
                                                        · exact hne30 e.symm
                                                        · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt gt30) with e | gt31
                                                          · exact hne31 e.symm
                                                          · exact Nat.not_lt_of_ge (Nat.succ_le_of_lt gt31) hr
                                                  unfold isCalleeSavedRegA64 regX19 regX28
                                                  rw [decide_eq_true (show r ≥ 19 from h19), decide_eq_true h28]; rfl
                                                rw [hCcs r hcs]
                                                have hne := readRegZr_writeRegZr_ne st regLr r (st.pc + 4) hlr
                                                exact (by simpa [readRegZr, st1] using hne : readRegZr st1 r = readRegZr st r).trans hr0
                                  · intro k hk s hs hne
                                    obtain ⟨v, hv, hrd⟩ := hRel2.spillRel k hk s hs hne
                                    refine ⟨v, evalSym64_eff_append ⟨params, effs, _⟩ _ [retVal] hv, ?_⟩
                                    have hkn : (initSp + UInt64.ofNat (k * 8)).toNat = initSp.toNat + k * 8 :=
                                      u64_add_ofNat_toNat (by omega)
                                    have hEqR : readDWordLE st2.mem (initSp + UInt64.ofNat (k * 8)) =
                                        readDWordLE st.mem (initSp + UInt64.ofNat (k * 8)) := by
                                      unfold readDWordLE
                                      have hbyte : ∀ j < 8, st2.mem (initSp + UInt64.ofNat (k * 8) + UInt64.ofNat j) =
                                          st.mem (initSp + UInt64.ofNat (k * 8) + UInt64.ofNat j) := by
                                        intro j hj
                                        have haNat : (initSp + UInt64.ofNat (k * 8) + UInt64.ofNat j).toNat = initSp.toNat + k * 8 + j := by
                                          rw [u64_add_ofNat_add, u64_add_ofNat_toNat (by omega)]; omega
                                        have h1 : (initSp + UInt64.ofNat (k * 8) + UInt64.ofNat j).toNat < st1.sp.toNat - stackBudget ∨
                                            st1.sp.toNat ≤ (initSp + UInt64.ofNat (k * 8) + UInt64.ofNat j).toNat :=
                                          Or.inr (by rw [haNat, hSp1]; omega)
                                        have h2 : (initSp + UInt64.ofNat (k * 8) + UInt64.ofNat j).toNat < ctx.memBase.toNat ∨
                                            ctx.memBase.toNat + ctx.m.memSize ≤ (initSp + UInt64.ofNat (k * 8) + UInt64.ofNat j).toNat := by
                                          rw [haNat]
                                          by_cases hlt : initSp.toNat + k * 8 + j < ctx.memBase.toNat
                                          · exact Or.inl hlt
                                          · right; exact Nat.le_of_not_lt fun hlt2 =>
                                              hSpillDisj (initSp.toNat + k * 8 + j) ⟨by omega, hlt2, by omega, by omega⟩
                                        exact hCmemEq _ h1 h2
                                      have hb0 : st2.mem (initSp + UInt64.ofNat (k * 8)) = st.mem (initSp + UInt64.ofNat (k * 8)) := by simpa using hbyte 0 (by omega)
                                      have hb1 : st2.mem (initSp + UInt64.ofNat (k * 8) + 1) = st.mem (initSp + UInt64.ofNat (k * 8) + 1) := by simpa using hbyte 1 (by omega)
                                      have hb2 : st2.mem (initSp + UInt64.ofNat (k * 8) + 2) = st.mem (initSp + UInt64.ofNat (k * 8) + 2) := by simpa using hbyte 2 (by omega)
                                      have hb3 : st2.mem (initSp + UInt64.ofNat (k * 8) + 3) = st.mem (initSp + UInt64.ofNat (k * 8) + 3) := by simpa using hbyte 3 (by omega)
                                      have hb4 : st2.mem (initSp + UInt64.ofNat (k * 8) + 4) = st.mem (initSp + UInt64.ofNat (k * 8) + 4) := by simpa using hbyte 4 (by omega)
                                      have hb5 : st2.mem (initSp + UInt64.ofNat (k * 8) + 5) = st.mem (initSp + UInt64.ofNat (k * 8) + 5) := by simpa using hbyte 5 (by omega)
                                      have hb6 : st2.mem (initSp + UInt64.ofNat (k * 8) + 6) = st.mem (initSp + UInt64.ofNat (k * 8) + 6) := by simpa using hbyte 6 (by omega)
                                      have hb7 : st2.mem (initSp + UInt64.ofNat (k * 8) + 7) = st.mem (initSp + UInt64.ofNat (k * 8) + 7) := by simpa using hbyte 7 (by omega)
                                      rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
                                    rw [hEqR]; exact hrd
                                refine ⟨1 + cSteps, st2, effs ++ [retVal], mem2, min remFuel fuel',
                                  by omega, by omega, hTotalRun,
                                  fun k hk s hr => by
                                    cases k with
                                    | zero => simp [runStepsUnified] at hr; subst hr; exact hPcIn
                                    | succ j =>
                                        simp only [runStepsUnified, hblStep] at hr
                                        exact hCpcIn j (by omega) s hr,
                                  fun k hk s hr => by
                                    cases k with
                                    | zero => simp [runStepsUnified] at hr; subst hr; exact ⟨hCode, memEqOutside2_refl _ _ _ _ _⟩
                                    | succ j =>
                                        simp only [runStepsUnified, hblStep] at hr
                                        obtain ⟨hcj, heqj⟩ := hCinv j (by omega) s hr
                                        exact ⟨hcj, memEqOutside2_mono heqj (by rw [hSp1]; exact hBudgetLo) (by rw [hSp1]; omega)
                                          (Nat.le_refl _) (Nat.le_refl _)⟩,
                                  hCpc.trans hLr1, hCsp.trans hSp1,
                                  (he1.trans he2).trans hint.1, hint.2.1, hRelFinal,
                                  by simp [hEffLen], (evalV2Core_mem_length fuel' curMem (.block callee 0 cenv) retVal mem2 remFuel hevC).trans hCurMemLen,
                                  hCcode, hClin, hEq2, hrest,
                                  fun r _ _ hcs _ => by
                                    rw [hCcs r hcs]; dsimp only [st1]
                                    exact readRegZr_writeRegZr_ne st regLr r _ (by
                                      intro e; subst e; simp [isCalleeSavedRegA64, regLr, regX19, regX28] at hcs),
                                  by
                                    rw [hCfp]; dsimp only [st1]
                                    exact readRegZr_writeRegZr_ne st regLr regFp _ (by decide)⟩
  | addImm _ _ _ _ | subImm _ _ _ _ | b _ | cbz _ _ _ | cbnz _ _ _ | ret =>
      simp [symStepInstr] at hStep

/-! ## 3d. Range Effectful & Trapping Symbolic Execution Soundness -/

private theorem intern64_ext (n : List Sym64) (nd : Sym64) : ArenaExtends n (intern64 n nd).1 := by
  unfold intern64
  split
  · exact ArenaExtends.refl _
  · exact ⟨by simp, fun i hi => by simp [List.getElem?_append_left hi]⟩

private theorem c64_ext (n : List Sym64) (c : UInt64) : ArenaExtends n (c64 n c).1 :=
  intern64_ext n (.const c)

private theorem symStepInstr_effects_ext
    {nodes nodes' : List Sym64} {m : ModuleV2} {plan : AArch64Plan} {fplan : AArch64FuncPlan}
    {progLen cur : Nat} {ins : A64Instr} {allowEffects allowX28 : Bool}
    {sym sym' : SymMachState}
    (h : symStepInstr nodes m plan fplan progLen cur ins allowEffects allowX28 sym = some (nodes', sym')) :
    ∃ extra, sym'.effects = sym.effects ++ extra ∧ extra.length ≤ 1 := by
  have hrr : ∀ {op rd rn rm},
      symStepRR nodes fplan (m.memSize > 0) allowX28 op rd rn rm sym = some (nodes', sym') →
      sym'.effects = sym.effects := fun hr => by
    unfold symStepRR at hr
    split at hr; · cases hr
    split at hr; · cases hr
    split at hr; · cases hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨_, rfl⟩ := hr
    unfold writeSymReg; split <;> rfl
  have hld : ∀ {w s d rt rn},
      symStepMemLoad nodes fplan (m.memSize > 0) allowEffects allowX28 w s d rt rn sym = some (nodes', sym') →
      ∃ extra, sym'.effects = sym.effects ++ extra ∧ extra.length ≤ 1 := fun hl => by
    unfold symStepMemLoad at hl
    split at hl; · cases hl
    split at hl; · cases hl
    split at hl; · cases hl
    simp only [Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨_, rfl⟩ := hl
    exact ⟨[_], by unfold writeSymReg; split <;> rfl, Nat.le_refl 1⟩
  have hst : ∀ {w rt rn},
      symStepMemStore nodes (m.memSize > 0) allowEffects w rt rn sym = some (nodes', sym') →
      ∃ extra, sym'.effects = sym.effects ++ extra ∧ extra.length ≤ 1 := fun hs => by
    unfold symStepMemStore at hs
    split at hs; · cases hs
    split at hs; · cases hs
    split at hs; · cases hs
    split at hs; · cases hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨_, rfl⟩ := hs
    exact ⟨[_], rfl, Nat.le_refl 1⟩
  cases ins with
  | orrReg _ _ _ _ | andReg _ _ _ _ | eorReg _ _ _ _ | addReg _ _ _ _ | subReg _ _ _ _
  | lslv _ _ _ _ | lsrv _ _ _ _ | asrv _ _ _ _ =>
      exact ⟨[], by simpa using hrr h, by decide⟩
  | addExtUxtw _ _ _ =>
      dsimp only [symStepInstr] at h; split at h; · cases h
      exact ⟨[], by simpa using hrr h, by decide⟩
  | movz _ _ _ _ =>
      dsimp only [symStepInstr] at h
      split at h; · cases h
      split at h; · cases h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
      exact ⟨[], by unfold writeSymReg; split <;> simp, by decide⟩
  | movk _ rd _ _ =>
      dsimp only [symStepInstr] at h
      split at h; · cases h
      split at h; · cases h
      cases h1 : readSymReg nodes sym rd with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : isConstSym64 p1.1[p1.2]? with
          | none => simp [h2] at h
          | some prev =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
              exact ⟨[], by unfold writeSymReg; split <;> simp, by decide⟩
  | subsReg _ _ rn rm =>
      dsimp only [symStepInstr] at h
      split at h; · cases h
      cases h1 : readSymReg nodes sym rn with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : readSymReg p1.1 sym rm with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
              exact ⟨[], by simp, by decide⟩
  | csinc _ _ _ _ cond =>
      dsimp only [symStepInstr] at h
      split at h; · cases h
      split at h; · cases h
      cases h1 : sym.flags with
      | none => simp [h1] at h
      | some cmp =>
          simp only [h1] at h
          cases h2 : condToCmpOp cmp.sf cond with
          | none => simp [h2] at h
          | some op =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
              exact ⟨[], by unfold writeSymReg; split <;> simp, by decide⟩
  | sbfm _ _ rn _ _ =>
      dsimp only [symStepInstr] at h
      split at h; · cases h
      split at h; · cases h
      cases h1 : readSymReg nodes sym rn with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
          exact ⟨[], by unfold writeSymReg; split <;> simp, by decide⟩
  | ldrb _ _ | ldrh _ _ | ldrW _ _ | ldrsbW _ _ | ldrshW _ _ | ldrsbX _ _ | ldrshX _ _ | ldrswX _ _ =>
      exact hld h
  | strb _ _ | strh _ _ | strW _ _ =>
      exact hst h
  | ldrXImm rt rn imm12 =>
      dsimp only [symStepInstr] at h
      by_cases hsp : rn == regSp
      · simp only [hsp, ↓reduceIte] at h
        split at h; · cases h
        cases h2 : sym.spills[imm12.toNat]? with
        | none => simp [h2] at h
        | some v =>
            simp only [h2] at h
            by_cases hno : v == noSym
            · simp [hno] at h
            · simp only [hno, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              exact ⟨[], by unfold writeSymReg; split <;> simp, by decide⟩
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · exact hld h
        · cases h
  | strXImm rt rn imm12 =>
      dsimp only [symStepInstr] at h
      by_cases hsp : rn == regSp
      · simp only [hsp, ↓reduceIte] at h
        cases h1 : readSymReg nodes sym rt with
        | none => simp [h1] at h
        | some p1 =>
            simp only [h1] at h
            split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
              exact ⟨[], by simp, by decide⟩
            · cases h
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · exact hst h
        · cases h
  | bl _ =>
      dsimp only [symStepInstr, symStepCall] at h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
      exact ⟨[_], rfl, Nat.le_refl 1⟩
  | addImm _ _ _ _ | subImm _ _ _ _ | b _ | cbz _ _ _ | cbnz _ _ _ | ret =>
      simp [symStepInstr] at h

private theorem symExecRangeAux_effects_ext
    {m : ModuleV2} {plan : AArch64Plan} {fplan : AArch64FuncPlan}
    {prog : List A64Instr} {allowEffects allowX28 : Bool} :
    ∀ {fuel cur : Nat} {nodes nodes' : List Sym64} {sym sym' : SymMachState},
      symExecRangeAux m plan fplan prog allowEffects allowX28 fuel cur nodes sym = some (nodes', sym') →
      ∃ extra, sym'.effects = sym.effects ++ extra
  | 0, _, _, _, _, _, h => by simp [symExecRangeAux] at h; exact ⟨[], by simp [h.2]⟩
  | fuel + 1, cur, nodes, nodes', sym, sym', h => by
      simp only [symExecRangeAux] at h
      cases hi : prog[cur]? with
      | none => simp [hi] at h
      | some ins =>
          simp only [hi] at h
          cases hs : symStepInstr nodes m plan fplan prog.length cur ins allowEffects allowX28 sym with
          | none => simp [hs] at h
          | some p =>
              simp only [hs] at h
              obtain ⟨e1, he1, _⟩ := symStepInstr_effects_ext hs
              obtain ⟨e2, he2⟩ := symExecRangeAux_effects_ext h
              exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩

private theorem gatherArgs_error_ne_trapped {env : List UInt64} {args : List Nat} {e : EvalErrorV2}
    (h : gatherArgs env args = .error e) : e ≠ .trapped := by
  induction args with
  | nil => simp [gatherArgs] at h
  | cons a rest ih =>
      simp only [gatherArgs] at h
      cases h1 : env[a]? with
      | none => simp [h1] at h; subst h; decide
      | some _ =>
          simp only [h1] at h
          cases hg : gatherArgs env rest with
          | ok _ => simp [hg] at h
          | error e' => simp only [hg, Except.error.injEq] at h; subst h; exact ih hg

private theorem bindParams_error_ne_trapped {n : Nat} {vts : List IntTy} {ps : List Nat} {vals : List UInt64} {e : EvalErrorV2}
    (h : bindParams n vts ps vals = .error e) : e ≠ .trapped := by
  unfold bindParams at h
  split at h
  · simp at h; subst h; decide
  · have go : ∀ (ps : List Nat) (vals acc : List UInt64) (e : EvalErrorV2),
        bindParams.go vts ps vals acc = .error e → e ≠ .trapped := by
      intro ps; induction ps with
      | nil => intro vals acc e hg; cases vals <;> simp [bindParams.go] at hg <;> subst hg <;> decide
      | cons p ps ih =>
          intro vals acc e hg; cases vals with
          | nil => simp [bindParams.go] at hg; subst hg; decide
          | cons v vs =>
              simp only [bindParams.go] at hg
              split at hg
              · cases hv : vts[p]? with
                | none => simp [hv] at hg; subst hg; decide
                | some _ => simp only [hv] at hg; exact ih vs _ e hg
              · simp at hg; subst hg; decide
    exact go ps vals _ e h

private theorem symStepInstr_arena_ext
    {nodes nodes' : List Sym64} {m : ModuleV2} {plan : AArch64Plan} {fplan : AArch64FuncPlan}
    {progLen cur : Nat} {ins : A64Instr} {allowEffects allowX28 : Bool}
    {sym sym' : SymMachState}
    (h : symStepInstr nodes m plan fplan progLen cur ins allowEffects allowX28 sym = some (nodes', sym')) :
    ArenaExtends nodes nodes' := by
  have hread : ∀ {n n' : List Sym64} {s : SymMachState} {r : Reg} {id : Nat},
      readSymReg n s r = some (n', id) → ArenaExtends n n' := by
    intro n n' s r id hr
    unfold readSymReg at hr
    by_cases hz : r == regZr
    · simp only [hz, ↓reduceIte, Option.some.injEq] at hr
      rw [show n' = (c64 n 0).1 from (congrArg Prod.fst hr).symm]; exact c64_ext n 0
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hr
      by_cases h18 : r == regX18
      · simp [h18] at hr
      · simp only [h18, Bool.false_eq_true, ↓reduceIte] at hr
        cases hrg : s.regs[r]? with
        | none => simp [hrg] at hr
        | some v =>
            simp only [hrg] at hr
            by_cases hno : v == noSym
            · simp [hno] at hr
            · simp only [hno, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
              rw [← hr.1]; exact ArenaExtends.refl _
  have hmk : ∀ n op a b, ArenaExtends n (mkOp64 n op a b).1 := fun n op a b => by
    unfold mkOp64
    dsimp only
    cases isConstSym64 n[a]? <;> cases isConstSym64 n[b]?
    all_goals try exact c64_ext _ _
    all_goals
      cases op <;> dsimp only <;>
        repeat' (first | exact intern64_ext _ _ | exact c64_ext _ _ | exact ArenaExtends.refl _ | split)
  have hrr : ∀ {n n' : List Sym64} {s s' : SymMachState} {hm ax : Bool} {op rd rn rm},
      symStepRR n fplan hm ax op rd rn rm s = some (n', s') → ArenaExtends n n' := by
    intro n n' s s' hm ax op rd rn rm hr
    unfold symStepRR at hr
    split at hr; · cases hr
    cases h1 : readSymReg n s rn with
    | none => simp [h1] at hr
    | some p1 =>
        simp only [h1] at hr
        cases h2 : readSymReg p1.1 s rm with
        | none => simp [h2] at hr
        | some p2 =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at hr
            rw [← hr.1]; exact ((hread h1).trans (hread h2)).trans (hmk _ _ _ _)
  have hextOff : ∀ {n n' : List Sym64} {a o : Nat}, extractA64MemOffset n a = some (n', o) → ArenaExtends n n' := by
    intro n n' a o he
    unfold extractA64MemOffset at he
    cases hnd : n[a]? with
    | none => simp [hnd] at he
    | some nd =>
        simp only [hnd] at he
        cases nd with
        | memBase =>
            simp only [Option.some.injEq] at he
            rw [show n' = (c64 n 0).1 from (congrArg Prod.fst he).symm]; exact c64_ext _ _
        | op op lhs rhs =>
            cases op with
            | addExtUxtw =>
                simp only at he
                cases hl : n[lhs]? with
                | none => simp [hl] at he
                | some lnd =>
                    simp only [hl] at he
                    cases lnd with
                    | memBase => simp only [Option.some.injEq, Prod.mk.injEq] at he; rw [← he.1]; exact ArenaExtends.refl _
                    | _ => cases he
            | _ => cases he
        | _ => cases he
  have hargs : ∀ {n n' : List Sym64} {s : SymMachState} {sr c : Nat} {ls : List Nat},
      readAbiCallArgs n s sr c = some (n', ls) → ArenaExtends n n' := by
    intro n n' s sr c
    induction c generalizing n n' sr with
    | zero => intro ls hr; simp [readAbiCallArgs] at hr; rw [← hr.1]; exact ArenaExtends.refl _
    | succ k ih =>
        intro ls hr; simp only [readAbiCallArgs] at hr
        cases h1 : readSymReg n s sr with
        | none => simp [h1] at hr
        | some p1 =>
            simp only [h1] at hr
            cases h2 : readAbiCallArgs p1.1 s (sr + 1) k with
            | none => simp [h2] at hr
            | some p2 =>
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at hr
                rw [← hr.1]; exact (hread h1).trans (ih h2)
  have hload : ∀ {n n' : List Sym64} {hm ae ax : Bool} {w s d rt rn st st'},
      symStepMemLoad n fplan hm ae ax w s d rt rn st = some (n', st') → ArenaExtends n n' := by
    intro n n' hm ae ax w s d rt rn st st' hl
    unfold symStepMemLoad at hl
    split at hl; · cases hl
    cases h1 : readSymReg n st rn with
    | none => simp [h1] at hl
    | some p1 =>
        simp only [h1] at hl
        cases h2 : extractA64MemOffset p1.1 p1.2 with
        | none => simp [h2] at hl
        | some p2 =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at hl
            rw [← hl.1]; exact ((hread h1).trans (hextOff h2)).trans (intern64_ext _ _)
  have hstore : ∀ {n n' : List Sym64} {hm ae : Bool} {w rt rn st st'},
      symStepMemStore n hm ae w rt rn st = some (n', st') → ArenaExtends n n' := by
    intro n n' hm ae w rt rn st st' hs
    unfold symStepMemStore at hs
    split at hs; · cases hs
    cases h1 : readSymReg n st rn with
    | none => simp [h1] at hs
    | some p1 =>
        simp only [h1] at hs
        cases h2 : readSymReg p1.1 st rt with
        | none => simp [h2] at hs
        | some p2 =>
            simp only [h2] at hs
            cases h3 : extractA64MemOffset p2.1 p1.2 with
            | none => simp [h3] at hs
            | some p3 =>
                simp only [h3, Option.some.injEq, Prod.mk.injEq] at hs
                rw [← hs.1]; exact ((hread h1).trans (hread h2)).trans (hextOff h3)
  cases ins with
  | orrReg _ _ _ _ | andReg _ _ _ _ | eorReg _ _ _ _ | addReg _ _ _ _ | subReg _ _ _ _
  | lslv _ _ _ _ | lsrv _ _ _ _ | asrv _ _ _ _ =>
      exact hrr h
  | addExtUxtw _ _ _ =>
      dsimp only [symStepInstr] at h; split at h; · cases h
      exact hrr h
  | movz _ _ _ _ =>
      dsimp only [symStepInstr] at h
      split at h; · cases h
      split at h; · cases h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact c64_ext _ _
  | movk _ rd _ _ =>
      dsimp only [symStepInstr] at h
      split at h; · cases h
      split at h; · cases h
      cases h1 : readSymReg nodes sym rd with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : isConstSym64 p1.1[p1.2]? with
          | none => simp [h2] at h
          | some prev =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
              exact (hread h1).trans (c64_ext _ _)
  | subsReg _ rd rn rm =>
      dsimp only [symStepInstr] at h
      split at h; · cases h
      cases h1 : readSymReg nodes sym rn with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : readSymReg p1.1 sym rm with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
              exact (hread h1).trans (hread h2)
  | csinc _ _ _ _ cond =>
      dsimp only [symStepInstr] at h
      split at h; · cases h
      split at h; · cases h
      cases h1 : sym.flags with
      | none => simp [h1] at h
      | some cmp =>
          simp only [h1] at h
          cases h2 : condToCmpOp cmp.sf cond with
          | none => simp [h2] at h
          | some op =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hmk _ _ _ _
  | sbfm _ _ rn _ _ =>
      dsimp only [symStepInstr] at h
      split at h; · cases h
      split at h; · cases h
      cases h1 : readSymReg nodes sym rn with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
          exact ((hread h1).trans (c64_ext _ _)).trans (hmk _ _ _ _)
  | ldrb _ _ | ldrh _ _ | ldrW _ _ | ldrsbW _ _ | ldrshW _ _ | ldrsbX _ _ | ldrshX _ _ | ldrswX _ _ =>
      exact hload h
  | strb _ _ | strh _ _ | strW _ _ =>
      exact hstore h
  | ldrXImm rt rn imm12 =>
      dsimp only [symStepInstr] at h
      by_cases hsp : rn == regSp
      · simp only [hsp, ↓reduceIte] at h
        split at h; · cases h
        cases h2 : sym.spills[imm12.toNat]? with
        | none => simp [h2] at h
        | some v =>
            simp only [h2] at h
            by_cases hno : v == noSym
            · simp [hno] at h
            · simp only [hno, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1]; exact ArenaExtends.refl _
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · exact hload h
        · cases h
  | strXImm rt rn imm12 =>
      dsimp only [symStepInstr] at h
      by_cases hsp : rn == regSp
      · simp only [hsp, ↓reduceIte] at h
        cases h1 : readSymReg nodes sym rt with
        | none => simp [h1] at h
        | some p1 =>
            simp only [h1] at h
            split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hread h1
            · cases h
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · exact hstore h
        · cases h
  | bl _ =>
      dsimp only [symStepInstr, symStepCall] at h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      by_cases hmem : m.memSize > 0
      · rw [ite_eq_left (by simp [hmem])] at h
        cases hr0 : readSymReg nodes sym regX0 with
        | none => simp [hr0] at h
        | some p0 =>
            simp only [hr0] at h
            cases hnd : p0.1[p0.2]? with
            | none => simp [hnd] at h
            | some nd =>
                cases nd <;> simp only [hnd] at h
                any_goals cases h
                split at h
                · cases h
                · rename_i n1 startReg heq
                  split at heq
                  · simp only [Option.some.injEq, Prod.mk.injEq] at heq
                    obtain ⟨rfl, rfl⟩ := heq
                    split at h
                    · cases h
                    · rename_i p1 h1
                      simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
                      exact ((hread hr0).trans (hargs h1)).trans (intern64_ext _ _)
                  · cases heq
      · rw [ite_eq_right (by intro hc; exact hmem (by simpa using hc))] at h
        split at h
        · cases h
        · rename_i n1 startReg heq
          split at heq
          · simp only [Option.some.injEq, Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            split at h
            · cases h
            · rename_i p1 h1
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
              exact (hargs h1).trans (intern64_ext _ _)
          · cases heq
  | addImm _ _ _ _ | subImm _ _ _ _ | b _ | cbz _ _ _ | cbnz _ _ _ | ret =>
      simp [symStepInstr] at h

private theorem symExecRangeAux_arena_ext
    {m : ModuleV2} {plan : AArch64Plan} {fplan : AArch64FuncPlan}
    {prog : List A64Instr} {allowEffects allowX28 : Bool} :
    ∀ {fuel cur : Nat} {nodes nodes' : List Sym64} {sym sym' : SymMachState},
      symExecRangeAux m plan fplan prog allowEffects allowX28 fuel cur nodes sym = some (nodes', sym') →
      ArenaExtends nodes nodes'
  | 0, _, _, _, _, _, h => by simp [symExecRangeAux] at h; rw [← h.1]; exact ArenaExtends.refl _
  | fuel + 1, cur, nodes, nodes', sym, sym', h => by
      simp only [symExecRangeAux] at h
      cases hi : prog[cur]? with
      | none => simp [hi] at h
      | some ins =>
          simp only [hi] at h
          cases hs : symStepInstr nodes m plan fplan prog.length cur ins allowEffects allowX28 sym with
          | none => simp [hs] at h
          | some p =>
              simp only [hs] at h
              exact (symStepInstr_arena_ext hs).trans (symExecRangeAux_arena_ext h)

private theorem symExecRangeAux_sound_eff
    {ctx : ProgCtx64} {fplan : AArch64FuncPlan} {fw : Nat → Nat} {peakBound maxFuel : Nat}
    {params effs effsEnd : List UInt64} {curMem finalMem : List UInt8}
    {curFuel finalFuel : Nat} {remEffs remEffs' : List A64MachEffect}
    {initSp : UInt64} {stackLo stackHi stackBudget : Nat}
    {nodesEnd : List Sym64}
    (hSpAlign : initSp.toNat % 16 = 0)
    (hStackLo : stackLo ≤ initSp.toNat)
    (hStackHi : initSp.toNat + fplan.spillSlots * 8 ≤ stackHi)
    (hStackBound : stackHi ≤ 2 ^ 64)
    (hBudgetLe : stackBudget ≤ initSp.toNat)
    (hBudgetLo : stackLo ≤ initSp.toNat - stackBudget)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length) stackLo stackHi)
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) stackLo stackHi)
    (hCallPeak : peakBound ≤ stackBudget)
    (hCallee : CalleeContract64 ctx fw peakBound maxFuel) :
    ∀ {fuel cur : Nat} {nodes nodes' : List Sym64} {sym sym' : SymMachState} {st : MachineState},
      curFuel ≤ maxFuel →
      Sym64Wf nodes →
      ArenaExtends nodesEnd nodes →
      SymMachRel nodes ⟨params, effs, ctx.memBase⟩ fplan initSp sym st →
      effs.length = sym.effects.length →
      curMem.length = ctx.m.memSize →
      st.pc = ctx.basePc + UInt64.ofNat (cur * 4) →
      CodeLoaded st.mem ctx.basePc ctx.codeBytes →
      LinearMemLoaded st.mem ctx.memBase curMem →
      symExecRangeAux ctx.m ctx.plan fplan ctx.prog true false fuel cur nodes sym = some (nodes', sym') →
      ExecA64MachEffects fw peakBound ctx.m nodesEnd params ctx.memBase remEffs
        effs curMem curFuel effsEnd finalMem finalFuel →
      sym'.effects = sym.effects ++ remEffs.take (sym'.effects.length - sym.effects.length) →
      remEffs' = remEffs.drop (sym'.effects.length - sym.effects.length) →
      ∃ (steps : Nat) (st' : MachineState) (effs' : List UInt64) (curMem' : List UInt8) (curFuel' : Nat),
        runStepsUnified steps st = .ok st' ∧
        (∀ k, k < steps → ∀ s, runStepsUnified k st = .ok s →
          ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
        (∀ k, k ≤ steps → ∀ s, runStepsUnified k st = .ok s →
          CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
          MemEqOutside2 s.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
        st'.pc = ctx.basePc + UInt64.ofNat ((cur + fuel) * 4) ∧
        st'.sp = initSp ∧
        ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧
        SymMachRel nodes' ⟨params, effs', ctx.memBase⟩ fplan initSp sym' st' ∧
        effs'.length = sym'.effects.length ∧
        curMem'.length = ctx.m.memSize ∧
        CodeLoaded st'.mem ctx.basePc ctx.codeBytes ∧
        LinearMemLoaded st'.mem ctx.memBase curMem' ∧
        MemEqOutside2 st'.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
        ExecA64MachEffects fw peakBound ctx.m nodesEnd params ctx.memBase remEffs'
          effs' curMem' curFuel' effsEnd finalMem finalFuel ∧
        (∀ r, r ≠ regFp → r ≠ regLr →
          (isCalleeSavedRegA64 r = true → fplan.savedRegs.contains r = false → readRegZr st' r = readRegZr st r)) ∧
        readRegZr st' regFp = readRegZr st regFp
  | 0, cur, nodes, nodes', sym, sym', st, _, hWf, _, hRel, hEffLen, hCurMemLen, hPc, hCode, hLin, hRng, hExec, _, hRem' => by
      simp [symExecRangeAux] at hRng; obtain ⟨rfl, rfl⟩ := hRng
      exact ⟨0, st, effs, curMem, curFuel, rfl,
        fun _ hk => by omega,
        fun k hk s hr => by
          have hk0 : k = 0 := by omega
          subst hk0; simp [runStepsUnified] at hr; subst hr; exact ⟨hCode, memEqOutside2_refl _ _ _ _ _⟩,
        by simpa using hPc, hRel.spEq, ArenaExtends.refl _, hWf, hRel, hEffLen, hCurMemLen,
        hCode, hLin, memEqOutside2_refl _ _ _ _ _, by simp only [Nat.sub_self, List.drop_zero] at hRem'; exact hRem' ▸ hExec,
        fun _ _ _ _ _ => rfl, rfl⟩
  | fuel + 1, cur, nodes, nodes', sym, sym', st, hFuelLe, hWf, hExtEnd, hRel, hEffLen, hCurMemLen, hPc, hCode, hLin, hRng, hExec, hPrefix, hRem' => by
      simp only [symExecRangeAux] at hRng
      cases hIns : ctx.prog[cur]? with
      | none => simp [hIns] at hRng
      | some ins =>
          simp only [hIns] at hRng
          cases hStep : symStepInstr nodes ctx.m ctx.plan fplan ctx.prog.length cur ins true false sym with
          | none => simp [hStep] at hRng
          | some p =>
              simp only [hStep] at hRng
              obtain ⟨e1, he1, _⟩ := symStepInstr_effects_ext hStep
              obtain ⟨e2, he2⟩ := symExecRangeAux_effects_ext hRng
              have hTotEff : sym'.effects = sym.effects ++ (e1 ++ e2) := by rw [he2, he1, List.append_assoc]
              have hLenTot : sym'.effects.length - sym.effects.length = e1.length + e2.length := by
                rw [hTotEff]; simp
              have hPrefTot : e1 ++ e2 = remEffs.take (e1.length + e2.length) := by
                rw [hLenTot] at hPrefix; rw [hTotEff] at hPrefix; exact List.append_cancel_left hPrefix
              have hPref1 : p.2.effects = sym.effects ++ remEffs.take (p.2.effects.length - sym.effects.length) := by
                have hd1 : p.2.effects.length - sym.effects.length = e1.length := by rw [he1]; simp
                have hlenE1 : e1.length ≤ remEffs.length := by
                  have hl := congrArg List.length hPrefTot
                  simp only [List.length_append, List.length_take] at hl; omega
                have ht : e1 = remEffs.take e1.length := by
                  have := congrArg (List.take e1.length) hPrefTot
                  rw [List.take_left, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)] at this
                  exact this
                rw [hd1, he1, ht, List.length_take, Nat.min_eq_left hlenE1]
              let rem1 := remEffs.drop (p.2.effects.length - sym.effects.length)
              have hPref2 : sym'.effects = p.2.effects ++ rem1.take (sym'.effects.length - p.2.effects.length) := by
                have hd1 : p.2.effects.length - sym.effects.length = e1.length := by rw [he1]; simp
                have hd2 : sym'.effects.length - p.2.effects.length = e2.length := by rw [he2]; simp
                have hlenE2 : e2.length ≤ (remEffs.drop e1.length).length := by
                  have hl := congrArg List.length hPrefTot
                  simp only [List.length_append, List.length_take, List.length_drop] at hl ⊢; omega
                rw [hd2, he2]; dsimp only [rem1]; rw [hd1]
                have hdp := congrArg (List.drop e1.length) hPrefTot
                rw [List.drop_left, List.drop_take] at hdp
                have hsub : e1.length + e2.length - e1.length = e2.length := by omega
                rw [hsub] at hdp
                rw [hdp, List.length_take, Nat.min_eq_left hlenE2]
              have hRem2 : remEffs' = rem1.drop (sym'.effects.length - p.2.effects.length) := by
                have hd1 : p.2.effects.length - sym.effects.length = e1.length := by rw [he1]; simp
                have hd2 : sym'.effects.length - p.2.effects.length = e2.length := by rw [he2]; simp
                dsimp only [rem1]; rw [hd1, hd2, List.drop_drop, ← hLenTot, hRem']
              obtain ⟨s1, st1, effs1, mem1, fuel1, _, hFuel1, hRun1, hPcIn1, hInv1, hPc1, hSp1,
                hAe1, hWf1, hRel1, hEffLen1, hMemLen1, hCode1, hLin1, hEq1, hExec1, hCs1, hFp1⟩ :=
                symStepInstr_sound_eff hWf hExtEnd hRel hEffLen hCurMemLen hIns hPc hCode hLin
                  hSpAlign hStackLo hStackHi hStackBound hBudgetLe hBudgetLo hCodeStack hMemStack
                  hCallPeak hFuelLe hCallee hStep hExec hPref1 rfl
              obtain ⟨s2, st2, effs2, mem2, fuel2, hRun2, hPcIn2, hInv2, hPc2, hSp2,
                hAe2, hWf2, hRel2, hEffLen2, hMemLen2, hCode2, hLin2, hEq2, hExec2, hCs2, hFp2⟩ :=
                symExecRangeAux_sound_eff hSpAlign hStackLo hStackHi hStackBound hBudgetLe hBudgetLo
                  hCodeStack hMemStack hCallPeak hCallee (Nat.le_trans hFuel1 hFuelLe) hWf1 (hExtEnd.trans hAe1) hRel1 hEffLen1
                  hMemLen1 hPc1 hCode1 hLin1 hRng hExec1 hPref2 hRem2
              refine ⟨s1 + s2, st2, effs2, mem2, fuel2,
                by rw [runStepsUnified_add s1 s2 st st1 hRun1]; exact hRun2,
                fun k hk s hr => by
                  by_cases hlt1 : k < s1
                  · exact hPcIn1 k hlt1 s hr
                  · have hsub := runStepsUnified_add s1 (k - s1) st st1 hRun1
                    rw [show s1 + (k - s1) = k by omega] at hsub
                    rw [hsub] at hr; exact hPcIn2 (k - s1) (by omega) s hr,
                fun k hk s hr => by
                  by_cases hle1 : k ≤ s1
                  · exact hInv1 k hle1 s hr
                  · have hsub := runStepsUnified_add s1 (k - s1) st st1 hRun1
                    rw [show s1 + (k - s1) = k by omega] at hsub
                    rw [hsub] at hr
                    obtain ⟨hck, heqk⟩ := hInv2 (k - s1) (by omega) s hr
                    exact ⟨hck, memEqOutside2_trans heqk hEq1⟩,
                by rwa [show cur + 1 + fuel = cur + (fuel + 1) by omega] at hPc2,
                hSp2, hAe1.trans hAe2, hWf2, hRel2, hEffLen2, hMemLen2, hCode2, hLin2,
                memEqOutside2_trans hEq2 hEq1, hExec2,
                fun r hfp hlr hcs hnc => (hCs2 r hfp hlr hcs hnc).trans (hCs1 r hfp hlr hcs hnc),
                hFp2.trans hFp1⟩

private theorem symExecRange_sound_eff
    {ctx : ProgCtx64} {fplan : AArch64FuncPlan} {fw : Nat → Nat} {peakBound maxFuel : Nat}
    {params effs effsEnd : List UInt64} {curMem finalMem : List UInt8}
    {curFuel finalFuel : Nat} {remEffs remEffs' : List A64MachEffect}
    {initSp : UInt64} {stackLo stackHi stackBudget : Nat}
    {start endIdx : Nat} {nodesEnd nodes nodes' : List Sym64}
    {sym sym' : SymMachState} {st : MachineState}
    (hRange : start ≤ endIdx)
    (hSpAlign : initSp.toNat % 16 = 0)
    (hStackLo : stackLo ≤ initSp.toNat)
    (hStackHi : initSp.toNat + fplan.spillSlots * 8 ≤ stackHi)
    (hStackBound : stackHi ≤ 2 ^ 64)
    (hBudgetLe : stackBudget ≤ initSp.toNat)
    (hBudgetLo : stackLo ≤ initSp.toNat - stackBudget)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length) stackLo stackHi)
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) stackLo stackHi)
    (hCallPeak : peakBound ≤ stackBudget)
    (hFuelLe : curFuel ≤ maxFuel)
    (hCallee : CalleeContract64 ctx fw peakBound maxFuel)
    (hWf : Sym64Wf nodes)
    (hExtEnd : ArenaExtends nodesEnd nodes)
    (hRel : SymMachRel nodes ⟨params, effs, ctx.memBase⟩ fplan initSp sym st)
    (hEffLen : effs.length = sym.effects.length)
    (hCurMemLen : curMem.length = ctx.m.memSize)
    (hPc : st.pc = ctx.basePc + UInt64.ofNat (start * 4))
    (hCode : CodeLoaded st.mem ctx.basePc ctx.codeBytes)
    (hLin : LinearMemLoaded st.mem ctx.memBase curMem)
    (hRng : symExecRange nodes ctx.m ctx.plan fplan ctx.prog start endIdx true false sym = some (nodes', sym'))
    (hExec : ExecA64MachEffects fw peakBound ctx.m nodesEnd params ctx.memBase remEffs
      effs curMem curFuel effsEnd finalMem finalFuel)
    (hPrefix : sym'.effects = sym.effects ++ remEffs.take (sym'.effects.length - sym.effects.length))
    (hRem' : remEffs' = remEffs.drop (sym'.effects.length - sym.effects.length)) :
    ∃ (steps : Nat) (st' : MachineState) (effs' : List UInt64) (curMem' : List UInt8) (curFuel' : Nat),
      runStepsUnified steps st = .ok st' ∧
      (∀ k, k < steps → ∀ s, runStepsUnified k st = .ok s →
        ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
      (∀ k, k ≤ steps → ∀ s, runStepsUnified k st = .ok s →
        CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
        MemEqOutside2 s.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
      st'.pc = ctx.basePc + UInt64.ofNat (endIdx * 4) ∧
      st'.sp = initSp ∧
      ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧
      SymMachRel nodes' ⟨params, effs', ctx.memBase⟩ fplan initSp sym' st' ∧
      effs'.length = sym'.effects.length ∧
      curMem'.length = ctx.m.memSize ∧
      CodeLoaded st'.mem ctx.basePc ctx.codeBytes ∧
      LinearMemLoaded st'.mem ctx.memBase curMem' ∧
      MemEqOutside2 st'.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
      ExecA64MachEffects fw peakBound ctx.m nodesEnd params ctx.memBase remEffs'
        effs' curMem' curFuel' effsEnd finalMem finalFuel ∧
      (∀ r, r ≠ regFp → r ≠ regLr →
        (isCalleeSavedRegA64 r = true → fplan.savedRegs.contains r = false → readRegZr st' r = readRegZr st r)) ∧
      readRegZr st' regFp = readRegZr st regFp := by
  unfold symExecRange at hRng
  obtain ⟨s, st', e', m', f', hr, hpci, hinvi, hpc, hsp, hae, hwf, hrel, hel, hml, hc, hl, heq, hex, hcs, hfp⟩ :=
    symExecRangeAux_sound_eff hSpAlign hStackLo hStackHi hStackBound hBudgetLe hBudgetLo
      hCodeStack hMemStack hCallPeak hCallee hFuelLe hWf hExtEnd hRel hEffLen hCurMemLen hPc hCode hLin hRng hExec hPrefix hRem'
  exact ⟨s, st', e', m', f', hr, hpci, hinvi, by rwa [show start + (endIdx - start) = endIdx by omega] at hpc,
    hsp, hae, hwf, hrel, hel, hml, hc, hl, heq, hex, hcs, hfp⟩

/-- Helper: execute a single trapping `bl` call via `CalleeContractTrap64`. -/
private theorem symStepCall_sound_trap
    {ctx : ProgCtx64} {fplan : AArch64FuncPlan} {fw : Nat → Nat} {peakBound maxFuel : Nat}
    {params effs : List UInt64} {curMem : List UInt8} {fuel' : Nat}
    {callee : Nat} {argSyms : List Nat} {argVals : List UInt64} {restEffs : List A64MachEffect}
    {initSp : UInt64} {stackLo stackHi stackBudget : Nat}
    {idx : Nat} {imm26 : UInt32} {nodesEnd nodes nodes' : List Sym64}
    {sym sym' : SymMachState} {st : MachineState}
    (hWf : Sym64Wf nodes)
    (hExtEnd : ArenaExtends nodesEnd nodes)
    (hRel : SymMachRel nodes ⟨params, effs, ctx.memBase⟩ fplan initSp sym st)
    (hCurMemLen : curMem.length = ctx.m.memSize)
    (hIns : ctx.prog[idx]? = some (.bl imm26))
    (hPc : st.pc = ctx.basePc + UInt64.ofNat (idx * 4))
    (hCode : CodeLoaded st.mem ctx.basePc ctx.codeBytes)
    (hLin : LinearMemLoaded st.mem ctx.memBase curMem)
    (hSpAlign : initSp.toNat % 16 = 0)
    (_hStackLo : stackLo ≤ initSp.toNat)
    (hStackHi : initSp.toNat + fplan.spillSlots * 8 ≤ stackHi)
    (hBudgetLe : stackBudget ≤ initSp.toNat)
    (hBudgetLo : stackLo ≤ initSp.toNat - stackBudget)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length) stackLo stackHi)
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) stackLo stackHi)
    (hCallPeak : peakBound ≤ stackBudget)
    (hFuelLt : fuel' < maxFuel)
    (hCalleeTrap : CalleeContractTrap64 ctx maxFuel)
    (hFwEq : fw = planFrameWeightA64 ctx.plan)
    (hStep : symStepCall nodes ctx.m ctx.plan ctx.prog.length idx imm26 true sym = some (nodes', sym'))
    (hArgs : ∀ i (hi : i < argSyms.length), ∃ v,
      evalSym64 ⟨params, effs, ctx.memBase⟩ nodesEnd argSyms[i] = some v ∧ argVals[i]? = some v)
    (hLen : argVals.length = argSyms.length)
    (hCalleeInfo : ∃ cf cb0 cenv,
      ctx.m.functions[callee]? = some cf ∧ cf.blocks[0]? = some cb0 ∧
      bindParams cf.valueTypes.length cf.valueTypes cb0.params argVals = .ok cenv ∧
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy),
        cb0.params[j]? = some p → argVals[j]? = some v → cf.valueTypes[p]? = some ty → maskVal ty v = v) ∧
      evalV2Core ctx.m fuel' curMem (.block callee 0 cenv) = .error .trapped ∧
      fw callee + evalV2CorePeak fw ctx.m fuel' curMem (.block callee 0 cenv) ≤ peakBound)
    (hEffHead : sym'.effects = sym.effects ++ [.call callee argSyms]) :
    ∃ (steps : Nat) (trapPc : UInt64) (stFinal : MachineState),
      trapPc.toNat % 4 = 0 ∧
      ctx.basePc.toNat ≤ trapPc.toNat ∧
      trapPc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length ∧
      runStepsUnified steps st = .ok stFinal ∧
      (∀ k, k ≤ steps → ∀ s, runStepsUnified k st = .ok s →
        CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
        MemEqOutside2 s.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
      stFinal.pc = trapPc ∧
      CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
      MemEqOutside2 stFinal.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
      readWordLE stFinal.mem trapPc = some 0x14000000 ∧
      decodeA64Word 0x14000000 = some (.b 0) ∧
      stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 } := by
  have _ := restEffs
  have hlt : idx < ctx.prog.length := (List.getElem?_eq_some_iff.mp hIns).1
  have hstepU : stepUnified st = stepInstr st (.bl imm26) := ctx.stepUnified_at hCode hPc hIns
  have hnextPc := stepUnified_nextPc (ctx := ctx) hlt
  have hlen4 : ctx.prog.length * 4 = ctx.codeBytes.length := ctx.prog_len_mul4
  obtain ⟨cf, cb0, cenv, hcf, hcb0, hbp, hargMk, hevC, hpkC⟩ := hCalleeInfo
  unfold symStepCall at hStep
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
  split at hStep; · cases hStep
  rename_i hbounds
  have htgtLt : (UInt64.ofNat idx + sext26 imm26).toNat < ctx.prog.length :=
    Nat.lt_of_not_ge hbounds
  cases hfc : findCalleeByEntry ctx.plan.funcs (UInt64.ofNat idx + sext26 imm26).toNat with
  | none => simp only [hfc] at hStep; cases hStep
  | some cidx =>
      simp only [hfc] at hStep
      obtain ⟨cfp, hcfp, hentry⟩ := findCalleeByEntry_spec hfc
      cases hmf : ctx.m.functions[cidx]? with
      | none => simp only [hmf] at hStep; cases hStep
      | some cf' =>
          simp only [hmf] at hStep
          cases hcb' : cf'.blocks[0]? with
          | none => simp only [hcb'] at hStep; cases hStep
          | some cb0' =>
              simp only [hcb'] at hStep
              have hStart : ∃ pInfo,
                  (if ctx.m.memSize > 0 then
                    match readSymReg nodes sym regX0 with
                    | some (n1, id) =>
                        match n1[id]? with
                        | some .memBase => if cb0'.params.length ≤ 7 then some (n1, regX1) else none
                        | _ => none
                    | none => none
                  else if cb0'.params.length ≤ 8 then some (nodes, regX0) else none) = some pInfo := by
                cases hstInfo : (if ctx.m.memSize > 0 then
                    match readSymReg nodes sym regX0 with
                    | some (n1, id) =>
                        match n1[id]? with
                        | some .memBase => if cb0'.params.length ≤ 7 then some (n1, regX1) else none
                        | _ => none
                    | none => none
                  else if cb0'.params.length ≤ 8 then some (nodes, regX0) else none) with
                | some pInfo => exact ⟨pInfo, rfl⟩
                | none =>
                    exfalso
                    by_cases hmem : ctx.m.memSize > 0
                    · simp only [hmem, ↓reduceIte] at hstInfo hStep
                      cases hrr : readSymReg nodes sym regX0 with
                      | none => simp [hrr] at hstInfo hStep
                      | some p0 =>
                          simp only [hrr] at hstInfo hStep
                          cases hnn : p0.1[p0.2]? with
                          | none => simp [hnn] at hstInfo hStep
                          | some nd =>
                              rw [hnn] at hstInfo hStep
                              cases nd with
                              | memBase =>
                                  by_cases h7 : cb0'.params.length ≤ 7
                                  · rw [ite_eq_left h7] at hstInfo; cases hstInfo
                                  · rw [ite_eq_right h7] at hStep; cases hStep
                              | _ => dsimp only at hstInfo hStep; cases hStep
                    · simp only [hmem, ↓reduceIte] at hstInfo hStep
                      by_cases hle8 : cb0'.params.length ≤ 8
                      · simp [hle8] at hstInfo
                      · simp [hle8] at hStep
              obtain ⟨pInfo, hstInfo⟩ := hStart
              have hmaxA : cb0'.params.length ≤ (if ctx.m.memSize > 0 then 7 else 8) := by
                by_cases hmem : ctx.m.memSize > 0
                · simp only [hmem, ↓reduceIte] at hstInfo ⊢
                  cases hr0 : readSymReg nodes sym regX0 with
                  | none => simp [hr0] at hstInfo
                  | some p0 =>
                      cases hnd : p0.1[p0.2]? with
                      | none => simp [hr0, hnd] at hstInfo
                      | some nd =>
                          cases nd <;> simp only [hr0, hnd] at hstInfo
                          any_goals cases hstInfo
                          split at hstInfo
                          · assumption
                          · cases hstInfo
                · simp only [hmem, ↓reduceIte] at hstInfo ⊢
                  split at hstInfo
                  · assumption
                  · cases hstInfo
              let startReg := if ctx.m.memSize > 0 then regX1 else regX0
              have hStartEq : pInfo.2 = startReg := by
                by_cases hmem : ctx.m.memSize > 0
                · simp only [startReg, hmem, ↓reduceIte] at hstInfo ⊢
                  cases hr0 : readSymReg nodes sym regX0 with
                  | none => simp [hr0] at hstInfo
                  | some p0 =>
                      cases hnd : p0.1[p0.2]? with
                      | none => simp [hr0, hnd] at hstInfo
                      | some nd =>
                          cases nd <;> simp only [hr0, hnd] at hstInfo
                          any_goals cases hstInfo
                          split at hstInfo
                          · exact (congrArg Prod.snd (Option.some.inj hstInfo)).symm
                          · cases hstInfo
                · simp only [startReg, hmem, ↓reduceIte] at hstInfo ⊢
                  split at hstInfo
                  · exact (congrArg Prod.snd (Option.some.inj hstInfo)).symm
                  · cases hstInfo
              have hCallData : ∃ n0 n1,
                  (if ctx.m.memSize > 0 then
                    match readSymReg nodes sym regX0 with
                    | some (n, s) => match n[s]? with | some .memBase => some n | _ => none
                    | none => none
                  else some nodes) = some n0 ∧
                  readAbiCallArgs n0 sym startReg cb0'.params.length = some (n1, argSyms) ∧
                  cidx = callee := by
                have hStep2 : ∃ n2, readAbiCallArgs pInfo.1 sym pInfo.2 cb0'.params.length = some (n2, argSyms) ∧
                    cidx = callee := by
                  by_cases hmem : ctx.m.memSize > 0
                  · simp only [hmem, ↓reduceIte] at hStep hstInfo
                    cases hr0 : readSymReg nodes sym regX0 with
                    | none => simp [hr0] at hstInfo
                    | some p0 =>
                        simp only [hr0] at hstInfo hStep
                        cases hnd : p0.1[p0.2]? with
                        | none => simp [hnd] at hstInfo
                        | some nd =>
                            cases nd <;> simp only [hnd] at hstInfo hStep
                            any_goals cases hstInfo
                            by_cases h7 : cb0'.params.length ≤ 7
                            · simp only [h7, ↓reduceIte, Option.some.injEq] at hstInfo hStep
                              cases hstInfo
                              cases ha : readAbiCallArgs p0.1 sym regX1 cb0'.params.length with
                              | none => simp [ha] at hStep
                              | some p1 =>
                                  simp only [ha, Option.some.injEq, Prod.mk.injEq] at hStep
                                  obtain ⟨_, rfl⟩ := hStep
                                  have hlast : (writeSymReg { sym with regs := clobberCallerSaved sym.regs, flags := none, effects := sym.effects ++ [.call cidx p1.2] }
                                      regX0 (intern64 p1.1 (.eff sym.effects.length)).2).effects = sym.effects ++ [.call cidx p1.2] := by
                                    unfold writeSymReg; split <;> rfl
                                  have hce := List.append_cancel_left (by simpa [writeSymReg] using hEffHead : sym.effects ++ [.call cidx p1.2] = sym.effects ++ [.call callee argSyms])
                                  simp only [List.cons.injEq, and_true, A64MachEffect.call.injEq] at hce
                                  exact ⟨p1.1, by rw [← hce.2], hce.1⟩
                            · simp [h7] at hstInfo
                  · simp only [hmem, ↓reduceIte] at hStep hstInfo
                    by_cases h8 : cb0'.params.length ≤ 8
                    · simp only [h8, ↓reduceIte, Option.some.injEq] at hstInfo hStep
                      cases hstInfo
                      cases ha : readAbiCallArgs nodes sym regX0 cb0'.params.length with
                      | none => simp [ha] at hStep
                      | some p1 =>
                          simp only [ha, Option.some.injEq, Prod.mk.injEq] at hStep
                          obtain ⟨_, rfl⟩ := hStep
                          have hlast : (writeSymReg { sym with regs := clobberCallerSaved sym.regs, flags := none, effects := sym.effects ++ [.call cidx p1.2] }
                              regX0 (intern64 p1.1 (.eff sym.effects.length)).2).effects = sym.effects ++ [.call cidx p1.2] := by
                            unfold writeSymReg; split <;> rfl
                          have hce := List.append_cancel_left (by simpa [writeSymReg] using hEffHead : sym.effects ++ [.call cidx p1.2] = sym.effects ++ [.call callee argSyms])
                          simp only [List.cons.injEq, and_true, A64MachEffect.call.injEq] at hce
                          exact ⟨p1.1, by rw [← hce.2], hce.1⟩
                    · simp [h8] at hstInfo
                obtain ⟨n2, ha2, hce⟩ := hStep2
                refine ⟨pInfo.1, n2, ?_, hStartEq ▸ ha2, hce⟩
                by_cases hmem : ctx.m.memSize > 0
                · simp only [hmem, ↓reduceIte] at hstInfo ⊢
                  cases hr0 : readSymReg nodes sym regX0 with
                  | none => simp [hr0] at hstInfo
                  | some p0 =>
                      simp only [hr0] at hstInfo ⊢
                      cases hnd : p0.1[p0.2]? with
                      | none => simp [hnd] at hstInfo
                      | some nd =>
                          cases nd <;> simp only [hnd] at hstInfo
                          any_goals cases hstInfo
                          split at hstInfo
                          · simp only [Option.some.injEq] at hstInfo ⊢
                            rw [← hstInfo]
                          · cases hstInfo
                · simp only [hmem, ↓reduceIte] at hstInfo ⊢
                  split at hstInfo
                  · simp only [Option.some.injEq] at hstInfo ⊢
                    rw [← hstInfo]
                  · cases hstInfo
              obtain ⟨n0, n1, hn0, hargsR, hce⟩ := hCallData
              subst hce
              rw [hcf] at hmf; cases Option.some.inj hmf
              rw [hcb0] at hcb'; cases Option.some.inj hcb'
              have hmbExt : ArenaExtends nodes n0 ∧ Sym64Wf n0 ∧ (ctx.m.memSize > 0 → readRegZr st regX0 = ctx.memBase) := by
                by_cases hmem : ctx.m.memSize > 0
                · simp only [hmem, ↓reduceIte] at hn0
                  cases hr0 : readSymReg nodes sym regX0 with
                  | none => simp [hr0] at hn0
                  | some p0 =>
                      simp only [hr0] at hn0
                      cases hnd : p0.1[p0.2]? with
                      | none => simp [hnd] at hn0
                      | some nd =>
                          cases nd <;> simp only [hnd] at hn0
                          any_goals cases hn0
                          obtain ⟨he0, hw0, v0, hv0, hr0v⟩ := readSymReg_sound hWf hRel hr0
                          have hmb : v0 = ctx.memBase := by
                            rw [evalSym64_memBase_eq _ hnd] at hv0; exact (Option.some.inj hv0).symm
                          exact ⟨he0, hw0, fun _ => by rw [hr0v, hmb]⟩
                · simp only [hmem, ↓reduceIte, Option.some.injEq] at hn0
                  subst hn0; exact ⟨ArenaExtends.refl _, hWf, fun h => absurd h hmem⟩
              have ⟨heA, _, hLenA, hallA⟩ := readAbiCallArgs_sound hmbExt.2.1 (symMachRel_ext hRel hmbExt.1) hargsR
              have hargVals : ∀ k v, argVals[k]? = some v → readRegZr st (startReg + k) = v := by
                intro k v hvk
                have hk : k < argSyms.length := by rw [← hLen]; exact lt_length_of_getElem?_some hvk
                obtain ⟨v2, hev2, hreg2⟩ := hallA k hk
                obtain ⟨v', hev', hv'⟩ := hArgs k hk
                rw [hvk] at hv'; cases Option.some.inj hv'
                have hevE := evalSym64_ext ⟨params, effs, ctx.memBase⟩ (hExtEnd.trans (hmbExt.1.trans heA)) hev'
                rw [hevE] at hev2; cases Option.some.inj hev2
                exact hreg2
              have hargLen : argVals.length = cb0.params.length := by rw [hLen, hLenA]
              let st1 : MachineState := { st with regs := writeRegZr st regLr (st.pc + 4), pc := st.pc + (sext26 imm26 <<< 2), steps := st.steps + 1 }
              have hblStep : stepUnified st = .ok st1 := by
                rw [hstepU]; unfold stepInstr
                have hblAl : (st.pc + (sext26 imm26 <<< 2)).toNat % 4 = 0 := by
                  rw [hPc, u64_shift2_pc_eq hlt (by have := ctx.hBaseBound; omega) (Nat.le_of_lt htgtLt),
                      u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]
                  have := ctx.hBaseAlign; omega
                simp only [beq_iff_eq, hblAl, ↓reduceIte, st1]
              have hPc1 : st1.pc = ctx.basePc + UInt64.ofNat (cfp.entryIdx * 4) := by
                dsimp only [st1]; rw [hPc, u64_shift2_pc_eq hlt (by have := ctx.hBaseBound; omega) (Nat.le_of_lt htgtLt), hentry]
              have hLr1Al : (readRegZr st1 regLr).toNat % 4 = 0 := by
                have hrw : readRegZr st1 regLr = st.pc + 4 := readRegZr_writeRegZr_self { st with pc := st.pc + (sext26 imm26 <<< 2), steps := st.steps + 1 } regLr (st.pc + 4) (by decide)
                have h4 := ctx.prog_len_mul4
                rw [hrw, hPc, hnextPc, UInt64.toNat_add, show (UInt64.ofNat ((idx + 1) * 4)).toNat = ((idx + 1) * 4) % 2 ^ 64 from rfl]
                have := ctx.hBaseAlign; omega
              have hX0_1 : ctx.m.memSize > 0 → readRegZr st1 regX0 = ctx.memBase := fun hm => by
                have hrw : readRegZr st1 regX0 = readRegZr st regX0 := readRegZr_writeRegZr_ne { st with pc := st.pc + (sext26 imm26 <<< 2), steps := st.steps + 1 } regLr regX0 (st.pc + 4) (by decide)
                rw [hrw]; exact hmbExt.2.2 hm
              have hArgs1 : ∀ k v, argVals[k]? = some v → readRegZr st1 (startReg + k) = v := fun k v hv => by
                have hk : k < cb0.params.length := by rw [← hargLen]; exact lt_length_of_getElem?_some hv
                have hrw : readRegZr st1 (startReg + k) = readRegZr st (startReg + k) :=
                  readRegZr_writeRegZr_ne { st with pc := st.pc + (sext26 imm26 <<< 2), steps := st.steps + 1 } regLr (startReg + k) (st.pc + 4) (by
                    dsimp only [startReg]
                    by_cases hm : ctx.m.memSize > 0
                    · simp only [hm, ↓reduceIte] at hmaxA ⊢
                      have hk7 : k < 7 := Nat.lt_of_lt_of_le hk hmaxA
                      exact Nat.ne_of_lt (Nat.lt_trans (Nat.add_lt_add_left hk7 1) (by decide : 7 + 1 < 30))
                    · simp only [hm, ↓reduceIte] at hmaxA ⊢
                      have hk8 : k < 8 := Nat.lt_of_lt_of_le hk hmaxA
                      exact Nat.ne_of_lt (Nat.lt_trans (Nat.add_lt_add_left hk8 0) (by decide : 8 + 0 < 30)))
                rw [hrw]; exact hargVals k v hv
              have hSp1 : st1.sp = initSp := hRel.spEq
              obtain ⟨cSteps, trapPc, stFinal, hTAl, hTLo, hTHi, hCRun, hCInv, hTPc, hCCode, hCEq, hTW, hTDec, hTStep⟩ :=
                hCalleeTrap hFuelLt hcf hcfp hcb0 hbp hargMk hCurMemLen hevC (by rw [hSp1]; exact hBudgetLe)
                  (by rw [← hFwEq]; exact Nat.le_trans hpkC hCallPeak)
                  (by rw [hSp1]; exact hSpAlign) hLr1Al
                  (memDisjoint64_sub_right hCodeStack (by rw [hSp1]; exact hBudgetLo) (by rw [hSp1]; omega))
                  (memDisjoint64_sub_right hMemStack (by rw [hSp1]; exact hBudgetLo) (by rw [hSp1]; omega))
                  hCode hLin hPc1 hX0_1 hArgs1 hargLen
              refine ⟨1 + cSteps, trapPc, stFinal, hTAl, hTLo, hTHi,
                by rw [runStepsUnified_add 1 cSteps st st1 (by simp [runStepsUnified, hblStep])]; exact hCRun,
                fun k hk s hr => by
                  cases k with
                  | zero => simp [runStepsUnified] at hr; subst hr; exact ⟨hCode, memEqOutside2_refl _ _ _ _ _⟩
                  | succ j =>
                      simp only [runStepsUnified, hblStep] at hr
                      obtain ⟨hcj, heqj⟩ := hCInv j (by omega) s hr
                      exact ⟨hcj, memEqOutside2_mono heqj (by rw [hSp1]; exact hBudgetLo) (by rw [hSp1]; omega)
                        (Nat.le_refl _) (Nat.le_refl _)⟩,
                hTPc, hCCode,
                memEqOutside2_mono hCEq (by rw [hSp1]; exact hBudgetLo) (by rw [hSp1]; omega)
                  (Nat.le_refl _) (Nat.le_refl _),
                hTW, hTDec, hTStep⟩

private theorem symExecRangeAux_sound_eff_trap
    {ctx : ProgCtx64} {fplan : AArch64FuncPlan} {fw : Nat → Nat} {peakBound maxFuel : Nat}
    {params effs : List UInt64} {curMem : List UInt8} {curFuel : Nat}
    {remEffs : List A64MachEffect} {initSp : UInt64} {stackLo stackHi stackBudget : Nat}
    {nodesEnd : List Sym64}
    (hSpAlign : initSp.toNat % 16 = 0)
    (hStackLo : stackLo ≤ initSp.toNat)
    (hStackHi : initSp.toNat + fplan.spillSlots * 8 ≤ stackHi)
    (hStackBound : stackHi ≤ 2 ^ 64)
    (hBudgetLe : stackBudget ≤ initSp.toNat)
    (hBudgetLo : stackLo ≤ initSp.toNat - stackBudget)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length) stackLo stackHi)
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) stackLo stackHi)
    (hCallPeak : peakBound ≤ stackBudget)
    (hCalleeOk : CalleeContract64 ctx fw peakBound maxFuel)
    (hCalleeTrap : CalleeContractTrap64 ctx maxFuel)
    (hFwEq : fw = planFrameWeightA64 ctx.plan) :
    ∀ {fuel cur : Nat} {nodes nodes' : List Sym64} {sym sym' : SymMachState} {st : MachineState},
      curFuel ≤ maxFuel →
      Sym64Wf nodes →
      ArenaExtends nodesEnd nodes →
      SymMachRel nodes ⟨params, effs, ctx.memBase⟩ fplan initSp sym st →
      effs.length = sym.effects.length →
      curMem.length = ctx.m.memSize →
      st.pc = ctx.basePc + UInt64.ofNat (cur * 4) →
      CodeLoaded st.mem ctx.basePc ctx.codeBytes →
      LinearMemLoaded st.mem ctx.memBase curMem →
      symExecRangeAux ctx.m ctx.plan fplan ctx.prog true false fuel cur nodes sym = some (nodes', sym') →
      ExecA64MachEffectsTrap fw peakBound ctx.m nodesEnd params ctx.memBase remEffs effs curMem curFuel →
      sym'.effects = sym.effects ++ remEffs →
      ∃ (steps : Nat) (trapPc : UInt64) (stFinal : MachineState),
        trapPc.toNat % 4 = 0 ∧
        ctx.basePc.toNat ≤ trapPc.toNat ∧
        trapPc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length ∧
        runStepsUnified steps st = .ok stFinal ∧
        (∀ k, k ≤ steps → ∀ s, runStepsUnified k st = .ok s →
          CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
          MemEqOutside2 s.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
        stFinal.pc = trapPc ∧
        CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
        MemEqOutside2 stFinal.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
        readWordLE stFinal.mem trapPc = some 0x14000000 ∧
        decodeA64Word 0x14000000 = some (.b 0) ∧
        stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 }
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRng, hTrap, hPrefix => by
      simp [symExecRangeAux] at hRng; obtain ⟨rfl, rfl⟩ := hRng
      have hnil : remEffs = [] := by
        simpa using hPrefix.symm
      subst hnil; cases hTrap
  | fuel + 1, cur, nodes, nodes', sym, sym', st, hFuelLe, hWf, hExtEnd, hRel, hEffLen, hCurMemLen, hPc, hCode, hLin, hRng, hTrap, hPrefix => by
      simp only [symExecRangeAux] at hRng
      cases hIns : ctx.prog[cur]? with
      | none => simp [hIns] at hRng
      | some ins =>
          simp only [hIns] at hRng
          cases hStep : symStepInstr nodes ctx.m ctx.plan fplan ctx.prog.length cur ins true false sym with
          | none => simp [hStep] at hRng
          | some p =>
              simp only [hStep] at hRng
              obtain ⟨e1, he1, he1le⟩ := symStepInstr_effects_ext hStep
              obtain ⟨e2, he2⟩ := symExecRangeAux_effects_ext hRng
              have hTotEff : sym'.effects = sym.effects ++ (e1 ++ e2) := by rw [he2, he1, List.append_assoc]
              have hEqEff : e1 ++ e2 = remEffs := List.append_cancel_left (hTotEff.symm.trans hPrefix)
              have hPref1 : p.2.effects = sym.effects ++ remEffs.take (p.2.effects.length - sym.effects.length) := by
                have hd1 : p.2.effects.length - sym.effects.length = e1.length := by rw [he1]; simp
                rw [hd1, he1, ← hEqEff, List.take_left]
              let rem1 := remEffs.drop (p.2.effects.length - sym.effects.length)
              have hPref2 : sym'.effects = p.2.effects ++ rem1 := by
                have hd1 : p.2.effects.length - sym.effects.length = e1.length := by rw [he1]; simp
                dsimp only [rem1]; rw [hd1, ← hEqEff, List.drop_left, he2]
              by_cases he1nil : e1.length = 0
              · have he1e : e1 = [] := List.eq_nil_of_length_eq_zero he1nil
                have hd1 : p.2.effects.length - sym.effects.length = 0 := by rw [he1, he1e]; simp
                have hNilExec : ExecA64MachEffects fw peakBound ctx.m nodesEnd params ctx.memBase [] effs curMem curFuel effs curMem curFuel :=
                  .nil effs curMem curFuel
                obtain ⟨s1, st1, effs1, mem1, fuel1, _, hFuel1, hRun1, _, hInv1, hPc1, hSp1,
                  hAe1, hWf1, hRel1, hEffLen1, hMemLen1, hCode1, hLin1, hEq1, hExec1, _, _⟩ :=
                  symStepInstr_sound_eff hWf hExtEnd hRel hEffLen hCurMemLen hIns hPc hCode hLin
                    hSpAlign hStackLo hStackHi hStackBound hBudgetLe hBudgetLo hCodeStack hMemStack
                    hCallPeak hFuelLe hCalleeOk hStep hNilExec
                    (by rw [hd1, he1, he1e]; simp) rfl
                rw [hd1] at hExec1; simp only [List.drop_zero] at hExec1; cases hExec1
                obtain ⟨s2, trapPc, stFinal, hTAl, hTLo, hTHi, hRun2, hInv2, hTPc, hCCode, hCEq, hTW, hTDec, hTStep⟩ :=
                  symExecRangeAux_sound_eff_trap hSpAlign hStackLo hStackHi hStackBound hBudgetLe hBudgetLo
                    hCodeStack hMemStack hCallPeak hCalleeOk hCalleeTrap hFwEq (Nat.le_trans hFuel1 hFuelLe) hWf1 (hExtEnd.trans hAe1)
                    hRel1 hEffLen1 hMemLen1 hPc1 hCode1 hLin1 hRng hTrap (by simpa [rem1, hd1] using hPref2)
                refine ⟨s1 + s2, trapPc, stFinal, hTAl, hTLo, hTHi,
                  by rw [runStepsUnified_add s1 s2 st st1 hRun1]; exact hRun2,
                  fun k hk s hr => by
                    by_cases hle1 : k ≤ s1
                    · exact hInv1 k hle1 s hr
                    · have hsub := runStepsUnified_add s1 (k - s1) st st1 hRun1
                      rw [show s1 + (k - s1) = k by omega] at hsub
                      rw [hsub] at hr
                      obtain ⟨hck, heqk⟩ := hInv2 (k - s1) (by omega) s hr
                      exact ⟨hck, memEqOutside2_trans heqk hEq1⟩,
                  hTPc, hCCode, memEqOutside2_trans hCEq hEq1, hTW, hTDec, hTStep⟩
              · have he1Eq : e1.length = 1 := by omega
                have hd1 : p.2.effects.length - sym.effects.length = 1 := by rw [he1, List.length_append, he1Eq]; omega
                cases hTrap with
                | callTrap hargs hlen hcallee =>
                    rename_i callee argSyms restEffs fuel' argVals
                    have hPrefCall : p.2.effects = sym.effects ++ [.call callee argSyms] := by
                      rw [hd1] at hPref1; simpa using hPref1
                    have hIsBl : ∃ imm26, ins = .bl imm26 := by
                      have hne : p.2.effects ≠ sym.effects := fun e => by rw [e] at hd1; simp at hd1
                      have hrrNo : ∀ {op rd rn rm},
                          symStepRR nodes fplan (ctx.m.memSize > 0) false op rd rn rm sym = some p → p.2.effects = sym.effects := fun hr => by
                        unfold symStepRR at hr
                        split at hr; · cases hr
                        split at hr; · cases hr
                        split at hr; · cases hr
                        simp only [Option.some.injEq] at hr; obtain ⟨_, rfl⟩ := hr
                        unfold writeSymReg; split <;> rfl
                      have hldNo : ∀ {w s d rt rn},
                          symStepMemLoad nodes fplan (ctx.m.memSize > 0) true false w s d rt rn sym = some p →
                          ∃ a b c d', p.2.effects = sym.effects ++ [.load64 a b c d'] := fun hl => by
                        unfold symStepMemLoad at hl
                        split at hl; · cases hl
                        split at hl; · cases hl
                        split at hl; · cases hl
                        simp only [Option.some.injEq] at hl; obtain ⟨_, rfl⟩ := hl
                        exact ⟨_, _, _, _, by unfold writeSymReg; split <;> rfl⟩
                      have hstNo : ∀ {w rt rn},
                          symStepMemStore nodes (ctx.m.memSize > 0) true w rt rn sym = some p →
                          ∃ a b c, p.2.effects = sym.effects ++ [.store64 a b c] := fun hs => by
                        unfold symStepMemStore at hs
                        split at hs; · cases hs
                        split at hs; · cases hs
                        split at hs; · cases hs
                        split at hs; · cases hs
                        simp only [Option.some.injEq] at hs; obtain ⟨_, rfl⟩ := hs
                        exact ⟨_, _, _, rfl⟩
                      cases ins with
                      | bl imm26 => exact ⟨imm26, rfl⟩
                      | orrReg _ _ _ _ | andReg _ _ _ _ | eorReg _ _ _ _ | addReg _ _ _ _ | subReg _ _ _ _
                      | lslv _ _ _ _ | lsrv _ _ _ _ | asrv _ _ _ _ =>
                          exact absurd (hrrNo hStep) hne
                      | addExtUxtw _ _ _ =>
                          dsimp only [symStepInstr] at hStep; split at hStep; · cases hStep
                          exact absurd (hrrNo hStep) hne
                      | movz _ _ _ _ =>
                          exfalso; apply hne; dsimp only [symStepInstr] at hStep
                          split at hStep; · cases hStep
                          split at hStep; · cases hStep
                          simp only [Option.some.injEq] at hStep; obtain ⟨_, rfl⟩ := hStep
                          unfold writeSymReg; split <;> rfl
                      | movk _ rd _ _ =>
                          exfalso; apply hne; dsimp only [symStepInstr] at hStep
                          split at hStep; · cases hStep
                          split at hStep; · cases hStep
                          cases h1 : readSymReg nodes sym rd with
                          | none => simp [h1] at hStep
                          | some p1 =>
                              simp only [h1] at hStep
                              cases h2 : isConstSym64 p1.1[p1.2]? with
                              | none => simp [h2] at hStep
                              | some _ =>
                                  simp only [h2, Option.some.injEq] at hStep; obtain ⟨_, rfl⟩ := hStep
                                  unfold writeSymReg; split <;> rfl
                      | subsReg _ _ rn rm =>
                          exfalso; apply hne; dsimp only [symStepInstr] at hStep
                          split at hStep; · cases hStep
                          cases h1 : readSymReg nodes sym rn with
                          | none => simp [h1] at hStep
                          | some p1 =>
                              simp only [h1] at hStep
                              cases h2 : readSymReg p1.1 sym rm with
                              | none => simp [h2] at hStep
                              | some p2 =>
                                  simp only [h2, Option.some.injEq] at hStep; obtain ⟨_, rfl⟩ := hStep
                                  rfl
                      | csinc _ _ _ _ cond =>
                          exfalso; apply hne; dsimp only [symStepInstr] at hStep
                          split at hStep; · cases hStep
                          split at hStep; · cases hStep
                          cases h1 : sym.flags with
                          | none => simp [h1] at hStep
                          | some cmp =>
                              simp only [h1] at hStep
                              cases h2 : condToCmpOp cmp.sf cond with
                              | none => simp [h2] at hStep
                              | some _ =>
                                  simp only [h2, Option.some.injEq] at hStep; obtain ⟨_, rfl⟩ := hStep
                                  unfold writeSymReg; split <;> rfl
                      | sbfm _ _ rn _ _ =>
                          exfalso; apply hne; dsimp only [symStepInstr] at hStep
                          split at hStep; · cases hStep
                          split at hStep; · cases hStep
                          cases h1 : readSymReg nodes sym rn with
                          | none => simp [h1] at hStep
                          | some p1 =>
                              simp only [h1, Option.some.injEq] at hStep; obtain ⟨_, rfl⟩ := hStep
                              unfold writeSymReg; split <;> rfl
                      | ldrb _ _ | ldrh _ _ | ldrW _ _ | ldrsbW _ _ | ldrshW _ _ | ldrsbX _ _ | ldrshX _ _ | ldrswX _ _ =>
                          obtain ⟨_, _, _, _, hEq⟩ := hldNo hStep
                          rw [hEq] at hPrefCall; cases List.append_cancel_left hPrefCall
                      | strb _ _ | strh _ _ | strW _ _ =>
                          obtain ⟨_, _, _, hEq⟩ := hstNo hStep
                          rw [hEq] at hPrefCall; cases List.append_cancel_left hPrefCall
                      | ldrXImm _ rn imm12 =>
                          exfalso; dsimp only [symStepInstr] at hStep
                          by_cases hsp : rn == regSp
                          · simp only [hsp, ↓reduceIte] at hStep
                            split at hStep; · cases hStep
                            cases h2 : sym.spills[imm12.toNat]? with
                            | none => simp [h2] at hStep
                            | some v =>
                                simp only [h2] at hStep
                                by_cases hno : v == noSym
                                · simp [hno] at hStep
                                · simp only [hno, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
                                  obtain ⟨_, rfl⟩ := hStep
                                  apply hne; unfold writeSymReg; split <;> rfl
                          · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hStep
                            split at hStep
                            · obtain ⟨_, _, _, _, hEq⟩ := hldNo hStep
                              rw [hEq] at hPrefCall; cases List.append_cancel_left hPrefCall
                            · cases hStep
                      | strXImm rt rn _ =>
                          exfalso; dsimp only [symStepInstr] at hStep
                          by_cases hsp : rn == regSp
                          · simp only [hsp, ↓reduceIte] at hStep
                            cases h1 : readSymReg nodes sym rt with
                            | none => simp [h1] at hStep
                            | some p1 =>
                                simp only [h1] at hStep
                                split at hStep
                                · simp only [Option.some.injEq] at hStep; obtain ⟨_, rfl⟩ := hStep
                                  apply hne; rfl
                                · cases hStep
                          · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hStep
                            split at hStep
                            · obtain ⟨_, _, _, hEq⟩ := hstNo hStep
                              rw [hEq] at hPrefCall; cases List.append_cancel_left hPrefCall
                            · cases hStep
                      | addImm _ _ _ _ | subImm _ _ _ _ | b _ | cbz _ _ _ | cbnz _ _ _ | ret =>
                          simp [symStepInstr] at hStep
                    obtain ⟨imm26, rfl⟩ := hIsBl
                    exact symStepCall_sound_trap (restEffs := restEffs) hWf hExtEnd hRel hCurMemLen hIns hPc hCode hLin
                      hSpAlign hStackLo hStackHi hBudgetLe hBudgetLo hCodeStack hMemStack
                      hCallPeak (by omega) hCalleeTrap hFwEq hStep hargs hlen hcallee hPrefCall
                | loadStep haddr hload hrest =>
                    rename_i width signed dst64 addrSym restEffs addr raw
                    let v := if signed then maskSf dst64 (sextToU64 width.asIntTy raw) else raw
                    have hOne : ExecA64MachEffects fw peakBound ctx.m nodesEnd params ctx.memBase
                        [.load64 width signed dst64 addrSym] effs curMem curFuel (effs ++ [v]) curMem curFuel :=
                      .load64 haddr hload (.nil _ _ _)
                    obtain ⟨s1, st1, effs1, mem1, fuel1, _, hFuel1, hRun1, _, hInv1, hPc1, hSp1,
                      hAe1, hWf1, hRel1, hEffLen1, hMemLen1, hCode1, hLin1, hEq1, hExec1, _, _⟩ :=
                      symStepInstr_sound_eff hWf hExtEnd hRel hEffLen hCurMemLen hIns hPc hCode hLin
                        hSpAlign hStackLo hStackHi hStackBound hBudgetLe hBudgetLo hCodeStack hMemStack
                        hCallPeak hFuelLe hCalleeOk hStep hOne
                        (by rw [hd1] at hPref1 ⊢; simpa using hPref1) (by rw [hd1])
                    cases hExec1
                    obtain ⟨s2, trapPc, stFinal, hTAl, hTLo, hTHi, hRun2, hInv2, hTPc, hCCode, hCEq, hTW, hTDec, hTStep⟩ :=
                      symExecRangeAux_sound_eff_trap hSpAlign hStackLo hStackHi hStackBound hBudgetLe hBudgetLo
                        hCodeStack hMemStack hCallPeak hCalleeOk hCalleeTrap hFwEq (Nat.le_trans hFuel1 hFuelLe) hWf1 (hExtEnd.trans hAe1)
                        hRel1 hEffLen1 hMemLen1 hPc1 hCode1 hLin1 hRng hrest (by simpa [rem1, hd1] using hPref2)
                    refine ⟨s1 + s2, trapPc, stFinal, hTAl, hTLo, hTHi,
                      by rw [runStepsUnified_add s1 s2 st st1 hRun1]; exact hRun2,
                      fun k hk s hr => by
                        by_cases hle1 : k ≤ s1
                        · exact hInv1 k hle1 s hr
                        · have hsub := runStepsUnified_add s1 (k - s1) st st1 hRun1
                          rw [show s1 + (k - s1) = k by omega] at hsub
                          rw [hsub] at hr
                          obtain ⟨hck, heqk⟩ := hInv2 (k - s1) (by omega) s hr
                          exact ⟨hck, memEqOutside2_trans heqk hEq1⟩,
                      hTPc, hCCode, memEqOutside2_trans hCEq hEq1, hTW, hTDec, hTStep⟩
                | storeStep haddr hval hstore hrest =>
                    rename_i width addrSym valSym restEffs mem' addr val
                    have hOne : ExecA64MachEffects fw peakBound ctx.m nodesEnd params ctx.memBase
                        [.store64 width addrSym valSym] effs curMem curFuel (effs ++ [0]) mem' curFuel :=
                      .store64 haddr hval hstore (.nil _ _ _)
                    obtain ⟨s1, st1, effs1, mem1, fuel1, _, hFuel1, hRun1, _, hInv1, hPc1, hSp1,
                      hAe1, hWf1, hRel1, hEffLen1, hMemLen1, hCode1, hLin1, hEq1, hExec1, _, _⟩ :=
                      symStepInstr_sound_eff hWf hExtEnd hRel hEffLen hCurMemLen hIns hPc hCode hLin
                        hSpAlign hStackLo hStackHi hStackBound hBudgetLe hBudgetLo hCodeStack hMemStack
                        hCallPeak hFuelLe hCalleeOk hStep hOne
                        (by rw [hd1] at hPref1 ⊢; simpa using hPref1) (by rw [hd1])
                    cases hExec1
                    obtain ⟨s2, trapPc, stFinal, hTAl, hTLo, hTHi, hRun2, hInv2, hTPc, hCCode, hCEq, hTW, hTDec, hTStep⟩ :=
                      symExecRangeAux_sound_eff_trap hSpAlign hStackLo hStackHi hStackBound hBudgetLe hBudgetLo
                        hCodeStack hMemStack hCallPeak hCalleeOk hCalleeTrap hFwEq (Nat.le_trans hFuel1 hFuelLe) hWf1 (hExtEnd.trans hAe1)
                        hRel1 hEffLen1 hMemLen1 hPc1 hCode1 hLin1 hRng hrest (by simpa [rem1, hd1] using hPref2)
                    refine ⟨s1 + s2, trapPc, stFinal, hTAl, hTLo, hTHi,
                      by rw [runStepsUnified_add s1 s2 st st1 hRun1]; exact hRun2,
                      fun k hk s hr => by
                        by_cases hle1 : k ≤ s1
                        · exact hInv1 k hle1 s hr
                        · have hsub := runStepsUnified_add s1 (k - s1) st st1 hRun1
                          rw [show s1 + (k - s1) = k by omega] at hsub
                          rw [hsub] at hr
                          obtain ⟨hck, heqk⟩ := hInv2 (k - s1) (by omega) s hr
                          exact ⟨hck, memEqOutside2_trans heqk hEq1⟩,
                      hTPc, hCCode, memEqOutside2_trans hCEq hEq1, hTW, hTDec, hTStep⟩
                | callStep hargs hlen hcallee hrest =>
                    rename_i callee argSyms restEffs mem2 fuel' remFuel argVals retVal
                    have hOne : ExecA64MachEffects fw peakBound ctx.m nodesEnd params ctx.memBase
                        [.call callee argSyms] effs curMem (fuel' + 1) (effs ++ [retVal]) mem2 (min remFuel fuel') :=
                      .call hargs hlen hcallee (.nil _ _ _)
                    obtain ⟨s1, st1, effs1, mem1, fuel1, _, hFuel1, hRun1, _, hInv1, hPc1, hSp1,
                      hAe1, hWf1, hRel1, hEffLen1, hMemLen1, hCode1, hLin1, hEq1, hExec1, _, _⟩ :=
                      symStepInstr_sound_eff hWf hExtEnd hRel hEffLen hCurMemLen hIns hPc hCode hLin
                        hSpAlign hStackLo hStackHi hStackBound hBudgetLe hBudgetLo hCodeStack hMemStack
                        hCallPeak hFuelLe hCalleeOk hStep hOne
                        (by rw [hd1] at hPref1 ⊢; simpa using hPref1) (by rw [hd1])
                    cases hExec1
                    obtain ⟨s2, trapPc, stFinal, hTAl, hTLo, hTHi, hRun2, hInv2, hTPc, hCCode, hCEq, hTW, hTDec, hTStep⟩ :=
                      symExecRangeAux_sound_eff_trap hSpAlign hStackLo hStackHi hStackBound hBudgetLe hBudgetLo
                        hCodeStack hMemStack hCallPeak hCalleeOk hCalleeTrap hFwEq (Nat.le_trans hFuel1 hFuelLe) hWf1 (hExtEnd.trans hAe1)
                        hRel1 hEffLen1 hMemLen1 hPc1 hCode1 hLin1 hRng hrest (by simpa [rem1, hd1] using hPref2)
                    refine ⟨s1 + s2, trapPc, stFinal, hTAl, hTLo, hTHi,
                      by rw [runStepsUnified_add s1 s2 st st1 hRun1]; exact hRun2,
                      fun k hk s hr => by
                        by_cases hle1 : k ≤ s1
                        · exact hInv1 k hle1 s hr
                        · have hsub := runStepsUnified_add s1 (k - s1) st st1 hRun1
                          rw [show s1 + (k - s1) = k by omega] at hsub
                          rw [hsub] at hr
                          obtain ⟨hck, heqk⟩ := hInv2 (k - s1) (by omega) s hr
                          exact ⟨hck, memEqOutside2_trans heqk hEq1⟩,
                      hTPc, hCCode, memEqOutside2_trans hCEq hEq1, hTW, hTDec, hTStep⟩

private theorem symExecRange_sound_eff_trap
    {ctx : ProgCtx64} {fplan : AArch64FuncPlan} {fw : Nat → Nat} {peakBound maxFuel : Nat}
    {params effs : List UInt64} {curMem : List UInt8} {curFuel : Nat}
    {remEffs : List A64MachEffect} {initSp : UInt64} {stackLo stackHi stackBudget : Nat}
    {start endIdx : Nat} {nodesEnd nodes nodes' : List Sym64}
    {sym sym' : SymMachState} {st : MachineState}
    (hSpAlign : initSp.toNat % 16 = 0)
    (hStackLo : stackLo ≤ initSp.toNat)
    (hStackHi : initSp.toNat + fplan.spillSlots * 8 ≤ stackHi)
    (hStackBound : stackHi ≤ 2 ^ 64)
    (hBudgetLe : stackBudget ≤ initSp.toNat)
    (hBudgetLo : stackLo ≤ initSp.toNat - stackBudget)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length) stackLo stackHi)
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) stackLo stackHi)
    (hCallPeak : peakBound ≤ stackBudget)
    (hFuelLe : curFuel ≤ maxFuel)
    (hCalleeOk : CalleeContract64 ctx fw peakBound maxFuel)
    (hCalleeTrap : CalleeContractTrap64 ctx maxFuel)
    (hFwEq : fw = planFrameWeightA64 ctx.plan)
    (hWf : Sym64Wf nodes)
    (hExtEnd : ArenaExtends nodesEnd nodes)
    (hRel : SymMachRel nodes ⟨params, effs, ctx.memBase⟩ fplan initSp sym st)
    (hEffLen : effs.length = sym.effects.length)
    (hCurMemLen : curMem.length = ctx.m.memSize)
    (hPc : st.pc = ctx.basePc + UInt64.ofNat (start * 4))
    (hCode : CodeLoaded st.mem ctx.basePc ctx.codeBytes)
    (hLin : LinearMemLoaded st.mem ctx.memBase curMem)
    (hRng : symExecRange nodes ctx.m ctx.plan fplan ctx.prog start endIdx true false sym = some (nodes', sym'))
    (hTrap : ExecA64MachEffectsTrap fw peakBound ctx.m nodesEnd params ctx.memBase remEffs effs curMem curFuel)
    (hPrefix : sym'.effects = sym.effects ++ remEffs) :
    ∃ (steps : Nat) (trapPc : UInt64) (stFinal : MachineState),
      trapPc.toNat % 4 = 0 ∧
      ctx.basePc.toNat ≤ trapPc.toNat ∧
      trapPc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length ∧
      runStepsUnified steps st = .ok stFinal ∧
      (∀ k, k ≤ steps → ∀ s, runStepsUnified k st = .ok s →
        CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
        MemEqOutside2 s.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
      stFinal.pc = trapPc ∧
      CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
      MemEqOutside2 stFinal.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
      readWordLE stFinal.mem trapPc = some 0x14000000 ∧
      decodeA64Word 0x14000000 = some (.b 0) ∧
      stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 } := by
  unfold symExecRange at hRng
  exact symExecRangeAux_sound_eff_trap hSpAlign hStackLo hStackHi hStackBound hBudgetLe hBudgetLo
    hCodeStack hMemStack hCallPeak hCalleeOk hCalleeTrap hFwEq hFuelLe hWf hExtEnd hRel hEffLen hCurMemLen
    hPc hCode hLin hRng hTrap hPrefix

/-! ## 4. Parameter Locations, Edge Slices, Prologue/Epilogue, and Block Simulation -/

private theorem decodeA64BytesAux_get_wf :
    ∀ {bytes : List UInt8} {prog : List A64Instr} {idx : Nat} {ins : A64Instr},
      decodeA64BytesAux bytes = some prog → prog[idx]? = some ins → wfA64Instr ins = true
  | b0 :: b1 :: b2 :: b3 :: rest, prog, idx, ins, hd, hg => by
      simp only [decodeA64BytesAux] at hd
      cases h1 : decodeA64Word (bytes4ToWordLE b0 b1 b2 b3) with
      | none => simp [h1] at hd
      | some i0 =>
          cases h2 : decodeA64BytesAux rest with
          | none => simp [h1, h2] at hd
          | some tl =>
              simp only [h1, h2, Option.some.injEq] at hd; subst hd
              cases idx with
              | zero => simp at hg; subst hg; exact decodeA64Word_some_wf h1
              | succ k => exact decodeA64BytesAux_get_wf h2 hg
  | [], _, _, _, hd, hg => by simp [decodeA64BytesAux] at hd; subst hd; simp at hg
  | [_], _, _, _, hd, _ => by simp [decodeA64BytesAux] at hd
  | [_, _], _, _, _, hd, _ => by simp [decodeA64BytesAux] at hd
  | [_, _, _], _, _, _, hd, _ => by simp [decodeA64BytesAux] at hd

private theorem decodeA64Bytes_get_wf {bytes : List UInt8} {prog : List A64Instr} {idx : Nat} {ins : A64Instr}
    (hd : decodeA64Bytes bytes = some prog) (hg : prog[idx]? = some ins) :
    wfA64Instr ins = true := by
  unfold decodeA64Bytes at hd
  split at hd; · cases hd
  exact decodeA64BytesAux_get_wf hd hg

private theorem instr_eq_of_encode_eq {ctx : ProgCtx64} {idx : Nat} {ins exp : A64Instr}
    (hIns : ctx.prog[idx]? = some ins)
    (hEnc : encodeA64Instr ins = encodeA64Instr exp)
    (hWf : wfA64Instr exp = true) : ins = exp := by
  have hw := decodeA64Bytes_get_wf ctx.hDecode hIns
  have h1 := decodeA64Word_encodeA64Instr ins hw
  have h2 := decodeA64Word_encodeA64Instr exp hWf
  rw [hEnc, h2] at h1
  exact (Option.some.inj h1).symm

private theorem validatePlanFuncsA64Aux_get {m : ModuleV2} {plan : AArch64Plan} {prog : List A64Instr} :
    ∀ {k start fi : Nat} {f : FunctionV2} {fplan : AArch64FuncPlan},
      validatePlanFuncsA64Aux m plan prog k start = true →
      start ≤ fi → fi < start + k →
      m.functions[fi]? = some f →
      plan.funcs[fi]? = some fplan →
      validateFuncPrologue m plan f fplan prog = true ∧
      validateFuncBlocksA64Aux m plan f fplan prog f.blocks.length 0 = true
  | 0, _, _, _, _, _, hlo, hhi, _, _ => by omega
  | k + 1, start, fi, f, fplan, h, hlo, hhi, hf, hfp => by
      simp only [validatePlanFuncsA64Aux] at h
      cases h1 : m.functions[start]? with
      | none => simp [h1] at h
      | some f0 =>
          cases h2 : plan.funcs[start]? with
          | none => simp [h1, h2] at h
          | some fp0 =>
              simp only [h1, h2, Bool.and_eq_true] at h
              by_cases he : fi = start
              · subst he
                rw [h1] at hf; cases Option.some.inj hf
                rw [h2] at hfp; cases Option.some.inj hfp
                exact h.1
              · exact validatePlanFuncsA64Aux_get h.2 (by omega) (by omega) hf hfp

private theorem validateFuncBlocksA64Aux_get {m : ModuleV2} {plan : AArch64Plan}
    {f : FunctionV2} {fplan : AArch64FuncPlan} {prog : List A64Instr} :
    ∀ {k start bi : Nat},
      validateFuncBlocksA64Aux m plan f fplan prog k start = true →
      start ≤ bi → bi < start + k →
      validateSingleAArch64Block m plan f fplan prog bi = true
  | 0, _, _, _, hlo, hhi => by omega
  | k + 1, start, bi, h, hlo, hhi => by
      simp only [validateFuncBlocksA64Aux, Bool.and_eq_true] at h
      by_cases he : bi = start
      · subst he; exact h.1
      · exact validateFuncBlocksA64Aux_get h.2 (by omega) (by omega)

private theorem checkSavedRegsValid_spec :
    ∀ {regs : List Reg}, checkSavedRegsValid regs = true →
      (∀ r ∈ regs, isCalleeSavedRegA64 r = true) ∧ regs.Nodup
  | [], _ => ⟨(fun _ hm => nomatch hm), List.nodup_nil⟩
  | r :: rest, h => by
      simp only [checkSavedRegsValid, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨hcs, hnot⟩, hrest⟩ := h
      obtain ⟨hall, hnd⟩ := checkSavedRegsValid_spec hrest
      refine ⟨fun x hm => ?_, List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩⟩
      · rcases List.mem_cons.mp hm with rfl | h'
        · exact hcs
        · exact hall x h'
      · have : rest.contains r = true := List.contains_iff_mem.mpr hmem
        rw [this] at hnot; cases hnot

private theorem isCalleeSavedRegA64_bounds {r : Reg} (h : isCalleeSavedRegA64 r = true) :
    19 ≤ r ∧ r ≤ 28 := by
  unfold isCalleeSavedRegA64 regX19 regX28 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2⟩

private theorem regInList_eq_contains (l : List Reg) (r : Reg) :
    regInList l r = l.contains r := rfl

private theorem validateFuncPrologue_extract {m : ModuleV2} {plan : AArch64Plan}
    {f : FunctionV2} {fplan : AArch64FuncPlan} {prog : List A64Instr}
    (h : validateFuncPrologue m plan f fplan prog = true) :
    16 ≤ fplan.frameBytes ∧ fplan.frameBytes ≤ 2048 ∧ fplan.frameBytes % 16 = 0 ∧
    checkSavedRegsValid fplan.savedRegs = true ∧
    (m.memSize > 0 → regInList fplan.savedRegs regX28 = true) ∧
    (fplan.spillSlots + fplan.savedRegs.length + 2) * 8 ≤ fplan.frameBytes ∧
    fplan.blocks.length = f.blocks.length ∧
    ∃ b0 bp0,
      f.blocks[0]? = some b0 ∧ fplan.blocks[0]? = some bp0 ∧
      b0.params.length < noSym ∧
      b0.params.length ≤ (if m.memSize > 0 then 7 else 8) ∧
      fplan.entryIdx + (3 + fplan.savedRegs.length) ≤ bp0.startIdx ∧
      bp0.startIdx ≤ prog.length ∧
      ∃ i0 i1 i2,
        prog[fplan.entryIdx]? = some i0 ∧
        prog[fplan.entryIdx + 1]? = some i1 ∧
        prog[fplan.entryIdx + 2]? = some i2 ∧
        encodeA64Instr i0 = encodeA64Instr (.subImm true regSp regSp (UInt16.ofNat fplan.frameBytes)) ∧
        encodeA64Instr i1 = encodeA64Instr (.strXImm regFp regSp (UInt16.ofNat ((fplan.frameBytes - 16) / 8))) ∧
        encodeA64Instr i2 = encodeA64Instr (.strXImm regLr regSp (UInt16.ofNat ((fplan.frameBytes - 8) / 8))) ∧
        checkPrologueSaves prog fplan.savedRegs fplan.frameBytes (fplan.entryIdx + 3) = true ∧
        let (n0, mbId) := intern64 [] .memBase
        let regs0 := (List.replicate 32 noSym).set regX0 (if m.memSize > 0 then mbId else noSym)
        let startReg := if m.memSize > 0 then regX1 else regX0
        let (n1, regs1, expectedSyms) := initEntryParamsAux startReg n0 0 b0.params.length regs0 []
        let st0 : SymMachState := { regs := regs1, spills := List.replicate fplan.spillSlots noSym, effects := [], flags := none }
        ∃ n2 st1,
          symExecRange n1 m plan fplan prog (fplan.entryIdx + (3 + fplan.savedRegs.length)) bp0.startIdx false true st0 = some (n2, st1) ∧
          (m.memSize > 0 → st1.regs[regX28]? = some mbId) ∧
          n2.length < noSym ∧
          checkLocsMatchSyms st1 bp0.paramLocs expectedSyms = true := by
  unfold validateFuncPrologue at h
  by_cases hfb : (decide (fplan.frameBytes < 16) || decide (fplan.frameBytes > 2048) || fplan.frameBytes % 16 != 0) = true
  · simp only [hfb, ↓reduceIte] at h; cases h
  simp only [hfb, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hsr : (!checkSavedRegsValid fplan.savedRegs) = true
  · simp only [hsr, ↓reduceIte] at h; cases h
  simp only [hsr, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hx28 : (decide (m.memSize > 0) && !regInList fplan.savedRegs regX28) = true
  · simp only [hx28, ↓reduceIte] at h; cases h
  simp only [hx28, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hsp : (fplan.spillSlots + fplan.savedRegs.length + 2) * 8 > fplan.frameBytes
  · simp [hsp] at h
  simp [hsp] at h
  have hblen' : fplan.blocks.length = f.blocks.length := by
    by_cases hblen : fplan.blocks.length = f.blocks.length
    · exact hblen
    · simp [hblen] at h
  simp [hblen'] at h
  have hfb1 : 16 ≤ fplan.frameBytes ∧ fplan.frameBytes ≤ 2048 ∧ fplan.frameBytes % 16 = 0 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Nat.not_lt, Classical.not_not] at hfb
    exact ⟨hfb.1.1, hfb.1.2, hfb.2⟩
  have hsr' : checkSavedRegsValid fplan.savedRegs = true := by
    cases h' : checkSavedRegsValid fplan.savedRegs <;> simp [h'] at hsr ⊢
  have hx28' : m.memSize > 0 → regInList fplan.savedRegs regX28 = true := fun hm => by
    have : ¬(decide (m.memSize > 0) = true ∧ (!regInList fplan.savedRegs regX28) = true) := fun hc =>
      hx28 (by simp [hc.1, hc.2])
    cases hr : regInList fplan.savedRegs regX28
    · exact absurd ⟨decide_eq_true hm, by simp [hr]⟩ this
    · rfl
  have hsp' : (fplan.spillSlots + fplan.savedRegs.length + 2) * 8 ≤ fplan.frameBytes := by
    simp only [Nat.not_lt] at hsp; exact hsp
  have hblen_eq : fplan.blocks.length = f.blocks.length := hblen'
  refine ⟨hfb1.1, hfb1.2.1, hfb1.2.2, hsr', hx28', hsp', hblen', ?_⟩
  cases hb0 : f.blocks[0]? with
  | none => simp [hb0] at h
  | some b0 =>
      cases hbp0 : fplan.blocks[0]? with
      | none => simp [hb0, hbp0] at h
      | some bp0 =>
          simp only [hb0, hbp0] at h
          have hpa' : b0.params.length < noSym ∧ b0.params.length ≤ (if m.memSize > 0 then 7 else 8) := by
            by_cases h1 : b0.params.length ≥ noSym
            · simp [h1] at h
            · by_cases h2 : b0.params.length > (if m.memSize > 0 then 7 else 8)
              · simp [h1, h2] at h
              · exact ⟨Nat.lt_of_not_ge h1, Nat.le_of_not_gt h2⟩
          simp only [show ¬(b0.params.length ≥ noSym) from Nat.not_le_of_gt hpa'.1,
                     show ¬(b0.params.length > (if m.memSize > 0 then 7 else 8)) from Nat.not_lt_of_ge hpa'.2,
                     decide_false] at h
          have hrng' : fplan.entryIdx + (3 + fplan.savedRegs.length) ≤ bp0.startIdx ∧ bp0.startIdx ≤ prog.length := by
            by_cases h1 : fplan.entryIdx + (3 + fplan.savedRegs.length) > bp0.startIdx
            · simp [h1] at h
            · by_cases h2 : bp0.startIdx > prog.length
              · simp [h1, h2] at h
              · exact ⟨Nat.le_of_not_gt h1, Nat.le_of_not_gt h2⟩
          simp only [show ¬(fplan.entryIdx + (3 + fplan.savedRegs.length) > bp0.startIdx) from Nat.not_lt_of_ge hrng'.1,
                     show ¬(bp0.startIdx > prog.length) from Nat.not_lt_of_ge hrng'.2,
                     decide_false] at h
          cases hi0 : prog[fplan.entryIdx]? with
          | none => simp [hi0] at h
          | some i0 =>
              cases hi1 : prog[fplan.entryIdx + 1]? with
              | none => simp [hi0, hi1] at h
              | some i1 =>
                  cases hi2 : prog[fplan.entryIdx + 2]? with
                  | none => simp [hi0, hi1, hi2] at h
                  | some i2 =>
                      simp only [hi0, hi1, hi2] at h
                      have henc' :
                          encodeA64Instr i0 = encodeA64Instr (.subImm true regSp regSp (UInt16.ofNat fplan.frameBytes)) ∧
                          encodeA64Instr i1 = encodeA64Instr (.strXImm regFp regSp (UInt16.ofNat ((fplan.frameBytes - 16) / 8))) ∧
                          encodeA64Instr i2 = encodeA64Instr (.strXImm regLr regSp (UInt16.ofNat ((fplan.frameBytes - 8) / 8))) := by
                        by_cases h1 : encodeA64Instr i0 = encodeA64Instr (.subImm true regSp regSp (UInt16.ofNat fplan.frameBytes))
                        · by_cases h2 : encodeA64Instr i1 = encodeA64Instr (.strXImm regFp regSp (UInt16.ofNat ((fplan.frameBytes - 16) / 8)))
                          · by_cases h3 : encodeA64Instr i2 = encodeA64Instr (.strXImm regLr regSp (UInt16.ofNat ((fplan.frameBytes - 8) / 8)))
                            · exact ⟨h1, h2, h3⟩
                            · simp [h1, h2, h3] at h
                          · simp [h1, h2] at h
                        · simp [h1] at h
                      obtain ⟨henc0, henc1, henc2⟩ := henc'
                      simp only [henc0, henc1, henc2] at h
                      have hsaves' : checkPrologueSaves prog fplan.savedRegs fplan.frameBytes (fplan.entryIdx + 3) = true := by
                        cases h' : checkPrologueSaves prog fplan.savedRegs fplan.frameBytes (fplan.entryIdx + 3)
                        · simp [h'] at h
                        · rfl
                      simp only [hsaves'] at h
                      refine ⟨b0, bp0, rfl, rfl, hpa'.1, hpa'.2, hrng'.1, hrng'.2, i0, i1, i2,
                        rfl, rfl, rfl, henc0, henc1, henc2, hsaves', ?_⟩
                      dsimp only
                      split at h
                      · cases h
                      · rename_i n2 st1 hsym
                        simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
                          Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, true_and] at h
                        refine ⟨n2, st1, hsym, fun hm => ?_, h.2.1, h.2.2⟩
                        rcases h.1 with h0 | h28
                        · omega
                        · exact h28

private theorem checkPrologueSavesAux_sound {ctx : ProgCtx64} {frameBytes baseIdx : Nat}
    {stackLo stackHi : Nat} {initSp : UInt64}
    (hFbHi : frameBytes ≤ 2048)
    (hFbAl : frameBytes % 8 = 0)
    (hSpAl : initSp.toNat % 8 = 0)
    (hStackLo : stackLo ≤ initSp.toNat)
    (hStackHi : initSp.toNat + frameBytes ≤ stackHi)
    (hStackBound : stackHi ≤ 2 ^ 64)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length) stackLo stackHi)
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) stackLo stackHi) :
    ∀ (regs : List Reg) (k : Nat) (st : MachineState),
      (∀ r ∈ regs, isCalleeSavedRegA64 r = true) →
      (k + regs.length) * 8 + 16 ≤ frameBytes →
      baseIdx + k + regs.length ≤ ctx.prog.length →
      checkPrologueSavesAux ctx.prog frameBytes regs k baseIdx = true →
      st.sp = initSp →
      st.pc = ctx.basePc + UInt64.ofNat ((baseIdx + k) * 4) →
      CodeLoaded st.mem ctx.basePc ctx.codeBytes →
      ∃ st' : MachineState,
        runStepsUnified regs.length st = .ok st' ∧
        (∀ j, j < regs.length → ∀ s, runStepsUnified j st = .ok s →
          ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
        (∀ j, j ≤ regs.length → ∀ s, runStepsUnified j st = .ok s →
          CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
          MemEqOutside2 s.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
        st'.pc = ctx.basePc + UInt64.ofNat ((baseIdx + k + regs.length) * 4) ∧
        st'.sp = initSp ∧
        st'.regs = st.regs ∧
        st'.flags = st.flags ∧
        CodeLoaded st'.mem ctx.basePc ctx.codeBytes ∧
        (∀ a : UInt64,
          (a.toNat < initSp.toNat + (frameBytes - 24 - (k + regs.length - 1) * 8) ∨
           initSp.toNat + (frameBytes - 16 - k * 8) ≤ a.toNat) → st'.mem a = st.mem a) ∧
        (∀ i r, regs[i]? = some r →
          readDWordLE st'.mem (initSp + UInt64.ofNat (frameBytes - 24 - (k + i) * 8)) = some (readRegZr st r))
  | [], k, st, _, _, _, _, hsp, hpc, hcode =>
      ⟨st, rfl, fun _ hj => by simp at hj,
       fun j hj s hr => by
         have : j = 0 := by simp at hj; exact hj
         subst this; simp [runStepsUnified] at hr; subst hr
         exact ⟨hcode, memEqOutside2_refl _ _ _ _ _⟩,
       by simpa using hpc, hsp, rfl, rfl, hcode, fun _ _ => rfl, fun _ _ hi => by simp at hi⟩
  | r :: rest, k, st, hcs, hfit, hlen, hchk, hsp, hpc, hcode => by
      simp only [List.length_cons] at hfit hlen
      simp only [checkPrologueSavesAux] at hchk
      cases hins : ctx.prog[baseIdx + k]? with
      | none => simp [hins] at hchk
      | some ins =>
          simp only [hins, Bool.and_eq_true, beq_iff_eq] at hchk
          obtain ⟨henc, hrestChk⟩ := hchk
          have hrCs := hcs r (List.mem_cons_self ..)
          have ⟨hrLo, hrHi⟩ := isCalleeSavedRegA64_bounds hrCs
          have hoff : frameBytes - 24 - k * 8 < frameBytes := by omega
          have hoff8 : (frameBytes - 24 - k * 8) % 8 = 0 := by omega
          have himmLt : (frameBytes - 24 - k * 8) / 8 < 4096 := by omega
          have hwfExp : wfA64Instr (.strXImm r regSp (UInt16.ofNat ((frameBytes - 24 - k * 8) / 8))) = true := by
            simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq, regSp]
            refine ⟨⟨Nat.lt_of_le_of_lt hrHi (by decide), by decide⟩, ?_⟩
            change ((frameBytes - 24 - k * 8) / 8) % 2 ^ 16 < 4096; omega
          have hinsEq := instr_eq_of_encode_eq hins henc hwfExp
          subst hinsEq
          have hstepU := ctx.stepUnified_at hcode hpc hins
          have hoffEq : ((UInt16.ofNat ((frameBytes - 24 - k * 8) / 8)).toNat * 8) = frameBytes - 24 - k * 8 := by
            change (((frameBytes - 24 - k * 8) / 8) % 2 ^ 16) * 8 = frameBytes - 24 - k * 8; omega
          have haddrNat : (initSp + UInt64.ofNat (frameBytes - 24 - k * 8)).toNat = initSp.toNat + (frameBytes - 24 - k * 8) :=
            u64_add_ofNat_toNat (by omega)
          have haddrAl : (initSp + UInt64.ofNat (frameBytes - 24 - k * 8)).toNat % 8 = 0 := by
            rw [haddrNat]; omega
          have haddrBound : (initSp + UInt64.ofNat (frameBytes - 24 - k * 8)).toNat + 8 ≤ 2 ^ 64 := by
            rw [haddrNat]; omega
          have hrNe31 : r ≠ 31 := Nat.ne_of_lt (Nat.lt_of_le_of_lt hrHi (by decide))
          have hregEq : readRegZr st r = st.regs r := by
            simp [readRegZr, beq_false_of_ne hrNe31]
          let addr := initSp + UInt64.ofNat (frameBytes - 24 - k * 8)
          have ⟨mem1, hwd1⟩ : ∃ m', writeDWordLE st.mem addr (st.regs r) = some m' :=
            ⟨_, by unfold writeDWordLE; rw [ite_eq_left (by change (addr.toNat % 8 == 0) = true; rw [show addr.toNat % 8 = 0 from haddrAl]; rfl)]⟩
          let st1 : MachineState := { st with mem := mem1, pc := st.pc + 4, steps := st.steps + 1 }
          have hsi : stepInstr st (.strXImm r regSp (UInt16.ofNat ((frameBytes - 24 - k * 8) / 8))) = .ok st1 := by
            unfold stepInstr
            simp only [readRegSp, regSp, hsp, beq_self_eq_true, ↓reduceIte, hoffEq, addr, hregEq, hwd1, st1]
          have hcode1 : CodeLoaded st1.mem ctx.basePc ctx.codeBytes :=
            codeLoaded_of_mem_eq_outside (by have := ctx.hBaseBound; omega)
              (writeDWordLE_eq_outside hwd1 haddrBound)
              (memDisjoint64_sub_right hCodeStack (by rw [haddrNat]; omega) (by rw [haddrNat]; omega)) hcode
          have heq1 : MemEqOutside2 st1.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) :=
            memEqOutside2_of_eq_outside_left fun a ha =>
              writeDWordLE_eq_outside hwd1 haddrBound a (by rw [haddrNat]; omega)
          have hnextPc := stepUnified_nextPc (ctx := ctx) (idx := baseIdx + k) (by omega)
          have hPc1 : st1.pc = ctx.basePc + UInt64.ofNat ((baseIdx + (k + 1)) * 4) := by
            dsimp only [st1]; rw [hpc, hnextPc]; congr 2
          have hPcIn0 : ctx.basePc.toNat ≤ st.pc.toNat ∧ st.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length := by
            have := ctx.prog_len_mul4; rw [hpc, u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]; omega
          obtain ⟨st', hRunR, hPcInR, hInvR, hPc', hSp', hRegs', hFl', hCode', hOutR, hReadR⟩ :=
            checkPrologueSavesAux_sound hFbHi hFbAl hSpAl hStackLo hStackHi hStackBound hCodeStack hMemStack
              rest (k + 1) st1 (fun x hm => hcs x (List.mem_cons_of_mem _ hm)) (by omega)
              (by omega) hrestChk hsp hPc1 hcode1
          refine ⟨st', by simp only [List.length_cons, show rest.length + 1 = 1 + rest.length by omega]; rw [runStepsUnified_add 1 rest.length st st1 (by simp [runStepsUnified, hstepU, hsi])]; exact hRunR,
            fun j hj s hr => by
              cases j with
              | zero => simp [runStepsUnified] at hr; subst hr; exact hPcIn0
              | succ j' => simp only [runStepsUnified, hstepU, hsi] at hr; exact hPcInR j' (by simp only [List.length_cons] at hj; omega) s hr,
            fun j hj s hr => by
              cases j with
              | zero => simp [runStepsUnified] at hr; subst hr; exact ⟨hcode, memEqOutside2_refl _ _ _ _ _⟩
              | succ j' =>
                  simp only [runStepsUnified, hstepU, hsi] at hr
                  obtain ⟨hcj, heqj⟩ := hInvR j' (by simp at hj; omega) s hr
                  exact ⟨hcj, memEqOutside2_trans heqj heq1⟩,
            by simpa [Nat.add_assoc, show k + 1 + rest.length = k + (rest.length + 1) by omega] using hPc',
            hSp', hRegs', hFl', hCode',
            fun a ha => by
              have h1 := hOutR a (by simp at ha ⊢; omega)
              have h2 := writeDWordLE_eq_outside hwd1 haddrBound a (by rw [haddrNat]; simp at ha; omega)
              exact h1.trans h2,
            fun i x hi => by
              cases i with
              | zero =>
                  simp at hi; subst hi
                  have hsame : readDWordLE st'.mem addr = readDWordLE st1.mem addr := by
                    cases rest with
                    | nil => simp [runStepsUnified] at hRunR; subst hRunR; rfl
                    | cons r2 rest2 =>
                        apply readDWordLE_of_eq_outside (lo := initSp.toNat + (frameBytes - 24 - (k + 1 + (r2 :: rest2).length - 1) * 8)) (hi := initSp.toNat + (frameBytes - 16 - (k + 1) * 8))
                          (by rw [haddrNat]; simp only [List.length_cons] at hfit ⊢; omega)
                          (by
                            intro a ha
                            rw [haddrNat] at ha; simp only [List.length_cons] at hfit ⊢
                            have heq : frameBytes - 16 - (k + 1) * 8 = frameBytes - 24 - k * 8 := by
                              rw [Nat.add_mul, Nat.one_mul]; omega
                            omega)
                        intro a ha
                        exact hOutR a (by
                          simp only [List.length_cons] at hfit ha ⊢
                          have hsub : k + 1 + (rest2.length + 1) - 1 = k + (rest2.length + 1) := by omega
                          have heq : frameBytes - 16 - (k + 1) * 8 = frameBytes - 24 - k * 8 := by
                            rw [Nat.add_mul, Nat.one_mul]; omega
                          rw [heq] at ha; rw [hsub]; omega)
                  simp only [Nat.add_zero]
                  rw [hsame]
                  have := readDWordLE_writeDWordLE_self haddrAl haddrBound hwd1
                  simpa [hregEq] using this
              | succ i' =>
                  have hR := hReadR i' x hi
                  rw [show k + (i' + 1) = k + 1 + i' by omega]
                  simpa [readRegZr, st1] using hR⟩

private theorem checkEpilogueRestoresAux_sound {ctx : ProgCtx64} {frameBytes baseIdx : Nat}
    {initSp : UInt64}
    (hFbHi : frameBytes ≤ 2048)
    (hFbAl : frameBytes % 8 = 0)
    (hSpAl : initSp.toNat % 8 = 0)
    (hStackBound : initSp.toNat + frameBytes ≤ 2 ^ 64) :
    ∀ (regs : List Reg) (k : Nat) (st : MachineState),
      (∀ r ∈ regs, isCalleeSavedRegA64 r = true) →
      regs.Nodup →
      (k + regs.length) * 8 + 16 ≤ frameBytes →
      baseIdx + k + regs.length ≤ ctx.prog.length →
      checkEpilogueRestoresAux ctx.prog frameBytes regs k baseIdx = true →
      st.sp = initSp →
      st.pc = ctx.basePc + UInt64.ofNat ((baseIdx + k) * 4) →
      CodeLoaded st.mem ctx.basePc ctx.codeBytes →
      ∀ (savedVals : Reg → UInt64),
      (∀ i r, regs[i]? = some r →
        readDWordLE st.mem (initSp + UInt64.ofNat (frameBytes - 24 - (k + i) * 8)) = some (savedVals r)) →
      ∃ st' : MachineState,
        runStepsUnified regs.length st = .ok st' ∧
        (∀ j, j < regs.length → ∀ s, runStepsUnified j st = .ok s →
          ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
        st'.pc = ctx.basePc + UInt64.ofNat ((baseIdx + k + regs.length) * 4) ∧
        st'.sp = initSp ∧
        st'.mem = st.mem ∧
        st'.flags = st.flags ∧
        (∀ r, r ∈ regs → readRegZr st' r = savedVals r) ∧
        (∀ r, r ∉ regs → readRegZr st' r = readRegZr st r)
  | [], k, st, _, _, _, _, _, hsp, hpc, _, _, _ =>
      ⟨st, rfl, fun _ hj => by simp at hj, by simpa using hpc, hsp, rfl, rfl,
       (fun _ hm => nomatch hm), (fun _ _ => rfl)⟩
  | r :: rest, k, st, hcs, hnd, hfit, hlen, hchk, hsp, hpc, hcode, savedVals, hmem => by
      simp only [List.length_cons] at hfit hlen
      simp only [checkEpilogueRestoresAux] at hchk
      cases hins : ctx.prog[baseIdx + k]? with
      | none => simp [hins] at hchk
      | some ins =>
          simp only [hins, Bool.and_eq_true, beq_iff_eq] at hchk
          obtain ⟨henc, hrestChk⟩ := hchk
          obtain ⟨hrNotMem, hndR⟩ := List.nodup_cons.mp hnd
          have hrCs := hcs r (List.mem_cons_self ..)
          have ⟨hrLo, hrHi⟩ := isCalleeSavedRegA64_bounds hrCs
          have hoff8 : (frameBytes - 24 - k * 8) % 8 = 0 := by omega
          have himmLt : (frameBytes - 24 - k * 8) / 8 < 4096 := by omega
          have hwfExp : wfA64Instr (.ldrXImm r regSp (UInt16.ofNat ((frameBytes - 24 - k * 8) / 8))) = true := by
            simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq, regSp]
            refine ⟨⟨Nat.lt_of_le_of_lt hrHi (by decide), by decide⟩, ?_⟩
            change ((frameBytes - 24 - k * 8) / 8) % 2 ^ 16 < 4096; omega
          have hinsEq := instr_eq_of_encode_eq hins henc hwfExp
          subst hinsEq
          have hstepU := ctx.stepUnified_at hcode hpc hins
          have hoffEq : ((UInt16.ofNat ((frameBytes - 24 - k * 8) / 8)).toNat * 8) = frameBytes - 24 - k * 8 := by
            change (((frameBytes - 24 - k * 8) / 8) % 2 ^ 16) * 8 = frameBytes - 24 - k * 8; omega
          have hread0 := hmem 0 r rfl
          let st1 : MachineState := { st with regs := writeRegZr st r (savedVals r), pc := st.pc + 4, steps := st.steps + 1 }
          have hsi : stepInstr st (.ldrXImm r regSp (UInt16.ofNat ((frameBytes - 24 - k * 8) / 8))) = .ok st1 := by
            unfold stepInstr
            simp only [readRegSp, regSp, hsp, beq_self_eq_true, ↓reduceIte, hoffEq,
              show frameBytes - 24 - (k + 0) * 8 = frameBytes - 24 - k * 8 by omega] at hread0 ⊢
            rw [hread0]; simp only [st1, hsp]
          have hnextPc := stepUnified_nextPc (ctx := ctx) (idx := baseIdx + k) (by omega)
          have hPc1 : st1.pc = ctx.basePc + UInt64.ofNat ((baseIdx + (k + 1)) * 4) := by
            dsimp only [st1]; rw [hpc, hnextPc]; rw [show baseIdx + k + 1 = baseIdx + (k + 1) by omega]
          have hPcIn0 : ctx.basePc.toNat ≤ st.pc.toNat ∧ st.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length := by
            have := ctx.prog_len_mul4; rw [hpc, u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]; omega
          obtain ⟨st', hRunR, hPcInR, hPc', hSp', hMem', hFl', hInR, hOutR⟩ :=
            checkEpilogueRestoresAux_sound hFbHi hFbAl hSpAl hStackBound
              rest (k + 1) st1 (fun x hm => hcs x (List.mem_cons_of_mem _ hm)) hndR
              (by omega) (by omega) hrestChk hsp hPc1 hcode savedVals
              (fun i x hi => by simpa [show k + 1 + i = k + (i + 1) by omega] using hmem (i + 1) x hi)
          refine ⟨st', by simp only [List.length_cons, show rest.length + 1 = 1 + rest.length by omega]; rw [runStepsUnified_add 1 rest.length st st1 (by simp [runStepsUnified, hstepU, hsi])]; exact hRunR,
            fun j hj s hr => by
              cases j with
              | zero => simp [runStepsUnified] at hr; subst hr; exact hPcIn0
              | succ j' => simp only [runStepsUnified, hstepU, hsi] at hr; exact hPcInR j' (by simp only [List.length_cons] at hj; omega) s hr,
            by simpa [Nat.add_assoc, show k + 1 + rest.length = k + (rest.length + 1) by omega] using hPc',
            hSp', hMem', hFl',
            fun x hm => by
              rcases List.mem_cons.mp hm with rfl | h'
              · rw [hOutR x hrNotMem]; exact readRegZr_writeRegZr_self st x _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hrHi (by decide)))
              · exact hInR x h',
            fun x hnm => by
              have hne : x ≠ r := fun e => hnm (e ▸ List.mem_cons_self ..)
              have hnmR : x ∉ rest := fun h => hnm (List.mem_cons_of_mem _ h)
              rw [hOutR x hnmR]; exact readRegZr_writeRegZr_ne st r x _ hne⟩

/-- Concrete machine state holds `vals[j]` at every location `locs[j]`. -/
def LocsLoadedA64 (fplan : AArch64FuncPlan) (initSp : UInt64) (st : MachineState)
    (locs : List AArch64ValLoc) (vals : List UInt64) : Prop :=
  locs.length = vals.length ∧
  ∀ (j : Nat) (loc : AArch64ValLoc) (v : UInt64), locs[j]? = some loc → vals[j]? = some v →
    match loc with
    | .reg64 r => r < 32 ∧ r ≠ regZr ∧ r ≠ regX18 ∧ readRegZr st r = v
    | .spill64 s => s < fplan.spillSlots ∧ readDWordLE st.mem (initSp + UInt64.ofNat (s * 8)) = some v

private theorem checkLocValid_reg {r : Reg} {fplan : AArch64FuncPlan} {hasMem : Bool}
    (h : checkLocValid (.reg64 r) fplan hasMem = true) :
    r < 32 ∧ r ≠ regZr ∧ r ≠ regX18 ∧ r ≠ regFp ∧ r ≠ regLr ∧ r ≠ regSp ∧
    (hasMem = true → r ≠ regX28) ∧
    (isCalleeSavedRegA64 r = true → fplan.savedRegs.contains r = true) := by
  simp only [checkLocValid, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hlt, h18, hfp, hlr, hsp, hx28, hcs⟩ := regWritable_ne_invalid h.2 h.1
  exact ⟨hlt, h.1, h18, hfp, hlr, hsp, fun hm => hx28 hm rfl, hcs⟩

private theorem checkLocsMatchSyms_sound {nodes : List Sym64} {env : Sym64Env}
    {fplan : AArch64FuncPlan} {hasMem : Bool} {initSp : UInt64} {sym : SymMachState} {st : MachineState} :
    ∀ {locs : List AArch64ValLoc} {expSyms : List Nat} {vals : List UInt64},
      SymMachRel nodes env fplan initSp sym st →
      (∀ loc ∈ locs, checkLocValid loc fplan hasMem = true) →
      checkLocsMatchSyms sym locs expSyms = true →
      expSyms.length = vals.length →
      (∀ (j s : Nat) (v : UInt64), expSyms[j]? = some s → vals[j]? = some v → evalSym64 env nodes s = some v) →
      LocsLoadedA64 fplan initSp st locs vals
  | [], [], [], _, _, _, _, _ => ⟨rfl, fun _ _ _ hl _ => by simp at hl⟩
  | [], [], _ :: _, _, _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, _, _, hchk, _, _ => by simp [checkLocsMatchSyms] at hchk
  | _ :: _, [], _, _, _, hchk, _, _ => by simp [checkLocsMatchSyms] at hchk
  | _ :: _, _ :: _, [], _, _, _, hlen, _ => by simp at hlen
  | l :: ls, s :: ss, v :: vs, hRel, hVal, hchk, hlen, hev => by
      simp only [checkLocsMatchSyms, Bool.and_eq_true] at hchk
      have htail := checkLocsMatchSyms_sound hRel (fun x hx => hVal x (List.mem_cons_of_mem _ hx))
        hchk.2 (by simp at hlen; omega) (fun j s' v' hs hv => hev (j + 1) s' v' hs hv)
      refine ⟨by simp [htail.1], fun j loc val hloc hval => ?_⟩
      cases j with
      | zero =>
          simp at hloc hval; subst hloc; subst hval
          have hev0 := hev 0 s v rfl rfl
          have hc := hchk.1
          have hlv := hVal l (List.mem_cons_self ..)
          unfold checkLocMatchesSym at hc
          cases l with
          | reg64 r =>
              obtain ⟨hlt, hzr, h18, _, _, hsp, _, _⟩ := checkLocValid_reg hlv
              cases hr : sym.regs[r]? with
              | none => simp [hr] at hc
              | some symId =>
                  simp only [hr, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
                  obtain ⟨hne, heq⟩ := hc; subst heq
                  obtain ⟨v', hv', hrv⟩ := hRel.regRel r hlt symId hr hne hzr h18 hsp
                  rw [hev0] at hv'; cases Option.some.inj hv'
                  exact ⟨hlt, hzr, h18, hrv⟩
          | spill64 sp =>
              cases hs : sym.spills[sp]? with
              | none => simp [hs] at hc
              | some symId =>
                  simp only [hs, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
                  obtain ⟨hne, heq⟩ := hc; subst heq
                  have hlt : sp < fplan.spillSlots := by simpa [checkLocValid] using hlv
                  obtain ⟨v', hv', hspv⟩ := hRel.spillRel sp hlt symId hs hne
                  rw [hev0] at hv'; cases Option.some.inj hv'
                  exact ⟨hlt, hspv⟩
      | succ j' => exact htail.2 j' loc val hloc hval

private theorem initParamLocsAux_valid {fplan : AArch64FuncPlan} {hasMem : Bool} :
    ∀ {nodes nodes' : List Sym64} {locs : List AArch64ValLoc} {i : Nat} {sym sym' : SymMachState},
      initParamLocsAux fplan hasMem nodes locs i sym = some (nodes', sym') →
      ∀ loc ∈ locs, checkLocValid loc fplan hasMem = true
  | _, _, [], _, _, _, _, _, hm => by cases hm
  | nodes, nodes', l :: rest, i, sym, sym', h, loc, hm => by
      simp only [initParamLocsAux] at h
      split at h; · cases h
      rename_i hok
      have hl : checkLocValid l fplan hasMem = true := by
        cases h' : checkLocValid l fplan hasMem <;> simp [h'] at hok ⊢
      rcases List.mem_cons.mp hm with rfl | h'
      · exact hl
      · cases l with
        | reg64 r =>
            cases hr : sym.regs[r]? with
            | none => simp [hr] at h
            | some v =>
                simp only [hr] at h
                split at h
                · cases h
                · exact initParamLocsAux_valid h loc h'
        | spill64 s =>
            cases hs : sym.spills[s]? with
            | none => simp [hs] at h
            | some v =>
                simp only [hs] at h
                split at h
                · cases h
                · exact initParamLocsAux_valid h loc h'

private theorem initParamLocsAux_sound {fplan : AArch64FuncPlan} {hasMem : Bool}
    {memBase initSp : UInt64} {paramVals : List UInt64} {st : MachineState} :
    ∀ {nodes nodes' : List Sym64} {locs : List AArch64ValLoc} {i : Nat}
      {sym sym' : SymMachState},
      Sym64Wf nodes →
      SymMachRel nodes ⟨paramVals, [], memBase⟩ fplan initSp sym st →
      initParamLocsAux fplan hasMem nodes locs i sym = some (nodes', sym') →
      i + locs.length = paramVals.length →
      (∀ j loc v, locs[j]? = some loc → paramVals[i + j]? = some v →
        match loc with
        | .reg64 r => r < 32 ∧ r ≠ regZr ∧ r ≠ regX18 ∧ readRegZr st r = v
        | .spill64 s => s < fplan.spillSlots ∧ readDWordLE st.mem (initSp + UInt64.ofNat (s * 8)) = some v) →
      ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧
        SymMachRel nodes' ⟨paramVals, [], memBase⟩ fplan initSp sym' st
  | nodes, _, [], _, sym, _, hw, hRel, h, _, _ => by
      simp [initParamLocsAux] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨ArenaExtends.refl _, hw, hRel⟩
  | nodes, nodes', loc :: rest, i, sym, sym', hw, hRel, h, hlen, hLoad => by
      simp only [initParamLocsAux] at h
      split at h; · cases h
      rename_i hlvB
      have hlv : checkLocValid loc fplan hasMem = true := by
        cases h' : checkLocValid loc fplan hasMem <;> simp [h'] at hlvB ⊢
      obtain ⟨he1, hw1, _, hget1⟩ := intern64_spec nodes (.param i) hw trivial
      have hpiLt : i < paramVals.length := by simp at hlen; omega
      have hEvP : evalSym64 ⟨paramVals, [], memBase⟩ (intern64 nodes (.param i)).1 (intern64 nodes (.param i)).2 =
          some paramVals[i] := by
        rw [evalSym64_param_eq _ hget1]; exact List.getElem?_eq_getElem hpiLt
      have hRel1 := symMachRel_ext hRel he1
      have hLoad0 := hLoad 0 loc paramVals[i] rfl (by simp [List.getElem?_eq_getElem hpiLt])
      cases loc with
      | reg64 r =>
          obtain ⟨_, _, _, _, hlrR, _, _, _⟩ := checkLocValid_reg hlv
          cases hr : sym.regs[r]? with
          | none => simp [hr] at h
          | some v =>
              simp only [hr] at h; split at h; · cases h
              have hRelS : SymMachRel (intern64 nodes (.param i)).1 ⟨paramVals, [], memBase⟩ fplan initSp
                  { sym with regs := sym.regs.set r (intern64 nodes (.param i)).2 } st :=
                ⟨by rw [List.length_set]; exact hRel1.regsLen, hRel1.spillsLen, hRel1.spEq,
                  by dsimp only; rw [List.getElem?_set_ne hlrR]; exact hRel1.lrNone,
                  fun r' hr' s' hs' hne' hz' h18' hsp' => by
                    by_cases he : r' = r
                    · subst he
                      rw [List.getElem?_eq_getElem (by rw [List.length_set, hRel1.regsLen]; exact hr')] at hs'
                      simp only [List.getElem_set_self] at hs'; cases Option.some.inj hs'
                      exact ⟨paramVals[i], hEvP, hLoad0.2.2.2⟩
                    · rw [List.getElem?_set_ne (Ne.symm he)] at hs'
                      exact hRel1.regRel r' hr' s' hs' hne' hz' h18' hsp',
                  hRel1.spillRel, hRel1.flagsRel⟩
              obtain ⟨he2, hw2, hRel2⟩ := initParamLocsAux_sound hw1 hRelS h (by simp at hlen ⊢; omega)
                (fun j l v' hl hv => hLoad (j + 1) l v' hl (by simpa [show i + 1 + j = i + (j + 1) by omega] using hv))
              exact ⟨he1.trans he2, hw2, hRel2⟩
      | spill64 s =>
          cases hs : sym.spills[s]? with
          | none => simp [hs] at h
          | some v =>
              simp only [hs] at h; split at h; · cases h
              have hRelS : SymMachRel (intern64 nodes (.param i)).1 ⟨paramVals, [], memBase⟩ fplan initSp
                  { sym with spills := sym.spills.set s (intern64 nodes (.param i)).2 } st :=
                ⟨hRel1.regsLen, by rw [List.length_set]; exact hRel1.spillsLen, hRel1.spEq, hRel1.lrNone,
                 hRel1.regRel,
                 fun k hk s' hs' hne' => by
                   by_cases he : k = s
                   · subst he
                     rw [List.getElem?_eq_getElem (by rw [List.length_set, hRel1.spillsLen]; exact hk)] at hs'
                     simp only [List.getElem_set_self] at hs'; cases Option.some.inj hs'
                     exact ⟨paramVals[i], hEvP, hLoad0.2⟩
                   · rw [List.getElem?_set_ne (Ne.symm he)] at hs'
                     exact hRel1.spillRel k hk s' hs' hne',
                 hRel1.flagsRel⟩
              obtain ⟨he2, hw2, hRel2⟩ := initParamLocsAux_sound hw1 hRelS h (by simp at hlen ⊢; omega)
                (fun j l v' hl hv => hLoad (j + 1) l v' hl (by simpa [show i + 1 + j = i + (j + 1) by omega] using hv))
              exact ⟨he1.trans he2, hw2, hRel2⟩

private theorem initEntryParamsAux_spec {startReg : Nat} {paramVals : List UInt64} {memBase : UInt64} :
    ∀ (k pi : Nat) (nodes : List Sym64) (regs exp : List Nat),
      Sym64Wf nodes →
      nodes.length + k < noSym →
      regs.length = 32 →
      startReg + pi + k ≤ 18 →
      pi + k = paramVals.length →
      exp.length = pi →
      (∀ (j s : Nat), exp[j]? = some s → s ≠ noSym ∧ ∃ v, paramVals[j]? = some v ∧ evalSym64 ⟨paramVals, [], memBase⟩ nodes s = some v) →
      let (n', regs', exp') := initEntryParamsAux startReg nodes pi k regs exp
      ArenaExtends nodes n' ∧ Sym64Wf n' ∧ regs'.length = 32 ∧
      exp'.length = exp.length + k ∧
      (∀ (r : Nat), r < startReg + pi → regs'[r]? = regs[r]?) ∧
      (∀ (r : Nat), startReg + pi + k ≤ r → regs'[r]? = regs[r]?) ∧
      (∀ j, j < k → ∃ s v, regs'[startReg + pi + j]? = some s ∧ s ≠ noSym ∧
        paramVals[pi + j]? = some v ∧ evalSym64 ⟨paramVals, [], memBase⟩ n' s = some v ∧
        exp'[exp.length + j]? = some s) ∧
      (∀ (j s : Nat), j < exp.length → exp'[j]? = some s → exp[j]? = some s) ∧
      (∀ (j s : Nat), j < exp.length → exp[j]? = some s → exp'[j]? = some s)
  | 0, pi, nodes, regs, exp, hw, _, hlen, _, _, _, _ => by
      refine ⟨ArenaExtends.refl _, hw, hlen, by simp, fun _ _ => rfl, fun _ _ => rfl,
        fun _ hj => by omega, fun _ _ _ hs => hs, fun _ _ _ hs => hs⟩
  | k + 1, pi, nodes, regs, exp, hw, hno, hlen, hbd, hplen, hexpLen, hexp => by
      simp only [initEntryParamsAux]
      obtain ⟨he1, hw1, hlt1, hget1⟩ := intern64_spec nodes (.param pi) hw trivial
      have hlen1 : (intern64 nodes (.param pi)).1.length ≤ nodes.length + 1 := by
        unfold intern64; split <;> simp
      have hEv1 : evalSym64 ⟨paramVals, [], memBase⟩ (intern64 nodes (.param pi)).1 (intern64 nodes (.param pi)).2 =
          some (paramVals[pi]'(by omega)) := by
        rw [evalSym64_param_eq _ hget1]; dsimp only; exact List.getElem?_eq_getElem (by omega)
      have hneNo : (intern64 nodes (.param pi)).2 ≠ noSym := by omega
      have hno1 : (intern64 nodes (.param pi)).1.length + k < noSym := by
        have := Nat.lt_of_le_of_lt (Nat.add_le_add_right hlen1 k) (by omega : nodes.length + 1 + k < noSym); exact this
      have hbd1 : startReg + (pi + 1) + k ≤ 18 := by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hbd
      have hpl1 : (pi + 1) + k = paramVals.length := by omega
      have hexpLen1 : (exp ++ [(intern64 nodes (.param pi)).2]).length = pi + 1 := by simp [hexpLen]
      have ih := initEntryParamsAux_spec (startReg := startReg) (paramVals := paramVals) (memBase := memBase) k (pi + 1) (intern64 nodes (.param pi)).1
        (regs.set (startReg + pi) (intern64 nodes (.param pi)).2) (exp ++ [(intern64 nodes (.param pi)).2])
        hw1 hno1 (by rw [List.length_set]; exact hlen) hbd1 hpl1 hexpLen1
        (fun j s hs => by
          by_cases hj : j < exp.length
          · rw [List.getElem?_append_left hj] at hs
            obtain ⟨hn, v, hv, hev⟩ := hexp j s hs
            exact ⟨hn, v, hv, evalSym64_ext _ he1 hev⟩
          · have hje : j = exp.length := by
              have := lt_length_of_getElem?_some hs; simp at this; omega
            subst hje; simp at hs; subst hs
            exact ⟨hneNo, paramVals[pi]'(by omega), by rw [hexpLen]; exact List.getElem?_eq_getElem (by omega), hEv1⟩)
      dsimp only at ih
      refine ⟨he1.trans ih.1, ih.2.1, ih.2.2.1, by simp [ih.2.2.2.1]; omega,
        fun r hr => by
          have hr1 : r < startReg + (pi + 1) := by omega
          have hr2 : startReg + pi ≠ r := by omega
          rw [ih.2.2.2.2.1 r hr1, List.getElem?_set_ne hr2],
        fun r hr => by
          have hr1 : startReg + (pi + 1) + k ≤ r := by omega
          have hr2 : startReg + pi ≠ r := by omega
          rw [ih.2.2.2.2.2.1 r hr1, List.getElem?_set_ne hr2],
        fun j hj => by
          cases j with
          | zero =>
              have hreg0 : (initEntryParamsAux startReg (intern64 nodes (.param pi)).1 (pi + 1) k
                  (regs.set (startReg + pi) (intern64 nodes (.param pi)).2)
                  (exp ++ [(intern64 nodes (.param pi)).2])).2.1[startReg + pi]? =
                  some (intern64 nodes (.param pi)).2 := by
                have hr1 : startReg + pi < startReg + (pi + 1) := by omega
                have hltR : startReg + pi < regs.length := by rw [hlen]; omega
                rw [ih.2.2.2.2.1 (startReg + pi) hr1, List.getElem?_set_self hltR]
              have hexp0 := ih.2.2.2.2.2.2.2.2 exp.length (intern64 nodes (.param pi)).2 (by simp) (by simp)
              exact ⟨_, paramVals[pi]'(by omega), by simpa using hreg0, hneNo,
                List.getElem?_eq_getElem (by omega), evalSym64_ext _ ih.1 hEv1, by simpa using hexp0⟩
          | succ j' =>
              obtain ⟨s, v, hr', hn', hv', hev', hex'⟩ := ih.2.2.2.2.2.2.1 j' (by omega)
              refine ⟨s, v, ?_, hn', ?_, hev', ?_⟩
              · rwa [show startReg + pi + (j' + 1) = startReg + (pi + 1) + j' by omega]
              · rwa [show pi + (j' + 1) = pi + 1 + j' by omega]
              · simpa [show exp.length + (j' + 1) = (exp ++ [(intern64 nodes (.param pi)).2]).length + j' by simp; omega] using hex',
        fun j s hj hs => by
          have := ih.2.2.2.2.2.2.2.1 j s (by simp; omega) hs
          rwa [List.getElem?_append_left hj] at this,
        fun j s hj hs => ih.2.2.2.2.2.2.2.2 j s (by simp; omega) (by rwa [List.getElem?_append_left hj])⟩

private theorem maskVal_toUInt32_eq_zero_iff {ty : IntTy} {v : UInt64}
    (h32 : ty.is64 = false) (hm : maskVal ty v = v) :
    (v.toUInt32 == 0) = (v == 0) := by
  have hlt : v.toNat < 2 ^ 32 := by
    rw [← hm]; unfold maskVal
    cases ty with
    | i64 | u64 => simp [IntTy.is64] at h32
    | i8 | u8 => rw [UInt64.toNat_and]; change (v.toNat &&& (2 ^ 8 - 1)) < 2 ^ 32; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    | i16 | u16 => rw [UInt64.toNat_and]; change (v.toNat &&& (2 ^ 16 - 1)) < 2 ^ 32; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    | i32 | u32 => rw [UInt64.toNat_and]; change (v.toNat &&& (2 ^ 32 - 1)) < 2 ^ 32; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  by_cases hz : v = 0
  · subst hz; decide
  · have hn : v.toNat ≠ 0 := fun h => hz (AArch64V2Lowering.u64_eq_of_toNat_eq h)
    have hn32 : v.toUInt32.toNat ≠ 0 := by rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hlt]; exact hn
    have hz32 : v.toUInt32 ≠ 0 := fun h => hn32 (by simp [h])
    simp [beq_false_of_ne hz, beq_false_of_ne hz32]

private theorem validateSingleAArch64Block_startIdx_le {m : ModuleV2} {plan : AArch64Plan}
    {f : FunctionV2} {fplan : AArch64FuncPlan} {prog : List A64Instr} {bi : Nat}
    {bplan : AArch64BlockPlan}
    (hv : validateSingleAArch64Block m plan f fplan prog bi = true)
    (hbp : fplan.blocks[bi]? = some bplan) :
    bplan.startIdx ≤ bplan.endIdx ∧ bplan.endIdx ≤ prog.length := by
  unfold validateSingleAArch64Block at hv; dsimp only at hv
  cases hb : f.blocks[bi]? with
  | none => simp [hb] at hv
  | some block =>
      simp only [hb, hbp] at hv
      by_cases hbad : bplan.startIdx > bplan.endIdx ∨ bplan.endIdx > prog.length
      · rcases hbad with h1 | h2
        · simp [h1] at hv
        · simp [h2] at hv
      · have h1 := Nat.le_of_not_lt (fun h => hbad (Or.inl h))
        have h2 := Nat.le_of_not_lt (fun h => hbad (Or.inr h))
        exact ⟨h1, h2⟩

private theorem validateSingleAArch64Block_get_paramLocs_valid {m : ModuleV2} {plan : AArch64Plan}
    {f : FunctionV2} {fplan : AArch64FuncPlan} {prog : List A64Instr} {bi : Nat}
    {bplan : AArch64BlockPlan}
    (hv : validateSingleAArch64Block m plan f fplan prog bi = true)
    (hbp : fplan.blocks[bi]? = some bplan) :
    ∀ loc ∈ bplan.paramLocs, checkLocValid loc fplan (m.memSize > 0) = true := by
  unfold validateSingleAArch64Block at hv; dsimp only at hv
  cases hb : f.blocks[bi]? with
  | none => simp [hb] at hv
  | some block =>
      simp only [hb, hbp] at hv
      split at hv; · cases hv
      cases hl : lowerIrBlockSymA64 [] m f block with
      | none => simp [hl] at hv
      | some p0 =>
          simp only [hl] at hv
          split at hv; · cases hv
          split at hv; · cases hv
          rename_i p1 hi
          unfold initParamLocs at hi; split at hi; · cases hi
          exact initParamLocsAux_valid hi

private theorem symExecRangeAux_sound_noEff_inv
    {ctx : ProgCtx64} {fplan : AArch64FuncPlan} {allowX28 : Bool}
    {env : Sym64Env} {initSp : UInt64} {stackLo stackHi : Nat} {linMem : List UInt8}
    (hLinLen : linMem.length = ctx.m.memSize)
    (hSpAlign : initSp.toNat % 16 = 0)
    (hStackLo : stackLo ≤ initSp.toNat)
    (hStackHi : initSp.toNat + fplan.spillSlots * 8 ≤ stackHi)
    (hStackBound : stackHi ≤ 2 ^ 64)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length) stackLo stackHi)
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) stackLo stackHi) :
    ∀ {count cur : Nat} {nodes nodes' : List Sym64} {sym sym' : SymMachState} {st : MachineState},
      Sym64Wf nodes →
      SymMachRel nodes env fplan initSp sym st →
      st.pc = ctx.basePc + UInt64.ofNat (cur * 4) →
      CodeLoaded st.mem ctx.basePc ctx.codeBytes →
      LinearMemLoaded st.mem ctx.memBase linMem →
      symExecRangeAux ctx.m ctx.plan fplan ctx.prog false allowX28 count cur nodes sym = some (nodes', sym') →
      ∃ st' : MachineState,
        runStepsUnified count st = .ok st' ∧
        (∀ k, k < count → ∀ s, runStepsUnified k st = .ok s →
          ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
        (∀ k, k ≤ count → ∀ s, runStepsUnified k st = .ok s →
          CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
          MemEqOutside2 s.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
        st'.pc = ctx.basePc + UInt64.ofNat ((cur + count) * 4) ∧
        st'.sp = initSp ∧
        ArenaExtends nodes nodes' ∧ Sym64Wf nodes' ∧
        SymMachRel nodes' env fplan initSp sym' st' ∧
        CodeLoaded st'.mem ctx.basePc ctx.codeBytes ∧
        LinearMemLoaded st'.mem ctx.memBase linMem ∧
        MemEqOutside2 st'.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
        sym'.effects = sym.effects ∧
        (∀ r, r ≠ regFp → r ≠ regLr →
          (isCalleeSavedRegA64 r = true → fplan.savedRegs.contains r = false → readRegZr st' r = readRegZr st r)) ∧
        readRegZr st' regFp = readRegZr st regFp
  | 0, _, _, _, _, _, st, hWf, hRel, hPc, hCode, hLin, hExec => by
      simp [symExecRangeAux] at hExec; obtain ⟨rfl, rfl⟩ := hExec
      exact ⟨st, rfl, fun _ hk => by omega,
        fun k hk s hr => by
          have : k = 0 := by omega
          subst this; simp [runStepsUnified] at hr; subst hr
          exact ⟨hCode, memEqOutside2_refl _ _ _ _ _⟩,
        by simpa using hPc, hRel.spEq, ArenaExtends.refl _, hWf, hRel, hCode, hLin,
        memEqOutside2_refl _ _ _ _ _, rfl, fun _ _ _ _ _ => rfl, rfl⟩
  | count + 1, cur, nodes, nodes', sym, sym', st, hWf, hRel, hPc, hCode, hLin, hExec => by
      simp only [symExecRangeAux] at hExec
      cases hIns : ctx.prog[cur]? with
      | none => simp [hIns] at hExec
      | some ins =>
          simp only [hIns] at hExec
          cases h1 : symStepInstr nodes ctx.m ctx.plan fplan ctx.prog.length cur ins false allowX28 sym with
          | none => simp [h1] at hExec
          | some p1 =>
              simp only [h1] at hExec
              have hlt : cur < ctx.prog.length := lt_length_of_getElem?_some hIns
              have hlen4 := ctx.prog_len_mul4
              have hPcIn0 : ctx.basePc.toNat ≤ st.pc.toNat ∧ st.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length := by
                rw [hPc, u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]; omega
              obtain ⟨st1, hstep1, hpc1, hsp1, he1, hw1, hrel1, hcode1, hlin1, heq1, heff1, hcs1, hfp1⟩ :=
                symStepInstr_sound_noEff hWf hRel hIns hPc hCode hLin hLinLen hSpAlign
                  hStackLo hStackHi hStackBound hCodeStack hMemStack h1
              obtain ⟨st2, hrun2, hpcIn2, hinv2, hpc2, hsp2, he2, hw2, hrel2, hcode2, hlin2, heq2, heff2, hcs2, hfp2⟩ :=
                symExecRangeAux_sound_noEff_inv hLinLen hSpAlign hStackLo hStackHi hStackBound hCodeStack hMemStack
                  hw1 hrel1 hpc1 hcode1 hlin1 hExec
              refine ⟨st2, by simp [runStepsUnified, hstep1, hrun2],
                fun k hk s hr => by
                  cases k with
                  | zero => simp [runStepsUnified] at hr; subst hr; exact hPcIn0
                  | succ k' => simp only [runStepsUnified, hstep1] at hr; exact hpcIn2 k' (by omega) s hr,
                fun k hk s hr => by
                  cases k with
                  | zero => simp [runStepsUnified] at hr; subst hr; exact ⟨hCode, memEqOutside2_refl _ _ _ _ _⟩
                  | succ k' =>
                      simp only [runStepsUnified, hstep1] at hr
                      obtain ⟨hck, heqk⟩ := hinv2 k' (by omega) s hr
                      exact ⟨hck, memEqOutside2_trans heqk heq1⟩,
                by rwa [show cur + 1 + count = cur + (count + 1) by omega] at hpc2,
                hsp2, he1.trans he2, hw2, hrel2, hcode2, hlin2,
                memEqOutside2_trans heq2 heq1, heff2.trans heff1,
                fun r hfp hlr hcs hnc => (hcs2 r hfp hlr hcs hnc).trans (hcs1 r hfp hlr hcs hnc),
                hfp2.trans hfp1⟩

private theorem symStepInstr_preserves_x28
    {nodes nodes' : List Sym64} {m : ModuleV2} {plan : AArch64Plan} {fplan : AArch64FuncPlan}
    {progLen cur : Nat} {ins : A64Instr} {allowEffects : Bool}
    {sym sym' : SymMachState}
    (hMem : m.memSize > 0)
    (h : symStepInstr nodes m plan fplan progLen cur ins allowEffects false sym = some (nodes', sym')) :
    sym'.regs[regX28]? = sym.regs[regX28]? := by
  have hw28 : ∀ rd, regWritable rd fplan.savedRegs (decide (m.memSize > 0)) false = true → rd ≠ regX28 := by
    intro rd hw e; subst e; simp [regWritable, decide_eq_true hMem, regX28, regZr, regX18, regFp, regLr] at hw
  have hwr : ∀ s rd v, rd ≠ regX28 → (writeSymReg s rd v).regs[regX28]? = s.regs[regX28]? := by
    intro s rd v hne; unfold writeSymReg; split
    · rw [List.getElem?_set_ne hne]
    · rfl
  have hclob : ∀ (rs : List Nat) (r : Nat), r ≤ regX28 →
      (clobberCallerSavedAux rs r)[regX28 - r]? = rs[regX28 - r]? := by
    intro rs; induction rs with
    | nil => intro _ _; rfl
    | cons v rest ih =>
        intro r hle
        by_cases he : r = regX28
        · subst he; simp [clobberCallerSavedAux, isCallerSavedRegA64, regX17, regX28]
        · have hsub : regX28 - r = (regX28 - (r + 1)) + 1 := by
            have hr28 : r < 28 := Nat.lt_of_le_of_ne hle he
            show 28 - r = (28 - (r + 1)) + 1; omega
          rw [hsub]; simp only [clobberCallerSavedAux, List.getElem?_cons_succ]
          exact ih (r + 1) (Nat.lt_of_le_of_ne hle he)
  have hrr28 : ∀ {op rd rn rm},
      symStepRR nodes fplan (m.memSize > 0) false op rd rn rm sym = some (nodes', sym') →
      sym'.regs[regX28]? = sym.regs[regX28]? := by
    intro op rd rn rm hr
    unfold symStepRR at hr
    split at hr; · cases hr
    rename_i hbad
    have hok : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) false = true := by
      cases h' : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) false <;> simp [h'] at hbad ⊢
    split at hr; · cases hr
    split at hr; · cases hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨_, rfl⟩ := hr
    exact hwr _ _ _ (hw28 rd hok)
  have hld28 : ∀ {w s d rt rn},
      symStepMemLoad nodes fplan (m.memSize > 0) allowEffects false w s d rt rn sym = some (nodes', sym') →
      sym'.regs[regX28]? = sym.regs[regX28]? := by
    intro w s d rt rn hl
    unfold symStepMemLoad at hl
    split at hl; · cases hl
    rename_i hbad
    have hok : regWritable rt fplan.savedRegs (decide (m.memSize > 0)) false = true := by
      cases h' : regWritable rt fplan.savedRegs (decide (m.memSize > 0)) false <;> simp [h'] at hbad ⊢
    split at hl; · cases hl
    split at hl; · cases hl
    simp only [Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨_, rfl⟩ := hl
    exact hwr _ _ _ (hw28 rt hok)
  have hst28 : ∀ {w rt rn},
      symStepMemStore nodes (m.memSize > 0) allowEffects w rt rn sym = some (nodes', sym') →
      sym'.regs[regX28]? = sym.regs[regX28]? := fun hs => by
    unfold symStepMemStore at hs
    split at hs; · cases hs
    split at hs; · cases hs
    split at hs; · cases hs
    split at hs; · cases hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨_, rfl⟩ := hs
    rfl
  cases ins with
  | orrReg _ _ _ _ | andReg _ _ _ _ | eorReg _ _ _ _ | addReg _ _ _ _ | subReg _ _ _ _
  | lslv _ _ _ _ | lsrv _ _ _ _ | asrv _ _ _ _ => exact hrr28 h
  | addExtUxtw _ _ _ =>
      dsimp only [symStepInstr] at h; split at h; · cases h
      exact hrr28 h
  | movz _ rd _ _ =>
      dsimp only [symStepInstr] at h
      split at h; · cases h
      rename_i hbad
      have hok : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) false = true := by
        cases h' : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) false <;> simp [h'] at hbad ⊢
      split at h; · cases h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
      exact hwr _ _ _ (hw28 rd hok)
  | movk _ rd _ _ =>
      dsimp only [symStepInstr] at h
      split at h; · cases h
      rename_i hbad
      have hok : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) false = true := by
        cases h' : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) false <;> simp [h'] at hbad ⊢
      split at h; · cases h
      cases h1 : readSymReg nodes sym rd with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : isConstSym64 p1.1[p1.2]? with
          | none => simp [h2] at h
          | some _ =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
              exact hwr _ _ _ (hw28 rd hok)
  | subsReg _ _ rn rm =>
      dsimp only [symStepInstr] at h
      split at h; · cases h
      cases h1 : readSymReg nodes sym rn with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : readSymReg p1.1 sym rm with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
              rfl
  | csinc _ rd _ _ cond =>
      dsimp only [symStepInstr] at h
      split at h; · cases h
      split at h; · cases h
      rename_i hbad
      have hok : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) false = true := by
        cases h' : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) false <;> simp [h'] at hbad ⊢
      cases h1 : sym.flags with
      | none => simp [h1] at h
      | some cmp =>
          simp only [h1] at h
          cases h2 : condToCmpOp cmp.sf cond with
          | none => simp [h2] at h
          | some _ =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
              exact hwr _ _ _ (hw28 rd hok)
  | sbfm _ rd rn _ _ =>
      dsimp only [symStepInstr] at h
      split at h; · cases h
      rename_i hbad
      have hok : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) false = true := by
        cases h' : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) false <;> simp [h'] at hbad ⊢
      split at h; · cases h
      cases h1 : readSymReg nodes sym rn with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
          exact hwr _ _ _ (hw28 rd hok)
  | ldrb _ _ | ldrh _ _ | ldrW _ _ | ldrsbW _ _ | ldrshW _ _ | ldrsbX _ _ | ldrshX _ _ | ldrswX _ _ =>
      exact hld28 h
  | strb _ _ | strh _ _ | strW _ _ => exact hst28 h
  | ldrXImm rd rn imm12 =>
      dsimp only [symStepInstr] at h
      by_cases hsp : rn == regSp
      · simp only [hsp, ↓reduceIte] at h
        split at h; · cases h
        rename_i hbad
        have hok : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) false = true := by
          cases h' : regWritable rd fplan.savedRegs (decide (m.memSize > 0)) false <;> simp [h'] at hbad ⊢
        cases h2 : sym.spills[imm12.toNat]? with
        | none => simp [h2] at h
        | some v =>
            simp only [h2] at h
            by_cases hno : v == noSym
            · simp [hno] at h
            · simp only [hno, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              exact hwr _ _ _ (hw28 rd hok)
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · exact hld28 h
        · cases h
  | strXImm rt rn _ =>
      dsimp only [symStepInstr] at h
      by_cases hsp : rn == regSp
      · simp only [hsp, ↓reduceIte] at h
        cases h1 : readSymReg nodes sym rt with
        | none => simp [h1] at h
        | some p1 =>
            simp only [h1] at h
            split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; rfl
            · cases h
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · exact hst28 h
        · cases h
  | bl _ =>
      dsimp only [symStepInstr, symStepCall] at h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
      dsimp only
      rw [List.getElem?_set_ne (by decide)]
      exact hclob sym.regs 0 (by decide)
  | addImm _ _ _ _ | subImm _ _ _ _ | b _ | cbz _ _ _ | cbnz _ _ _ | ret =>
      simp [symStepInstr] at h

private theorem symExecRangeAux_preserves_x28
    {m : ModuleV2} {plan : AArch64Plan} {fplan : AArch64FuncPlan}
    {prog : List A64Instr} {allowEffects : Bool} (hMem : m.memSize > 0) :
    ∀ {fuel cur : Nat} {nodes nodes' : List Sym64} {sym sym' : SymMachState},
      symExecRangeAux m plan fplan prog allowEffects false fuel cur nodes sym = some (nodes', sym') →
      sym'.regs[regX28]? = sym.regs[regX28]?
  | 0, _, _, _, _, _, h => by simp [symExecRangeAux] at h; rw [← h.2]
  | fuel + 1, cur, nodes, nodes', sym, sym', h => by
      simp only [symExecRangeAux] at h
      cases hi : prog[cur]? with
      | none => simp [hi] at h
      | some ins =>
          simp only [hi] at h
          cases hs : symStepInstr nodes m plan fplan prog.length cur ins allowEffects false sym with
          | none => simp [hs] at h
          | some p =>
              simp only [hs] at h
              exact (symExecRangeAux_preserves_x28 hMem h).trans (symStepInstr_preserves_x28 hMem hs)

private theorem validateEdgeSlice_len_lt
    {nodes nOut : List Sym64} {m : ModuleV2} {plan : AArch64Plan}
    {fplan : AArch64FuncPlan} {prog : List A64Instr}
    {sliceStart sliceEnd target : Nat} {expectedSyms : List Nat} {st : SymMachState}
    (h : validateEdgeSlice nodes m plan fplan prog sliceStart sliceEnd target expectedSyms st = some nOut) :
    nOut.length < noSym := by
  unfold validateEdgeSlice at h; dsimp only at h
  cases htb : fplan.blocks[target]? with
  | none => simp [htb] at h
  | some tbp =>
      simp only [htb] at h
      split at h; · cases h
      cases hce : checkEdgeJump prog sliceStart sliceEnd tbp.startIdx with
      | mk moveEnd jumpOk =>
          simp only [hce] at h; split at h; · cases h
          cases hsr : symExecRange nodes m plan fplan prog sliceStart moveEnd false false st with
          | none => simp [hsr] at h
          | some p =>
              simp only [hsr] at h; split at h
              · rename_i hok
                simp only [Option.some.injEq] at h; subst h
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
                exact hok.1
              · cases h

private theorem validateEdgeSlice_ext_wf
    {ctx : ProgCtx64} {fplan : AArch64FuncPlan} {env : Sym64Env}
    {initSp : UInt64} {stackLo stackHi : Nat} {linMem : List UInt8}
    {nodes nOut : List Sym64}
    {sliceStart sliceEnd target : Nat} {expectedSyms : List Nat}
    {sym : SymMachState} {st : MachineState}
    (hSpAlign : initSp.toNat % 16 = 0)
    (hStackLo : stackLo ≤ initSp.toNat)
    (hStackHi : initSp.toNat + fplan.spillSlots * 8 ≤ stackHi)
    (hStackBound : stackHi ≤ 2 ^ 64)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length) stackLo stackHi)
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) stackLo stackHi)
    (hLinLen : linMem.length = ctx.m.memSize)
    (hWf : Sym64Wf nodes)
    (hRel : SymMachRel nodes env fplan initSp sym st)
    (hCode : CodeLoaded st.mem ctx.basePc ctx.codeBytes)
    (hLin : LinearMemLoaded st.mem ctx.memBase linMem)
    (h : validateEdgeSlice nodes ctx.m ctx.plan fplan ctx.prog sliceStart sliceEnd target expectedSyms sym = some nOut) :
    ArenaExtends nodes nOut ∧ Sym64Wf nOut ∧ nOut.length < noSym := by
  have hLen := validateEdgeSlice_len_lt h
  unfold validateEdgeSlice at h; dsimp only at h
  cases htb : fplan.blocks[target]? with
  | none => simp [htb] at h
  | some tbp =>
      simp only [htb] at h
      split at h; · cases h
      cases hce : checkEdgeJump ctx.prog sliceStart sliceEnd tbp.startIdx with
      | mk moveEnd jumpOk =>
          simp only [hce] at h; split at h; · cases h
          cases hsr : symExecRange nodes ctx.m ctx.plan fplan ctx.prog sliceStart moveEnd false false sym with
          | none => simp [hsr] at h
          | some p =>
              simp only [hsr] at h; split at h
              · simp only [Option.some.injEq] at h; subst h
                unfold symExecRange at hsr
                let stFake : MachineState := { st with pc := ctx.basePc + UInt64.ofNat (sliceStart * 4) }
                have hRelFake : SymMachRel nodes env fplan initSp sym stFake :=
                  ⟨hRel.regsLen, hRel.spillsLen, hRel.spEq, hRel.lrNone,
                   hRel.regRel, hRel.spillRel, hRel.flagsRel⟩
                obtain ⟨_, _, _, _, hAe, hWfOut, _, _, _, _, _, _, _⟩ :=
                  symExecRangeAux_sound_noEff hLinLen hSpAlign hStackLo hStackHi hStackBound hCodeStack hMemStack
                    hWf hRelFake rfl hCode hLin hsr
                exact ⟨hAe, hWfOut, hLen⟩
              · cases h

private theorem validateEdgeSlice_sound
    {ctx : ProgCtx64} {fplan : AArch64FuncPlan} {env : Sym64Env}
    {initSp : UInt64} {stackLo stackHi : Nat} {linMem : List UInt8}
    {sliceStart sliceEnd target : Nat} {tbp : AArch64BlockPlan}
    {nodes nEnd : List Sym64} {expSyms : List Nat} {vals : List UInt64}
    {sym : SymMachState} {st : MachineState}
    (hSpAlign : initSp.toNat % 16 = 0)
    (hStackLo : stackLo ≤ initSp.toNat)
    (hStackHi : initSp.toNat + fplan.spillSlots * 8 ≤ stackHi)
    (hStackBound : stackHi ≤ 2 ^ 64)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length) stackLo stackHi)
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) stackLo stackHi)
    (hLinLen : linMem.length = ctx.m.memSize)
    (hWf : Sym64Wf nodes)
    (hRel : SymMachRel nodes env fplan initSp sym st)
    (hTbp : fplan.blocks[target]? = some tbp)
    (hTbpValid : ∀ loc ∈ tbp.paramLocs, checkLocValid loc fplan (ctx.m.memSize > 0) = true)
    (hTbpEnd : tbp.startIdx ≤ ctx.prog.length)
    (hVal : validateEdgeSlice nodes ctx.m ctx.plan fplan ctx.prog sliceStart sliceEnd target expSyms sym = some nEnd)
    (hPc : st.pc = ctx.basePc + UInt64.ofNat (sliceStart * 4))
    (hCode : CodeLoaded st.mem ctx.basePc ctx.codeBytes)
    (hLin : LinearMemLoaded st.mem ctx.memBase linMem)
    (hExpLen : expSyms.length = vals.length)
    (hExpEv : ∀ (j s : Nat) (v : UInt64), expSyms[j]? = some s → vals[j]? = some v → evalSym64 env nodes s = some v) :
    ∃ (steps : Nat) (st' : MachineState),
      runStepsUnified steps st = .ok st' ∧
      (∀ k, k < steps → ∀ s, runStepsUnified k st = .ok s →
        ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
      (∀ k, k ≤ steps → ∀ s, runStepsUnified k st = .ok s →
        CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
        MemEqOutside2 s.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
      st'.pc = ctx.basePc + UInt64.ofNat (tbp.startIdx * 4) ∧
      st'.sp = initSp ∧
      CodeLoaded st'.mem ctx.basePc ctx.codeBytes ∧
      LinearMemLoaded st'.mem ctx.memBase linMem ∧
      MemEqOutside2 st'.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
      LocsLoadedA64 fplan initSp st' tbp.paramLocs vals ∧
      (∀ r, r ≠ regFp → r ≠ regLr →
        (isCalleeSavedRegA64 r = true → fplan.savedRegs.contains r = false → readRegZr st' r = readRegZr st r)) ∧
      readRegZr st' regFp = readRegZr st regFp ∧
      (∀ sId v, ctx.m.memSize > 0 → sym.regs[regX28]? = some sId → sId ≠ noSym →
        evalSym64 env nodes sId = some v → readRegZr st' regX28 = v) := by
  unfold validateEdgeSlice at hVal; simp only [hTbp] at hVal
  split at hVal; · cases hVal
  rename_i hbounds
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hbounds
  obtain ⟨hLe, hEndLe⟩ := hbounds
  cases hce : checkEdgeJump ctx.prog sliceStart sliceEnd tbp.startIdx with
  | mk moveEnd jumpOk =>
      simp only [hce] at hVal
      split at hVal; · cases hVal
      rename_i hjok
      have hjokT : jumpOk = true := by cases jumpOk <;> simp at hjok ⊢
      subst hjokT
      cases hrng : symExecRange nodes ctx.m ctx.plan fplan ctx.prog sliceStart moveEnd false false sym with
      | none => simp [hrng] at hVal
      | some p =>
          simp only [hrng] at hVal
          split at hVal; rotate_left; cases hVal
          rename_i hok2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok2
          have hmoveLe : sliceStart ≤ moveEnd ∧ moveEnd ≤ sliceEnd := by
            unfold checkEdgeJump at hce
            split at hce
            · cases hl : ctx.prog[sliceEnd - 1]? with
              | none => simp [hl] at hce
              | some ins =>
                  simp only [hl] at hce
                  cases hb : asBImm26 ins with
                  | none => simp [hb] at hce; omega
                  | some imm26 => simp [hb] at hce; omega
            · simp at hce; omega
          unfold symExecRange at hrng
          obtain ⟨st1, hRun1, hPcIn1, hInv1, hPc1', hSp1, hAe1, hWf1, hRel1, hCode1, hLin1, hEq1, _, hCs1, hFp1⟩ :=
            symExecRangeAux_sound_noEff_inv hLinLen hSpAlign hStackLo hStackHi hStackBound hCodeStack hMemStack
              hWf hRel hPc hCode hLin hrng
          have hPc1 : st1.pc = ctx.basePc + UInt64.ofNat (moveEnd * 4) := by
            rwa [show sliceStart + (moveEnd - sliceStart) = moveEnd by omega] at hPc1'
          have hLocs1 : LocsLoadedA64 fplan initSp st1 tbp.paramLocs vals :=
            checkLocsMatchSyms_sound hRel1 hTbpValid hok2.2 hExpLen
              (fun j s v hs hv => evalSym64_ext env hAe1 (hExpEv j s v hs hv))
          have hStepToTgt : ∃ jSteps st2,
              runStepsUnified jSteps st1 = .ok st2 ∧
              (∀ k, k < jSteps → ∀ s, runStepsUnified k st1 = .ok s →
                ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
              (∀ k, k ≤ jSteps → ∀ s, runStepsUnified k st1 = .ok s →
                CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
                MemEqOutside2 s.mem st1.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
              st2.pc = ctx.basePc + UInt64.ofNat (tbp.startIdx * 4) ∧
              st2.sp = st1.sp ∧ st2.regs = st1.regs ∧ st2.mem = st1.mem := by
            unfold checkEdgeJump at hce
            by_cases hgt : sliceEnd > sliceStart
            · simp only [hgt, ↓reduceIte] at hce
              cases hl : ctx.prog[sliceEnd - 1]? with
              | none => simp [hl] at hce
              | some ins =>
                  simp only [hl] at hce
                  cases hb : asBImm26 ins with
                  | none =>
                      simp only [hb, Prod.mk.injEq, beq_iff_eq] at hce
                      exact ⟨0, st1, rfl, fun _ hk => by omega,
                        fun k hk s hr => by
                          have : k = 0 := by omega
                          subst this; simp [runStepsUnified] at hr; subst hr
                          exact ⟨hCode1, memEqOutside2_refl _ _ _ _ _⟩,
                        by
              rw [hPc1]
              have hdst' : sliceEnd = tbp.startIdx := hce.2
              have hmE' : sliceEnd = moveEnd := hce.1
              rw [← hmE', hdst'], rfl, rfl, rfl⟩
                  | some imm26 =>
                      simp only [hb, Prod.mk.injEq, beq_iff_eq] at hce
                      obtain ⟨hmE, hdst⟩ := hce; subst hmE
                      cases ins with
                      | b imm26 =>
                          simp only [asBImm26, Option.some.injEq] at hb; subst hb
                          have hstepU := ctx.stepUnified_at hCode1 hPc1 hl
                          have hlen4 := ctx.prog_len_mul4
                          have htgtLe : (UInt64.ofNat (sliceEnd - 1) + sext26 imm26).toNat ≤ ctx.prog.length := by
                            rw [hdst]; exact hTbpEnd
                          have hPcT := u64_shift2_pc_eq (basePc := ctx.basePc) (by omega) (by have := ctx.hBaseBound; omega) htgtLe
                          have hAl : (st1.pc + (sext26 imm26 <<< 2)).toNat % 4 = 0 := by
                            have hle4 : tbp.startIdx * 4 ≤ ctx.codeBytes.length := by
                              rw [← hlen4]; exact Nat.mul_le_mul_right 4 hTbpEnd
                            rw [hPc1, hPcT, hdst, UInt64.toNat_add, show (UInt64.ofNat (tbp.startIdx * 4)).toNat = (tbp.startIdx * 4) % 2 ^ 64 from rfl]
                            have := ctx.hBaseAlign; omega
                          let st2 : MachineState := { st1 with pc := st1.pc + (sext26 imm26 <<< 2), steps := st1.steps + 1 }
                          have hsi : stepInstr st1 (.b imm26) = .ok st2 := by
                            dsimp only [stepInstr]
                            have hbEq : ((st1.pc + (sext26 imm26 <<< 2)).toNat % 4 == 0) = true := by
                              rw [beq_iff_eq]; exact hAl
                            rw [hbEq]; rfl
                          have hPcIn1' : ctx.basePc.toNat ≤ st1.pc.toNat ∧ st1.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length := by
                            rw [hPc1, u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]; omega
                          exact ⟨1, st2, by simp [runStepsUnified, hstepU, hsi],
                            fun k hk s hr => by
                              have : k = 0 := by omega
                              subst this; simp [runStepsUnified] at hr; subst hr; exact hPcIn1',
                            fun k hk s hr => by
                              cases k with
                              | zero => simp [runStepsUnified] at hr; subst hr; exact ⟨hCode1, memEqOutside2_refl _ _ _ _ _⟩
                              | succ j =>
                                  have : j = 0 := by omega
                                  subst this; simp [runStepsUnified, hstepU, hsi] at hr; subst hr
                                  exact ⟨hCode1, memEqOutside2_refl _ _ _ _ _⟩,
                            by dsimp only [st2]; rw [hPc1, hPcT, hdst], rfl, rfl, rfl⟩
                      | _ => simp [asBImm26] at hb
            · simp only [hgt, ↓reduceIte, Prod.mk.injEq, beq_iff_eq] at hce
              exact ⟨0, st1, rfl, fun _ hk => by omega,
                fun k hk s hr => by
                  have : k = 0 := by omega
                  subst this; simp [runStepsUnified] at hr; subst hr
                  exact ⟨hCode1, memEqOutside2_refl _ _ _ _ _⟩,
                by
                  rw [hPc1]; congr 2; rw [hce.1.symm.trans hce.2], rfl, rfl, rfl⟩
          obtain ⟨jSteps, st2, hRun2, hPcIn2, hInv2, hPc2, hSp2, hRegs2, hMem2⟩ := hStepToTgt
          refine ⟨(moveEnd - sliceStart) + jSteps, st2,
            by rw [runStepsUnified_add (moveEnd - sliceStart) jSteps st st1 hRun1]; exact hRun2,
            fun k hk s hr => by
              by_cases hlt1 : k < moveEnd - sliceStart
              · exact hPcIn1 k hlt1 s hr
              · have hsub := runStepsUnified_add (moveEnd - sliceStart) (k - (moveEnd - sliceStart)) st st1 hRun1
                rw [show (moveEnd - sliceStart) + (k - (moveEnd - sliceStart)) = k by omega] at hsub
                rw [hsub] at hr; exact hPcIn2 (k - (moveEnd - sliceStart)) (by omega) s hr,
            fun k hk s hr => by
              by_cases hle1 : k ≤ moveEnd - sliceStart
              · exact hInv1 k hle1 s hr
              · have hsub := runStepsUnified_add (moveEnd - sliceStart) (k - (moveEnd - sliceStart)) st st1 hRun1
                rw [show (moveEnd - sliceStart) + (k - (moveEnd - sliceStart)) = k by omega] at hsub
                rw [hsub] at hr
                obtain ⟨hck, heqk⟩ := hInv2 (k - (moveEnd - sliceStart)) (by omega) s hr
                exact ⟨hck, memEqOutside2_trans heqk hEq1⟩,
            hPc2, hSp2.trans hSp1, by rwa [hMem2], by rwa [hMem2], by rwa [hMem2],
            ⟨hLocs1.1, fun j l v hl hv => by
              have h := hLocs1.2 j l v hl hv
              cases l with
              | reg64 r => simpa [readRegZr, hRegs2] using h
              | spill64 sp => simpa [hMem2] using h⟩,
            fun r hfp hlr hcs hnc => by simpa [readRegZr, hRegs2] using hCs1 r hfp hlr hcs hnc,
            by simpa [readRegZr, hRegs2] using hFp1,
            fun sId v hm hs hne hev => by
              have hpr := symExecRangeAux_preserves_x28 hm hrng
              rw [hs] at hpr
              obtain ⟨v', hv', hr'⟩ := hRel1.regRel regX28 (by decide) sId hpr hne (by decide) (by decide) (by decide)
              have hev1 := evalSym64_ext env hAe1 hev
              rw [hev1] at hv'; cases Option.some.inj hv'
              simpa [readRegZr, hRegs2] using hr'⟩

private theorem validateFunctionV2_go_mem {m : ModuleV2} {f : FunctionV2} :
    ∀ (bs : List BlockV2) (defG : List Bool),
      validateFunctionV2.go m f bs defG = true →
      ∀ b ∈ bs, ∃ d0 d1, validateSingleBlockV2 m f b d0 = some d1
  | [], _, _, _, hm => by cases hm
  | b0 :: bs, defG, h, b, hm => by
      unfold validateFunctionV2.go at h
      cases hs : validateSingleBlockV2 m f b0 defG with
      | none => simp [hs] at h
      | some defG' =>
          simp only [hs] at h
          rcases List.mem_cons.mp hm with rfl | ht
          · exact ⟨defG, defG', hs⟩
          · exact validateFunctionV2_go_mem bs defG' h b ht

private theorem validateBlockInstrs_cons_tail {m : ModuleV2} {f : FunctionV2}
    {hd : InstrV2} {tl : List InstrV2} {dg db dg' db' : List Bool}
    (hv : validateBlockInstrs m f (hd :: tl) dg db = some (dg', db')) :
    ∃ dg1 db1, validateBlockInstrs m f tl dg1 db1 = some (dg', db') ∧ db1.length = db.length := by
  simp only [validateBlockInstrs] at hv
  split at hv; · cases hv
  cases hd with
  | const dst ty _ =>
      dsimp only at hv
      split at hv
      · split at hv
        · exact ⟨_, _, hv, List.length_set⟩
        · cases hv
      · cases hv
  | copy dst src =>
      dsimp only at hv
      split at hv
      · split at hv
        · exact ⟨_, _, hv, List.length_set⟩
        · cases hv
      · cases hv
  | binary dst op opTy lhs rhs =>
      dsimp only at hv
      split at hv
      · split at hv
        · exact ⟨_, _, hv, List.length_set⟩
        · cases hv
      · cases hv
  | cast dst op srcTy dstTy src =>
      dsimp only at hv
      split at hv
      · split at hv
        · exact ⟨_, _, hv, List.length_set⟩
        · cases hv
      · cases hv
  | load dst width _ dstTy addr =>
      dsimp only at hv
      split at hv; · cases hv
      split at hv
      · split at hv
        · exact ⟨_, _, hv, List.length_set⟩
        · cases hv
      · cases hv
  | store width addr val =>
      dsimp only at hv
      split at hv; · cases hv
      split at hv
      · split at hv
        · exact ⟨_, _, hv, rfl⟩
        · cases hv
      · cases hv
  | call dst callee args =>
      dsimp only at hv
      split at hv
      · split at hv
        · exact ⟨_, _, hv, List.length_set⟩
        · cases hv
      · cases hv

private theorem validateBlockInstrs_length {m : ModuleV2} {f : FunctionV2} :
    ∀ {instrs : List InstrV2} {dg db dg' db' : List Bool},
      validateBlockInstrs m f instrs dg db = some (dg', db') →
      db'.length = db.length
  | [], _, _, _, _, hv => by simp [validateBlockInstrs] at hv; rw [← hv.2]
  | _ :: _, _, _, _, _, hv => by
      obtain ⟨_, _, htl, hlen⟩ := validateBlockInstrs_cons_tail hv
      exact (validateBlockInstrs_length htl).trans hlen

private theorem progCtx_block_callArgTy (ctx : ProgCtx64) {fi bi : Nat} {f : FunctionV2} {b : BlockV2}
    (hf : ctx.m.functions[fi]? = some f) (hb : f.blocks[bi]? = some b) :
    ∀ callee dst args, .call dst callee args ∈ b.instrs →
    ∀ cf cb0, ctx.m.functions[callee]? = some cf → cf.blocks[0]? = some cb0 →
    ∀ (j a p : Nat), args[j]? = some a → cb0.params[j]? = some p → ∃ ty, f.valueTypes[a]? = some ty ∧ cf.valueTypes[p]? = some ty := by
  have hMod := ctx.hValMod
  unfold validateModuleV2 at hMod; simp only [Bool.and_eq_true] at hMod
  have hvf : validateFunctionV2 ctx.m f = true := List.all_eq_true.mp hMod.2 f (List.mem_of_getElem? hf)
  unfold validateFunctionV2 at hvf
  split at hvf; · cases hvf
  cases hb0 : f.blocks[0]? with
  | none => simp [hb0] at hvf
  | some b0 =>
      simp only [hb0] at hvf; split at hvf; · cases hvf
      obtain ⟨d0, d1, hvb⟩ := validateFunctionV2_go_mem f.blocks _ hvf b (List.mem_of_getElem? hb)
      unfold validateSingleBlockV2 at hvb; dsimp only at hvb
      cases hp : validateBlockParams f.valueTypes.length b.params d0 (List.replicate f.valueTypes.length false) with
      | none => simp [hp] at hvb
      | some pp =>
          simp only [hp] at hvb
          cases hi : validateBlockInstrs ctx.m f b.instrs pp.1 pp.2 with
          | none => simp [hi] at hvb
          | some pd =>
              have hgo : ∀ {instrs : List InstrV2} {dg db dg' db' : List Bool},
                  validateBlockInstrs ctx.m f instrs dg db = some (dg', db') →
                  ∀ callee dst args, .call dst callee args ∈ instrs →
                  ∀ cf cb0, ctx.m.functions[callee]? = some cf → cf.blocks[0]? = some cb0 →
                  ∀ (j a p : Nat), args[j]? = some a → cb0.params[j]? = some p → ∃ ty, f.valueTypes[a]? = some ty ∧ cf.valueTypes[p]? = some ty := by
                intro instrs; induction instrs with
                | nil => simp
                | cons hd tl ih =>
                    intro dg db dg' db' hv c d a hm cf cb0 hcf hcb0 j arg param harg hpar
                    rcases List.mem_cons.mp hm with he | ht
                    · subst he
                      simp only [validateBlockInstrs] at hv
                      split at hv; · cases hv
                      cases hd1 : dg[d]? with
                      | none => simp [hd1] at hv
                      | some b' => cases b' with | true => simp [hd1] at hv | false =>
                        simp only [hd1] at hv
                        split at hv; rotate_left; cases hv
                        rename_i hcc
                        unfold checkCallArgs at hcc; simp only [hcf] at hcc
                        cases hdt : f.valueTypes[d]? with
                        | none => simp [hdt] at hcc
                        | some dt =>
                            simp only [hdt, hcb0, Bool.and_eq_true] at hcc
                            have hmem : (arg, param) ∈ a.zip cb0.params := by
                              have h1 : (a.zip cb0.params)[j]? = some (arg, param) := by
                                rw [List.zip, List.getElem?_zipWith, harg, hpar]
                              exact List.mem_of_getElem? h1
                            have hp := List.all_eq_true.mp hcc.2 (arg, param) hmem
                            cases hdb' : db[arg]? with
                            | none => simp [hdb'] at hp
                            | some bb => cases bb with | false => simp [hdb'] at hp | true =>
                              cases hta : f.valueTypes[arg]? with
                              | none => simp [hdb', hta] at hp
                              | some ta =>
                                  cases htp : cf.valueTypes[param]? with
                                  | none => simp [hdb', hta, htp] at hp
                                  | some tp =>
                                      simp only [hdb', hta, htp, beq_iff_eq] at hp
                                      subst hp; exact ⟨ta, rfl, rfl⟩
                    · obtain ⟨_, _, htl, _⟩ := validateBlockInstrs_cons_tail hv
                      exact ih htl c d a ht cf cb0 hcf hcb0 j arg param harg hpar
              exact hgo hi

private theorem progCtx_block_props (ctx : ProgCtx64) {fi bi : Nat} {f : FunctionV2} {b : BlockV2}
    (hf : ctx.m.functions[fi]? = some f) (hb : f.blocks[bi]? = some b) :
    (∀ ins ∈ b.instrs, InstrWfA64 f ins) ∧
    (∀ callee dst args, .call dst callee args ∈ b.instrs →
      ∀ cf, ctx.m.functions[callee]? = some cf → f.valueTypes[dst]? = some cf.retTy) ∧
    (∀ val, b.term = .ret val → f.valueTypes[val]? = some f.retTy) ∧
    (∀ c tt ta et ea, b.term = .brIf c tt ta et ea → ∃ ty, f.valueTypes[c]? = some ty) := by
  have hMod := ctx.hValMod
  unfold validateModuleV2 at hMod; simp only [Bool.and_eq_true] at hMod
  have hvf : validateFunctionV2 ctx.m f = true := List.all_eq_true.mp hMod.2 f (List.mem_of_getElem? hf)
  unfold validateFunctionV2 at hvf
  split at hvf; · cases hvf
  cases hb0 : f.blocks[0]? with
  | none => simp [hb0] at hvf
  | some b0 =>
      simp only [hb0] at hvf; split at hvf; · cases hvf
      obtain ⟨d0, d1, hvb⟩ := validateFunctionV2_go_mem f.blocks _ hvf b (List.mem_of_getElem? hb)
      unfold validateSingleBlockV2 at hvb; dsimp only at hvb
      cases hp : validateBlockParams f.valueTypes.length b.params d0 (List.replicate f.valueTypes.length false) with
      | none => simp [hp] at hvb
      | some pp =>
          simp only [hp] at hvb
          cases hi : validateBlockInstrs ctx.m f b.instrs pp.1 pp.2 with
          | none => simp [hi] at hvb
          | some pd =>
              simp only [hi] at hvb
              have hwf := validateBlockInstrs_wf hi
              have hcallTy : ∀ {instrs : List InstrV2} {dg db dg' db' : List Bool},
                  validateBlockInstrs ctx.m f instrs dg db = some (dg', db') →
                  ∀ callee dst args, .call dst callee args ∈ instrs →
                  ∀ cf, ctx.m.functions[callee]? = some cf → f.valueTypes[dst]? = some cf.retTy := by
                intro instrs
                induction instrs with
                | nil => simp
                | cons hd tl ih =>
                    intro dg db dg' db' hv c d a hm cf hcf
                    rcases List.mem_cons.mp hm with he | ht
                    · subst he
                      simp only [validateBlockInstrs] at hv
                      split at hv; · cases hv
                      cases hd1 : dg[d]? with
                      | none => simp [hd1] at hv
                      | some b' => cases b' with | true => simp [hd1] at hv | false =>
                        simp only [hd1] at hv
                        split at hv; rotate_left; cases hv
                        rename_i hcc
                        unfold checkCallArgs at hcc; simp only [hcf] at hcc
                        cases hdt : f.valueTypes[d]? with
                        | none => simp [hdt] at hcc
                        | some dt =>
                            simp only [hdt] at hcc
                            cases hcb0 : cf.blocks[0]? with
                            | none => simp [hcb0] at hcc
                            | some _ =>
                                simp only [hcb0, Bool.and_eq_true, beq_iff_eq] at hcc
                                exact hdt ▸ congrArg some hcc.1.2
                    · obtain ⟨_, _, htl, _⟩ := validateBlockInstrs_cons_tail hv
                      exact ih htl c d a ht cf hcf
              cases ht : b.term with
              | trap =>
                  refine ⟨hwf, hcallTy hi, (fun _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩
              | ret v =>
                  simp only [ht] at hvb
                  split at hvb; rotate_left; · cases hvb
                  rename_i htermOk
                  simp only [Bool.and_eq_true, beq_iff_eq] at htermOk
                  refine ⟨hwf, hcallTy hi, (fun val h => by cases h; exact htermOk.2), (fun _ _ _ _ _ h => by cases h)⟩
              | jump target args =>
                  refine ⟨hwf, hcallTy hi, (fun _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩
              | brIf c tt ta et ea =>
                  simp only [ht] at hvb
                  split at hvb; rotate_left; · cases hvb
                  rename_i htermOk
                  simp only [Bool.and_eq_true, beq_iff_eq] at htermOk
                  refine ⟨hwf, hcallTy hi, (fun _ h => by cases h), (fun c' tt' ta' et' ea' h => ?_)⟩
                  cases h
                  have hdef : pd.2[c]? = some true := htermOk.1.1
                  have hplen : ∀ {ps : List Nat} {dg db dg1 db1 : List Bool},
                      db.length = f.valueTypes.length →
                      validateBlockParams f.valueTypes.length ps dg db = some (dg1, db1) →
                      db1.length = f.valueTypes.length := by
                    intro ps; induction ps with
                    | nil => intro _ _ _ _ hl hv; simp [validateBlockParams] at hv; rwa [← hv.2]
                    | cons p ps ih =>
                        intro dg db dg1 db1 hl hv; simp only [validateBlockParams] at hv
                        split at hv; · cases hv
                        cases hd : dg[p]? with
                        | none => simp [hd] at hv
                        | some b' => cases b' with | true => simp [hd] at hv | false =>
                          simp only [hd] at hv; exact ih (by simp [hl]) hv
                  have hlt : c < f.valueTypes.length := by
                    rw [← (validateBlockInstrs_length hi).trans (hplen (List.length_replicate ..) hp)]
                    exact lt_length_of_getElem?_some hdef
                  exact ⟨f.valueTypes[c], List.getElem?_eq_getElem hlt⟩

private theorem bindParams_env_masked {n : Nat} {vts : List IntTy} {ps : List Nat}
    {vals env : List UInt64} (hbp : bindParams n vts ps vals = .ok env) :
    ∀ (id : Nat) (ty : IntTy) (v : UInt64), vts[id]? = some ty → env[id]? = some v → maskVal ty v = v := by
  unfold bindParams at hbp; split at hbp; · cases hbp
  have go : ∀ (ps : List Nat) (vals acc env : List UInt64),
      bindParams.go vts ps vals acc = .ok env →
      (∀ (id : Nat) (ty : IntTy) (v : UInt64), vts[id]? = some ty → acc[id]? = some v → maskVal ty v = v) →
      ∀ (id : Nat) (ty : IntTy) (v : UInt64), vts[id]? = some ty → env[id]? = some v → maskVal ty v = v := by
    intro ps; induction ps with
    | nil =>
        intro vals acc env h hacc
        cases vals with
        | nil => simp [bindParams.go] at h; subst h; exact hacc
        | cons _ _ => simp [bindParams.go] at h
    | cons p rest ih =>
        intro vals acc env h hacc
        cases vals with
        | nil => simp [bindParams.go] at h
        | cons v vs =>
            simp only [bindParams.go] at h
            split at h; rotate_left; cases h
            cases hty : vts[p]? with
            | none => simp [hty] at h
            | some tyP =>
                simp only [hty] at h
                refine ih vs (acc.set p (maskVal tyP v)) env h ?_
                intro id ty val htyId hvalId
                by_cases he : id = p
                · subst he
                  rw [hty] at htyId; cases Option.some.inj htyId
                  rw [List.getElem?_eq_getElem (by rw [List.length_set]; omega)] at hvalId
                  simp only [List.getElem_set_self] at hvalId; cases Option.some.inj hvalId
                  exact maskVal_idemp tyP v
                · rw [List.getElem?_set_ne (Ne.symm he)] at hvalId
                  exact hacc id ty val htyId hvalId
  exact go ps vals (List.replicate n 0) env hbp (fun id ty v _ hv => by
    have : v = 0 := by
      simp only [List.getElem?_replicate] at hv
      split at hv
      · exact (Option.some.inj hv).symm
      · cases hv
    subst this; unfold maskVal; simp)

private theorem validateFuncPrologue_sound
    {ctx : ProgCtx64} {fi : Nat} {f : FunctionV2} {fplan : AArch64FuncPlan} {b0 : BlockV2}
    {args : List UInt64} {initMem : List UInt8} {st0 : MachineState} {stackBudget : Nat}
    (_hf : ctx.m.functions[fi]? = some f)
    (_hfp : ctx.plan.funcs[fi]? = some fplan)
    (hb0 : f.blocks[0]? = some b0)
    (hPro : validateFuncPrologue ctx.m ctx.plan f fplan ctx.prog = true)
    (hBlocks : validateFuncBlocksA64Aux ctx.m ctx.plan f fplan ctx.prog f.blocks.length 0 = true)
    (hArgsLen : args.length = b0.params.length)
    (hLinLen : initMem.length = ctx.m.memSize)
    (hSpAlign : st0.sp.toNat % 16 = 0)
    (hBudgetLe : stackBudget ≤ st0.sp.toNat)
    (hFrameLe : fplan.frameBytes ≤ stackBudget)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hCode : CodeLoaded st0.mem ctx.basePc ctx.codeBytes)
    (hLin : LinearMemLoaded st0.mem ctx.memBase initMem)
    (hPc0 : st0.pc = ctx.basePc + UInt64.ofNat (fplan.entryIdx * 4))
    (hX0 : ctx.m.memSize > 0 → readRegZr st0 regX0 = ctx.memBase)
    (hArgs : ∀ (k : Nat) (v : UInt64), args[k]? = some v →
      readRegZr st0 ((if ctx.m.memSize > 0 then regX1 else regX0) + k) = v) :
    ∃ (bp0 : AArch64BlockPlan) (initSp : UInt64) (steps : Nat) (st1 : MachineState),
      fplan.blocks[0]? = some bp0 ∧
      initSp = st0.sp - UInt64.ofNat fplan.frameBytes ∧
      initSp.toNat % 16 = 0 ∧
      initSp.toNat + fplan.frameBytes = st0.sp.toNat ∧
      st0.sp.toNat - stackBudget ≤ initSp.toNat ∧
      runStepsUnified steps st0 = .ok st1 ∧
      (∀ k, k < steps → ∀ s, runStepsUnified k st0 = .ok s →
        ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
      (∀ k, k ≤ steps → ∀ s, runStepsUnified k st0 = .ok s →
        CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
        MemEqOutside2 s.mem st0.mem (st0.sp.toNat - stackBudget) st0.sp.toNat
          ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
      st1.pc = ctx.basePc + UInt64.ofNat (bp0.startIdx * 4) ∧
      st1.sp = initSp ∧
      CodeLoaded st1.mem ctx.basePc ctx.codeBytes ∧
      LinearMemLoaded st1.mem ctx.memBase initMem ∧
      MemEqOutside2 st1.mem st0.mem (st0.sp.toNat - stackBudget) st0.sp.toNat
        ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
      (ctx.m.memSize > 0 → readRegZr st1 regX28 = ctx.memBase) ∧
      LocsLoadedA64 fplan initSp st1 bp0.paramLocs args ∧
      readDWordLE st1.mem (initSp + UInt64.ofNat (fplan.frameBytes - 16)) = some (readRegZr st0 regFp) ∧
      readDWordLE st1.mem (initSp + UInt64.ofNat (fplan.frameBytes - 8)) = some (readRegZr st0 regLr) ∧
      (∀ k r, fplan.savedRegs[k]? = some r →
        readDWordLE st1.mem (initSp + UInt64.ofNat (fplan.frameBytes - 24 - k * 8)) = some (readRegZr st0 r)) ∧
      (∀ r, isCalleeSavedRegA64 r = true → fplan.savedRegs.contains r = false →
        readRegZr st1 r = readRegZr st0 r) ∧
      readRegZr st1 regFp = readRegZr st0 regFp := by
  obtain ⟨hFbLo, hFbHi, hFbAl, hSrv, hx28Mem, hSpFit, hBlen,
    b0', bp0, hb0', hbp0, hpaNo, hpaMax, hEntLe, hB0Le,
    i0, i1, i2, hi0, hi1, hi2, he0, he1, he2, hsaves, n2, sym1, hsym, hx28Sym, hn2Lt, hLocsChk⟩ :=
    validateFuncPrologue_extract hPro
  rw [hb0] at hb0'; cases Option.some.inj hb0'
  obtain ⟨hSavedCs, _⟩ := checkSavedRegsValid_spec hSrv
  have hlen4 := ctx.prog_len_mul4
  have hB0Val : validateSingleAArch64Block ctx.m ctx.plan f fplan ctx.prog 0 = true :=
    validateFuncBlocksA64Aux_get hBlocks (Nat.zero_le _) (by
      have := lt_length_of_getElem?_some hb0; omega)
  have hBp0Valid := validateSingleAArch64Block_get_paramLocs_valid hB0Val hbp0
  let initSp := st0.sp - UInt64.ofNat fplan.frameBytes
  have hInitSpNat : initSp.toNat = st0.sp.toNat - fplan.frameBytes := u64_sub_ofNat_toNat (by omega)
  have hInitSpAl : initSp.toNat % 16 = 0 := by rw [hInitSpNat]; omega
  have hStackLo' : st0.sp.toNat - stackBudget ≤ initSp.toNat := by omega
  have hStackBound : st0.sp.toNat ≤ 2 ^ 64 := Nat.le_of_lt st0.sp.toBitVec.isLt
  -- Decode the 3 fixed prologue instructions
  have hwf0 : wfA64Instr (.subImm true regSp regSp (UInt16.ofNat fplan.frameBytes)) = true := by
    simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq, regSp]
    exact ⟨⟨by decide, by decide⟩, by change fplan.frameBytes % 2 ^ 16 < 4096; omega⟩
  have hwf1 : wfA64Instr (.strXImm regFp regSp (UInt16.ofNat ((fplan.frameBytes - 16) / 8))) = true := by
    simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq, regFp, regSp]
    exact ⟨⟨by decide, by decide⟩, by change ((fplan.frameBytes - 16) / 8) % 2 ^ 16 < 4096; omega⟩
  have hwf2 : wfA64Instr (.strXImm regLr regSp (UInt16.ofNat ((fplan.frameBytes - 8) / 8))) = true := by
    simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq, regLr, regSp]
    exact ⟨⟨by decide, by decide⟩, by change ((fplan.frameBytes - 8) / 8) % 2 ^ 16 < 4096; omega⟩
  have hi0Eq := instr_eq_of_encode_eq hi0 he0 hwf0; subst hi0Eq
  have hi1Eq := instr_eq_of_encode_eq hi1 he1 hwf1; subst hi1Eq
  have hi2Eq := instr_eq_of_encode_eq hi2 he2 hwf2; subst hi2Eq
  -- Execute step 0: sub sp, sp, #frameBytes
  let stA : MachineState := { st0 with sp := initSp, pc := st0.pc + 4, steps := st0.steps + 1 }
  have hstepU0 := ctx.stepUnified_at hCode hPc0 hi0
  have hsi0 : stepInstr st0 (.subImm true regSp regSp (UInt16.ofNat fplan.frameBytes)) = .ok stA := by
    unfold stepInstr
    have hfImm : (UInt16.ofNat fplan.frameBytes).toUInt64 = UInt64.ofNat fplan.frameBytes := by
      apply UInt64.toNat_inj.mp; simp [UInt16.toUInt64]; omega
    simp only [readRegSp, writeRegSp, maskSf, regSp, beq_self_eq_true, ↓reduceIte, hfImm, stA, initSp]
  have hPcA : stA.pc = ctx.basePc + UInt64.ofNat ((fplan.entryIdx + 1) * 4) := by
    dsimp only [stA]; rw [hPc0]; exact stepUnified_nextPc (ctx := ctx) (by omega)
  -- Execute step 1: str x29, [sp, #(frameBytes - 16)]
  let fpAddr := initSp + UInt64.ofNat (fplan.frameBytes - 16)
  have hFpNat : fpAddr.toNat = st0.sp.toNat - 16 := by
    dsimp only [fpAddr]; rw [u64_add_ofNat_toNat (by omega)]; omega
  have hFpAl : fpAddr.toNat % 8 = 0 := by rw [hFpNat]; omega
  have hFpBound : fpAddr.toNat + 8 ≤ 2 ^ 64 := by rw [hFpNat]; omega
  have ⟨memB, hwdB⟩ : ∃ m', writeDWordLE stA.mem fpAddr (stA.regs regFp) = some m' :=
    ⟨_, by unfold writeDWordLE; rw [ite_eq_left (by change (fpAddr.toNat % 8 == 0) = true; rw [hFpAl]; rfl)]⟩
  let stB : MachineState := { stA with mem := memB, pc := stA.pc + 4, steps := stA.steps + 1 }
  have hstepU1 := ctx.stepUnified_at (st := stA) hCode hPcA hi1
  have hsi1 : stepInstr stA (.strXImm regFp regSp (UInt16.ofNat ((fplan.frameBytes - 16) / 8))) = .ok stB := by
    unfold stepInstr
    have hoff : (UInt16.ofNat ((fplan.frameBytes - 16) / 8)).toNat * 8 = fplan.frameBytes - 16 := by
      change (((fplan.frameBytes - 16) / 8) % 2 ^ 16) * 8 = fplan.frameBytes - 16; omega
    dsimp only [fpAddr, stA, regFp] at hwdB
    simp only [readRegSp, regSp, stA, beq_self_eq_true, ↓reduceIte, hoff, readRegZr, regFp,
      show (29 == 31) = false by decide, Bool.false_eq_true, hwdB, stB]
  have hCodeB : CodeLoaded stB.mem ctx.basePc ctx.codeBytes :=
    codeLoaded_of_mem_eq_outside (by have := ctx.hBaseBound; omega)
      (writeDWordLE_eq_outside hwdB hFpBound)
      (memDisjoint64_sub_right hCodeStack (by rw [hFpNat]; omega) (by rw [hFpNat]; omega)) hCode
  have hEqB : MemEqOutside2 stB.mem st0.mem (st0.sp.toNat - stackBudget) st0.sp.toNat
      ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) :=
    memEqOutside2_of_eq_outside_left fun a ha =>
      writeDWordLE_eq_outside hwdB hFpBound a (by rw [hFpNat]; omega)
  have hPcB : stB.pc = ctx.basePc + UInt64.ofNat ((fplan.entryIdx + 2) * 4) := by
    dsimp only [stB]; rw [hPcA]; exact stepUnified_nextPc (ctx := ctx) (by omega)
  -- Execute step 2: str x30, [sp, #(frameBytes - 8)]
  let lrAddr := initSp + UInt64.ofNat (fplan.frameBytes - 8)
  have hLrNat : lrAddr.toNat = st0.sp.toNat - 8 := by
    dsimp only [lrAddr]; rw [u64_add_ofNat_toNat (by omega)]; omega
  have hLrAl : lrAddr.toNat % 8 = 0 := by rw [hLrNat]; omega
  have hLrBound : lrAddr.toNat + 8 ≤ 2 ^ 64 := by rw [hLrNat]; omega
  have ⟨memC, hwdC⟩ : ∃ m', writeDWordLE stB.mem lrAddr (stB.regs regLr) = some m' :=
    ⟨_, by unfold writeDWordLE; rw [ite_eq_left (by change (lrAddr.toNat % 8 == 0) = true; rw [hLrAl]; rfl)]⟩
  let stC : MachineState := { stB with mem := memC, pc := stB.pc + 4, steps := stB.steps + 1 }
  have hstepU2 := ctx.stepUnified_at hCodeB hPcB hi2
  have hsi2 : stepInstr stB (.strXImm regLr regSp (UInt16.ofNat ((fplan.frameBytes - 8) / 8))) = .ok stC := by
    unfold stepInstr
    have hoff : (UInt16.ofNat ((fplan.frameBytes - 8) / 8)).toNat * 8 = fplan.frameBytes - 8 := by
      change (((fplan.frameBytes - 8) / 8) % 2 ^ 16) * 8 = fplan.frameBytes - 8; omega
    dsimp only [lrAddr, stB, stA, regLr] at hwdC
    simp only [readRegSp, regSp, stB, stA, beq_self_eq_true, ↓reduceIte, hoff, readRegZr, regLr,
      show (30 == 31) = false by decide, Bool.false_eq_true, hwdC, stC]
  have hCodeC : CodeLoaded stC.mem ctx.basePc ctx.codeBytes :=
    codeLoaded_of_mem_eq_outside (by have := ctx.hBaseBound; omega)
      (writeDWordLE_eq_outside hwdC hLrBound)
      (memDisjoint64_sub_right hCodeStack (by rw [hLrNat]; omega) (by rw [hLrNat]; omega)) hCodeB
  have hEqC : MemEqOutside2 stC.mem st0.mem (st0.sp.toNat - stackBudget) st0.sp.toNat
      ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) :=
    memEqOutside2_trans (memEqOutside2_of_eq_outside_left fun a ha =>
      writeDWordLE_eq_outside hwdC hLrBound a (by rw [hLrNat]; omega)) hEqB
  have hPcC : stC.pc = ctx.basePc + UInt64.ofNat ((fplan.entryIdx + 3) * 4) := by
    dsimp only [stC]; rw [hPcB]; exact stepUnified_nextPc (ctx := ctx) (by omega)
  -- Execute saved-register saves
  have hSpFitE : fplan.savedRegs.length * 8 + 16 ≤ fplan.frameBytes := by
    have := hSpFit; simp only [Nat.add_mul] at this; omega
  obtain ⟨stD, hRunD, hPcInD, hInvD, hPcD, hSpD, hRegsD, hFlD, hCodeD, hOutD, hSavedD⟩ :=
    checkPrologueSavesAux_sound hFbHi (by omega) (by omega) hStackLo' (by omega) hStackBound
      hCodeStack hMemStack fplan.savedRegs 0 stC hSavedCs (by simp only [Nat.zero_add]; exact hSpFitE) (by omega) hsaves rfl hPcC hCodeC
  have hLinD : LinearMemLoaded stD.mem ctx.memBase initMem := by
    intro i hi
    have h1 := hInvD fplan.savedRegs.length (Nat.le_refl _) stD hRunD
    have hEqDC := memEqOutside2_trans h1.2 hEqC
    have hdisj : (ctx.memBase + UInt64.ofNat i).toNat < st0.sp.toNat - stackBudget ∨
        st0.sp.toNat ≤ (ctx.memBase + UInt64.ofNat i).toNat := by
      have ha := u64_add_ofNat_toNat (base := ctx.memBase) (k := i) (by have := ctx.hMemBound; omega)
      by_cases hlt : (ctx.memBase + UInt64.ofNat i).toNat < st0.sp.toNat - stackBudget
      · exact Or.inl hlt
      · right; exact Nat.le_of_not_lt fun hlt2 =>
          hMemStack (ctx.memBase + UInt64.ofNat i).toNat ⟨by rw [ha]; omega, by rw [ha]; omega, by omega, hlt2⟩
    -- stD.mem = st0.mem on linear memory directly via hOutD, hLrNat, hFpNat
    have hna := u64_add_ofNat_toNat (base := ctx.memBase) (k := i) (by have := ctx.hMemBound; omega)
    have hnoS : ∀ a : UInt64, initSp.toNat ≤ a.toNat → a.toNat < st0.sp.toNat →
        a.toNat ≠ (ctx.memBase + UInt64.ofNat i).toNat := fun a h1 h2 e =>
      hMemStack a.toNat ⟨by rw [e, hna]; omega, by rw [e, hna]; omega, by omega, h2⟩
    have hA1 : (ctx.memBase + UInt64.ofNat i).toNat < initSp.toNat ∨ st0.sp.toNat ≤ (ctx.memBase + UInt64.ofNat i).toNat := by
      by_cases hlt : (ctx.memBase + UInt64.ofNat i).toNat < initSp.toNat
      · exact Or.inl hlt
      · right; exact Nat.le_of_not_lt fun hlt2 => hnoS _ (Nat.le_of_not_lt hlt) hlt2 rfl
    have heD : stD.mem (ctx.memBase + UInt64.ofNat i) = stC.mem (ctx.memBase + UInt64.ofNat i) :=
      hOutD _ (by omega)
    have heC : stC.mem (ctx.memBase + UInt64.ofNat i) = stB.mem (ctx.memBase + UInt64.ofNat i) :=
      writeDWordLE_eq_outside hwdC hLrBound _ (by rw [hLrNat]; omega)
    have heB : stB.mem (ctx.memBase + UInt64.ofNat i) = st0.mem (ctx.memBase + UInt64.ofNat i) :=
      writeDWordLE_eq_outside hwdB hFpBound _ (by rw [hFpNat]; omega)
    rw [heD, heC, heB]; exact hLin i hi
  -- Establish initial SymMachRel for entry param move slice
  have hMbSpec := intern64_spec ([] : List Sym64) .memBase (fun _ hi => by cases hi) trivial
  have hMbLen : (intern64 ([] : List Sym64) .memBase).1.length = 1 := rfl
  have hStartReg : (if ctx.m.memSize > 0 then regX1 else regX0) + 0 + b0.params.length ≤ 18 := by
    by_cases hm : ctx.m.memSize > 0
    · simp only [hm, ↓reduceIte, regX1] at hpaMax ⊢; exact Nat.le_trans (Nat.add_le_add_left hpaMax 1) (by decide)
    · simp only [hm, ↓reduceIte, regX0] at hpaMax ⊢; exact Nat.le_trans (Nat.add_le_add_left hpaMax 0) (by decide)
  have hEntSpec := initEntryParamsAux_spec (startReg := if ctx.m.memSize > 0 then regX1 else regX0)
    (paramVals := args) (memBase := ctx.memBase) b0.params.length 0
    (intern64 [] .memBase).1
    ((List.replicate 32 noSym).set regX0 (if ctx.m.memSize > 0 then (intern64 [] .memBase).2 else noSym)) []
    hMbSpec.2.1 (by rw [hMbLen]; unfold noSym; have := hpaMax; split at this <;> omega)
    (by simp) hStartReg (by omega) rfl (fun _ _ h => by simp at h)
  dsimp only at hEntSpec
  let n1 := (initEntryParamsAux (if ctx.m.memSize > 0 then regX1 else regX0) (intern64 [] .memBase).1 0 b0.params.length
    ((List.replicate 32 noSym).set regX0 (if ctx.m.memSize > 0 then (intern64 [] .memBase).2 else noSym)) []).1
  let regs1 := (initEntryParamsAux (if ctx.m.memSize > 0 then regX1 else regX0) (intern64 [] .memBase).1 0 b0.params.length
    ((List.replicate 32 noSym).set regX0 (if ctx.m.memSize > 0 then (intern64 [] .memBase).2 else noSym)) []).2.1
  let expSyms := (initEntryParamsAux (if ctx.m.memSize > 0 then regX1 else regX0) (intern64 [] .memBase).1 0 b0.params.length
    ((List.replicate 32 noSym).set regX0 (if ctx.m.memSize > 0 then (intern64 [] .memBase).2 else noSym)) []).2.2
  have hRegsDEq : ∀ r, readRegZr stD r = readRegZr st0 r := fun r => by
    simp [readRegZr, hRegsD, stC, stB, stA]
  have hRelD : SymMachRel n1 ⟨args, [], ctx.memBase⟩ fplan initSp
      { regs := regs1, spills := List.replicate fplan.spillSlots noSym, effects := [], flags := none } stD := by
    refine ⟨hEntSpec.2.2.1, List.length_replicate .., hSpD, ?_, ?_, ?_, fun _ hc => by cases hc⟩
    · rw [hEntSpec.2.2.2.2.2.1 regLr (by
        have hs : (if 0 < ctx.m.memSize then 1 else 0) + 0 + b0.params.length ≤ 18 := hStartReg
        change (if 0 < ctx.m.memSize then 1 else 0) + 0 + b0.params.length ≤ 30
        exact Nat.le_trans hs (by decide))]
      rw [List.getElem?_set_ne (by decide), List.getElem?_replicate]
      simp [regLr]
    · intro r hr s hs hne hz h18 hsp
      by_cases hltS : r < (if ctx.m.memSize > 0 then regX1 else regX0)
      · rw [hEntSpec.2.2.2.2.1 r (by omega)] at hs
        have hmem : ctx.m.memSize > 0 := by
          by_cases hnm : ctx.m.memSize > 0
          · exact hnm
          · simp [hnm, regX0] at hltS
        have hr0 : r = regX0 := by simp [hmem, regX1] at hltS; exact hltS
        subst hr0
        simp only [hmem, ↓reduceIte] at hs
        cases Option.some.inj hs
        refine ⟨ctx.memBase, ?_, by rw [hRegsDEq]; exact hX0 hmem⟩
        exact evalSym64_ext _ hEntSpec.1 (evalSym64_memBase_eq _ hMbSpec.2.2.2)
      · by_cases hltE : r < (if ctx.m.memSize > 0 then regX1 else regX0) + b0.params.length
        · let j := r - (if ctx.m.memSize > 0 then regX1 else regX0)
          obtain ⟨s', v, hr', _, hv, hev, _⟩ := hEntSpec.2.2.2.2.2.2.1 j (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hltS) hltE)
          have haddEq : (if ctx.m.memSize > 0 then regX1 else regX0) + 0 + j = r := by
            rw [Nat.add_zero]; exact Nat.add_sub_cancel' (Nat.le_of_not_lt hltS)
          rw [haddEq] at hr'
          rw [hr'] at hs; cases Option.some.inj hs
          exact ⟨v, hev, by rw [hRegsDEq, Nat.add_sub_cancel' (Nat.le_of_not_lt hltS) |>.symm]; exact hArgs j v (by simpa using hv)⟩
        · rw [hEntSpec.2.2.2.2.2.1 r (by rw [Nat.add_zero]; exact Nat.le_of_not_lt hltE)] at hs
          by_cases hr0 : r = regX0
          · subst hr0
            have hnm : ¬(ctx.m.memSize > 0) := by split at hltS <;> simp_all [regX0, regX1]
            simp only [hnm, ↓reduceIte] at hs
            exact absurd (Option.some.inj hs).symm hne
          · rw [List.getElem?_set_ne (Ne.symm hr0), List.getElem?_replicate] at hs
            simp only [hr, ↓reduceIte] at hs
            exact absurd (Option.some.inj hs).symm hne
    · intro k hk s hs hne
      rw [List.getElem?_replicate] at hs; simp only [hk, ↓reduceIte] at hs
      exact absurd (Option.some.inj hs).symm hne
  -- Execute prologue move slice (allowEffects = false, allowX28 = true)
  unfold symExecRange at hsym
  obtain ⟨st1, hRun1, hPcIn1, hInv1, hPc1', hSp1, hAe1, _, hRel1, hCode1, hLin1, hEq1, _, hCs1, hFp1⟩ :=
    symExecRangeAux_sound_noEff_inv hLinLen hInitSpAl hStackLo' (by omega) hStackBound
      hCodeStack hMemStack hEntSpec.2.1 hRelD
      (by rw [hPcD, show fplan.entryIdx + 3 + fplan.savedRegs.length = fplan.entryIdx + (3 + fplan.savedRegs.length) by omega])
      hCodeD hLinD hsym
  have hPc1 : st1.pc = ctx.basePc + UInt64.ofNat (bp0.startIdx * 4) := by
    rwa [show fplan.entryIdx + (3 + fplan.savedRegs.length) +
      (bp0.startIdx - (fplan.entryIdx + (3 + fplan.savedRegs.length))) = bp0.startIdx by omega] at hPc1'
  have hLocs1 : LocsLoadedA64 fplan initSp st1 bp0.paramLocs args :=
    checkLocsMatchSyms_sound hRel1 hBp0Valid hLocsChk
      (by have h := hEntSpec.2.2.2.1; simp only [gt_iff_lt, List.length_nil, Nat.zero_add] at h ⊢; exact h.trans (by simp [hArgsLen]))
      (fun j s v hs hv => by
        obtain ⟨s', v', _, _, hv', hev', hex'⟩ := hEntSpec.2.2.2.2.2.2.1 j (by
          have := lt_length_of_getElem?_some hv; omega)
        simp only [gt_iff_lt, List.length_nil, Nat.zero_add] at hex' hv' hs
        have hex'' : (initEntryParamsAux (if 0 < ctx.m.memSize then regX1 else regX0) (intern64 [] .memBase).1 0 b0.params.length
            ((List.replicate 32 noSym).set regX0 (if 0 < ctx.m.memSize then (intern64 [] .memBase).2 else noSym)) []).2.2[j]? = some s' := hex'
        have heqS : s = s' := Option.some.inj (hs.symm.trans hex'')
        subst heqS
        rw [hv'] at hv; cases Option.some.inj hv
        exact evalSym64_ext _ hAe1 hev')
  have hX28_1 : ctx.m.memSize > 0 → readRegZr st1 regX28 = ctx.memBase := fun hm => by
    have hs28 := hx28Sym hm
    have hmbEv : evalSym64 ⟨args, [], ctx.memBase⟩ n2 (intern64 [] .memBase).2 = some ctx.memBase :=
      evalSym64_ext _ (hEntSpec.1.trans hAe1) (evalSym64_memBase_eq _ hMbSpec.2.2.2)
    have hneNo : (intern64 [] .memBase).2 ≠ noSym := by
      have := hMbSpec.2.2.1; have := hEntSpec.1.1; have := hAe1.1; omega
    obtain ⟨v, hv, hr⟩ := hRel1.regRel regX28 (by decide) _ hs28 hneNo (by decide) (by decide) (by decide)
    change evalSym64 ⟨args, [], ctx.memBase⟩ n2 (intern64 [] .memBase).2 = some v at hv
    rw [hmbEv] at hv; cases Option.some.inj hv; exact hr
  -- Preserve fp, lr, and savedRegs slots across the move slice (which only touches [initSp, initSp + spillSlots*8))
  have hSaveDisj : ∀ off, fplan.spillSlots * 8 ≤ off → off + 8 ≤ fplan.frameBytes →
      readDWordLE st1.mem (initSp + UInt64.ofNat off) = readDWordLE stD.mem (initSp + UInt64.ofNat off) := by
    intro off hlo hhi
    -- Note: st1.mem agrees with stD.mem outside [initSp, initSp + spillSlots*8) and memBase
    -- Because symExecRangeAux_sound_noEff_inv was instantiated with stackLo := initSp.toNat, stackHi := initSp.toNat + spillSlots*8
    have hEqSpill : MemEqOutside2 st1.mem stD.mem initSp.toNat (initSp.toNat + fplan.spillSlots * 8)
        ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) := by
      have := symExecRangeAux_sound_noEff_inv (stackLo := initSp.toNat) (stackHi := initSp.toNat + fplan.spillSlots * 8)
        hLinLen hInitSpAl (Nat.le_refl _) (Nat.le_refl _) (by omega)
        (memDisjoint64_sub_right hCodeStack hStackLo' (by omega))
        (memDisjoint64_sub_right hMemStack hStackLo' (by omega))
        hEntSpec.2.1 hRelD
        (by rw [hPcD, show fplan.entryIdx + 3 + fplan.savedRegs.length = fplan.entryIdx + (3 + fplan.savedRegs.length) by omega])
        hCodeD hLinD hsym
      obtain ⟨st1', hRun1', _, _, _, _, _, _, _, _, _, hEq1', _, _, _⟩ := this
      rw [hRun1] at hRun1'; cases ExecOutcome.ok.inj hRun1'; exact hEq1'
    have hOffNat : (initSp + UInt64.ofNat off).toNat = initSp.toNat + off := u64_add_ofNat_toNat (by omega)
    have hEqAt : ∀ k < 8, st1.mem (initSp + UInt64.ofNat off + UInt64.ofNat k) =
        stD.mem (initSp + UInt64.ofNat off + UInt64.ofNat k) := by
      intro k hk
      have ha : (initSp + UInt64.ofNat off + UInt64.ofNat k).toNat = initSp.toNat + off + k := by
        rw [u64_add_ofNat_toNat (by rw [hOffNat]; omega), hOffNat]
      have h1 : (initSp + UInt64.ofNat off + UInt64.ofNat k).toNat < initSp.toNat ∨
          initSp.toNat + fplan.spillSlots * 8 ≤ (initSp + UInt64.ofNat off + UInt64.ofNat k).toNat := by
        right; rw [ha]; omega
      have h2 : (initSp + UInt64.ofNat off + UInt64.ofNat k).toNat < ctx.memBase.toNat ∨
          ctx.memBase.toNat + ctx.m.memSize ≤ (initSp + UInt64.ofNat off + UInt64.ofNat k).toNat := by
        by_cases hlt : initSp.toNat + off + k < ctx.memBase.toNat
        · left; rw [ha]; exact hlt
        · right; rw [ha]; exact Nat.le_of_not_lt fun hlt2 =>
            hMemStack (initSp.toNat + off + k) ⟨Nat.le_of_not_lt hlt, hlt2, by omega, by omega⟩
      exact hEqSpill _ h1 h2
    unfold readDWordLE
    have hb0 := hEqAt 0 (by omega); have hb1 := hEqAt 1 (by omega)
    have hb2 := hEqAt 2 (by omega); have hb3 := hEqAt 3 (by omega)
    have hb4 := hEqAt 4 (by omega); have hb5 := hEqAt 5 (by omega)
    have hb6 := hEqAt 6 (by omega); have hb7 := hEqAt 7 (by omega)
    simp only [show UInt64.ofNat 0 = (0 : UInt64) from rfl, show UInt64.ofNat 1 = (1 : UInt64) from rfl,
      show UInt64.ofNat 2 = (2 : UInt64) from rfl, show UInt64.ofNat 3 = (3 : UInt64) from rfl,
      show UInt64.ofNat 4 = (4 : UInt64) from rfl, show UInt64.ofNat 5 = (5 : UInt64) from rfl,
      show UInt64.ofNat 6 = (6 : UInt64) from rfl, show UInt64.ofNat 7 = (7 : UInt64) from rfl,
      UInt64.add_zero] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hRdEq : ∀ (m1 m2 : Memory) (addr : UInt64),
      (∀ k < 8, m1 (addr + UInt64.ofNat k) = m2 (addr + UInt64.ofNat k)) →
      readDWordLE m1 addr = readDWordLE m2 addr := fun m1 m2 addr hf => by
    unfold readDWordLE
    have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega)
    have hb2 := hf 2 (by omega); have hb3 := hf 3 (by omega)
    have hb4 := hf 4 (by omega); have hb5 := hf 5 (by omega)
    have hb6 := hf 6 (by omega); have hb7 := hf 7 (by omega)
    simp only [show UInt64.ofNat 0 = (0 : UInt64) from rfl, show UInt64.ofNat 1 = (1 : UInt64) from rfl,
      show UInt64.ofNat 2 = (2 : UInt64) from rfl, show UInt64.ofNat 3 = (3 : UInt64) from rfl,
      show UInt64.ofNat 4 = (4 : UInt64) from rfl, show UInt64.ofNat 5 = (5 : UInt64) from rfl,
      show UInt64.ofNat 6 = (6 : UInt64) from rfl, show UInt64.ofNat 7 = (7 : UInt64) from rfl,
      UInt64.add_zero] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hFpRead : readDWordLE st1.mem fpAddr = some (readRegZr st0 regFp) := by
    rw [hSaveDisj (fplan.frameBytes - 16) (by omega) (by omega)]
    have hD : readDWordLE stD.mem fpAddr = readDWordLE stC.mem fpAddr :=
      hRdEq stD.mem stC.mem fpAddr fun k hk =>
        hOutD _ (by right; rw [u64_add_ofNat_toNat (by rw [hFpNat]; omega), hFpNat]; omega)
    rw [hD]
    have hC : readDWordLE stC.mem fpAddr = readDWordLE stB.mem fpAddr :=
      hRdEq stC.mem stB.mem fpAddr fun k hk =>
        writeDWordLE_eq_outside hwdC hLrBound _ (by left; rw [u64_add_ofNat_toNat (by rw [hFpNat]; omega), hFpNat, hLrNat]; omega)
    rw [hC]
    have hB : readDWordLE stB.mem fpAddr = some (readRegZr st0 regFp) := by
      simpa [readRegZr, regFp, regZr, stA] using readDWordLE_writeDWordLE_self hFpAl hFpBound hwdB
    exact hB
  have hLrRead : readDWordLE st1.mem lrAddr = some (readRegZr st0 regLr) := by
    rw [hSaveDisj (fplan.frameBytes - 8) (by omega) (by omega)]
    have hD : readDWordLE stD.mem lrAddr = readDWordLE stC.mem lrAddr :=
      hRdEq stD.mem stC.mem lrAddr fun k hk =>
        hOutD _ (by right; rw [u64_add_ofNat_toNat (by rw [hLrNat]; omega), hLrNat]; omega)
    rw [hD]
    simpa [readRegZr, regLr, regZr, stB, stA] using readDWordLE_writeDWordLE_self hLrAl hLrBound hwdC
  have hSavedRead : ∀ k r, fplan.savedRegs[k]? = some r →
      readDWordLE st1.mem (initSp + UInt64.ofNat (fplan.frameBytes - 24 - k * 8)) = some (readRegZr st0 r) := by
    intro k r hr
    have hk : k < fplan.savedRegs.length := lt_length_of_getElem?_some hr
    rw [hSaveDisj (fplan.frameBytes - 24 - k * 8) (by omega) (by omega)]
    simpa [readRegZr, stC, stB, stA] using hSavedD k r hr
  -- Combine all 4 execution phases
  let sLen := fplan.savedRegs.length
  let mLen := bp0.startIdx - (fplan.entryIdx + (3 + sLen))
  have hRun3 : runStepsUnified 3 st0 = .ok stC := by
    simp only [runStepsUnified, hstepU0, hsi0, hstepU1, hsi1, hstepU2, hsi2]
  have hRun3D : runStepsUnified (3 + sLen) st0 = .ok stD := by
    rw [runStepsUnified_add 3 sLen st0 stC hRun3]; exact hRunD
  have hRunAll : runStepsUnified ((3 + sLen) + mLen) st0 = .ok st1 := by
    rw [runStepsUnified_add (3 + sLen) mLen st0 stD hRun3D]; exact hRun1
  have hPcIn012 : ∀ k < 3, ∀ s, runStepsUnified k st0 = .ok s →
      ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length := by
    intro k hk s hr
    match k with
    | 0 => simp only [runStepsUnified, ExecOutcome.ok.injEq] at hr; subst hr; rw [hPc0, u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]; omega
    | 1 => simp only [runStepsUnified, hstepU0, hsi0, ExecOutcome.ok.injEq] at hr; subst hr; rw [hPcA, u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]; omega
    | 2 => simp only [runStepsUnified, hstepU0, hsi0, hstepU1, hsi1, ExecOutcome.ok.injEq] at hr; subst hr; rw [hPcB, u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]; omega
  have hInv012 : ∀ k ≤ 3, ∀ s, runStepsUnified k st0 = .ok s →
      CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
      MemEqOutside2 s.mem st0.mem (st0.sp.toNat - stackBudget) st0.sp.toNat
        ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) := by
    intro k hk s hr
    match k with
    | 0 => simp only [runStepsUnified, ExecOutcome.ok.injEq] at hr; subst hr; exact ⟨hCode, memEqOutside2_refl _ _ _ _ _⟩
    | 1 => simp only [runStepsUnified, hstepU0, hsi0, ExecOutcome.ok.injEq] at hr; subst hr; exact ⟨hCode, memEqOutside2_refl _ _ _ _ _⟩
    | 2 => simp only [runStepsUnified, hstepU0, hsi0, hstepU1, hsi1, ExecOutcome.ok.injEq] at hr; subst hr; exact ⟨hCodeB, hEqB⟩
    | 3 => simp only [runStepsUnified, hstepU0, hsi0, hstepU1, hsi1, hstepU2, hsi2, ExecOutcome.ok.injEq] at hr; subst hr; exact ⟨hCodeC, hEqC⟩
  have hEqDC : MemEqOutside2 stD.mem st0.mem (st0.sp.toNat - stackBudget) st0.sp.toNat
      ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) :=
    memEqOutside2_trans (hInvD sLen (Nat.le_refl _) stD hRunD).2 hEqC
  refine ⟨bp0, initSp, (3 + sLen) + mLen, st1, hbp0, rfl, hInitSpAl, by omega, hStackLo', hRunAll,
    fun k hk s hr => by
      by_cases h1 : k < 3
      · exact hPcIn012 k h1 s hr
      · by_cases h2 : k < 3 + sLen
        · have hsub := runStepsUnified_add 3 (k - 3) st0 stC hRun3
          rw [show 3 + (k - 3) = k by omega] at hsub; rw [hsub] at hr
          exact hPcInD (k - 3) (by omega) s hr
        · have hsub := runStepsUnified_add (3 + sLen) (k - (3 + sLen)) st0 stD hRun3D
          rw [show 3 + sLen + (k - (3 + sLen)) = k by omega] at hsub; rw [hsub] at hr
          exact hPcIn1 (k - (3 + sLen)) (by omega) s hr,
    fun k hk s hr => by
      by_cases h1 : k ≤ 3
      · exact hInv012 k h1 s hr
      · by_cases h2 : k ≤ 3 + sLen
        · have hsub := runStepsUnified_add 3 (k - 3) st0 stC hRun3
          rw [show 3 + (k - 3) = k by omega] at hsub; rw [hsub] at hr
          obtain ⟨hc, he⟩ := hInvD (k - 3) (by omega) s hr
          exact ⟨hc, memEqOutside2_trans he hEqC⟩
        · have hsub := runStepsUnified_add (3 + sLen) (k - (3 + sLen)) st0 stD hRun3D
          rw [show 3 + sLen + (k - (3 + sLen)) = k by omega] at hsub; rw [hsub] at hr
          obtain ⟨hc, he⟩ := hInv1 (k - (3 + sLen)) (by omega) s hr
          exact ⟨hc, memEqOutside2_trans he hEqDC⟩,
    hPc1, hSp1, hCode1, hLin1, memEqOutside2_trans hEq1 hEqDC, hX28_1, hLocs1,
    hFpRead, hLrRead, hSavedRead,
    fun r hcs hnc => by
      have ⟨hlo, hhi⟩ := isCalleeSavedRegA64_bounds hcs
      rw [hCs1 r (by intro e; rw [e] at hhi; simp [regFp] at hhi) (by intro e; rw [e] at hhi; simp [regLr] at hhi) hcs hnc, hRegsDEq],
    by rw [hFp1, hRegsDEq]⟩

private theorem epilogue_sound
    {ctx : ProgCtx64} {fplan : AArch64FuncPlan} {initSp : UInt64}
    {epStart : Nat} {st : MachineState} {origFp origLr : UInt64} {savedVals : Reg → UInt64}
    (hFbLo : 16 ≤ fplan.frameBytes)
    (hFbHi : fplan.frameBytes ≤ 2048)
    (hFbAl : fplan.frameBytes % 16 = 0)
    (hSrv : checkSavedRegsValid fplan.savedRegs = true)
    (hSpFit : (fplan.spillSlots + fplan.savedRegs.length + 2) * 8 ≤ fplan.frameBytes)
    (hSpAl : initSp.toNat % 16 = 0)
    (hStackBound : initSp.toNat + fplan.frameBytes ≤ 2 ^ 64)
    (hEpLe : epStart + (fplan.savedRegs.length + 4) ≤ ctx.prog.length)
    (hRestore : checkEpilogueRestores ctx.prog fplan.savedRegs fplan.frameBytes epStart = true)
    (hE0 : ∃ i0, ctx.prog[epStart + fplan.savedRegs.length]? = some i0 ∧
      encodeA64Instr i0 = encodeA64Instr (.ldrXImm regFp regSp (UInt16.ofNat ((fplan.frameBytes - 16) / 8))))
    (hE1 : ∃ i1, ctx.prog[epStart + fplan.savedRegs.length + 1]? = some i1 ∧
      encodeA64Instr i1 = encodeA64Instr (.ldrXImm regLr regSp (UInt16.ofNat ((fplan.frameBytes - 8) / 8))))
    (hE2 : ∃ i2, ctx.prog[epStart + fplan.savedRegs.length + 2]? = some i2 ∧
      encodeA64Instr i2 = encodeA64Instr (.addImm true regSp regSp (UInt16.ofNat fplan.frameBytes)))
    (hE3 : ∃ i3, ctx.prog[epStart + fplan.savedRegs.length + 3]? = some i3 ∧
      encodeA64Instr i3 = encodeA64Instr .ret)
    (hLrAl : origLr.toNat % 4 = 0)
    (hSp : st.sp = initSp)
    (hPc : st.pc = ctx.basePc + UInt64.ofNat (epStart * 4))
    (hCode : CodeLoaded st.mem ctx.basePc ctx.codeBytes)
    (hFpMem : readDWordLE st.mem (initSp + UInt64.ofNat (fplan.frameBytes - 16)) = some origFp)
    (hLrMem : readDWordLE st.mem (initSp + UInt64.ofNat (fplan.frameBytes - 8)) = some origLr)
    (hSavedMem : ∀ k r, fplan.savedRegs[k]? = some r →
      readDWordLE st.mem (initSp + UInt64.ofNat (fplan.frameBytes - 24 - k * 8)) = some (savedVals r)) :
    ∃ (steps : Nat) (stFinal : MachineState),
      runStepsUnified steps st = .ok stFinal ∧
      (∀ k, k < steps → ∀ s, runStepsUnified k st = .ok s →
        ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
      (∀ k, k ≤ steps → ∀ s, runStepsUnified k st = .ok s → s.mem = st.mem) ∧
      stFinal.pc = origLr ∧
      stFinal.sp = initSp + UInt64.ofNat fplan.frameBytes ∧
      stFinal.mem = st.mem ∧
      readRegZr stFinal regX0 = readRegZr st regX0 ∧
      readRegZr stFinal regFp = origFp ∧
      (∀ r, r ∈ fplan.savedRegs → readRegZr stFinal r = savedVals r) ∧
      (∀ r, r ∉ fplan.savedRegs → r ≠ regFp → r ≠ regLr → readRegZr stFinal r = readRegZr st r) := by
  obtain ⟨hSavedCs, hSavedNd⟩ := checkSavedRegsValid_spec hSrv
  have hlen4 := ctx.prog_len_mul4
  have hSpFitE : fplan.savedRegs.length * 8 + 16 ≤ fplan.frameBytes := by
    have := hSpFit; simp only [Nat.add_mul] at this; omega
  obtain ⟨stR, hRunR, hPcInR, hPcR, hSpR, hMemR, _, hInR, hOutR⟩ :=
    checkEpilogueRestoresAux_sound hFbHi (by omega) (by omega) hStackBound
      fplan.savedRegs 0 st hSavedCs hSavedNd (by simp only [Nat.zero_add]; exact hSpFitE) (by omega) hRestore hSp
      (by simpa using hPc) hCode savedVals (by simpa using hSavedMem)
  obtain ⟨i0, hi0, he0⟩ := hE0
  obtain ⟨i1, hi1, he1⟩ := hE1
  obtain ⟨i2, hi2, he2⟩ := hE2
  obtain ⟨i3, hi3, he3⟩ := hE3
  have hwf0 : wfA64Instr (.ldrXImm regFp regSp (UInt16.ofNat ((fplan.frameBytes - 16) / 8))) = true := by
    simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    change ((fplan.frameBytes - 16) / 8) % 2 ^ 16 < 4096; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hwf1 : wfA64Instr (.ldrXImm regLr regSp (UInt16.ofNat ((fplan.frameBytes - 8) / 8))) = true := by
    simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    change ((fplan.frameBytes - 8) / 8) % 2 ^ 16 < 4096; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hwf2 : wfA64Instr (.addImm true regSp regSp (UInt16.ofNat fplan.frameBytes)) = true := by
    simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    change fplan.frameBytes % 2 ^ 16 < 4096; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hi0Eq := instr_eq_of_encode_eq hi0 he0 hwf0; subst hi0Eq
  have hi1Eq := instr_eq_of_encode_eq hi1 he1 hwf1; subst hi1Eq
  have hi2Eq := instr_eq_of_encode_eq hi2 he2 hwf2; subst hi2Eq
  have hi3Eq := instr_eq_of_encode_eq hi3 he3 rfl; subst hi3Eq
  let sLen := fplan.savedRegs.length
  let st1 : MachineState := { stR with regs := writeRegZr stR regFp origFp, pc := stR.pc + 4, steps := stR.steps + 1 }
  let st2 : MachineState := { st1 with regs := writeRegZr st1 regLr origLr, pc := st1.pc + 4, steps := st1.steps + 1 }
  let st3 : MachineState := { st2 with sp := initSp + UInt64.ofNat fplan.frameBytes, pc := st2.pc + 4, steps := st2.steps + 1 }
  let st4 : MachineState := { st3 with pc := origLr, steps := st3.steps + 1 }
  have hPcR' : stR.pc = ctx.basePc + UInt64.ofNat ((epStart + sLen) * 4) := by simpa [sLen] using hPcR
  have hstepU0 := ctx.stepUnified_at (by rwa [hMemR]) hPcR' hi0
  have hsi0 : stepInstr stR (.ldrXImm regFp regSp (UInt16.ofNat ((fplan.frameBytes - 16) / 8))) = .ok st1 := by
    unfold stepInstr
    have hoff : (UInt16.ofNat ((fplan.frameBytes - 16) / 8)).toNat * 8 = fplan.frameBytes - 16 := by
      change (((fplan.frameBytes - 16) / 8) % 2 ^ 16) * 8 = fplan.frameBytes - 16; omega
    simp only [readRegSp, regSp, hSpR, beq_self_eq_true, ↓reduceIte, hMemR, hoff, hFpMem, st1]
  have hPc1 : st1.pc = ctx.basePc + UInt64.ofNat ((epStart + sLen + 1) * 4) := by
    dsimp only [st1]; rw [hPcR']; exact stepUnified_nextPc (ctx := ctx) (by omega)
  have hstepU1 := ctx.stepUnified_at (by rwa [hMemR]) hPc1 hi1
  have hsi1 : stepInstr st1 (.ldrXImm regLr regSp (UInt16.ofNat ((fplan.frameBytes - 8) / 8))) = .ok st2 := by
    unfold stepInstr
    have hoff : (UInt16.ofNat ((fplan.frameBytes - 8) / 8)).toNat * 8 = fplan.frameBytes - 8 := by
      change (((fplan.frameBytes - 8) / 8) % 2 ^ 16) * 8 = fplan.frameBytes - 8; omega
    simp only [readRegSp, regSp, st1, hSpR, beq_self_eq_true, ↓reduceIte, hMemR, hoff, hLrMem, st2]
  have hPc2 : st2.pc = ctx.basePc + UInt64.ofNat ((epStart + sLen + 2) * 4) := by
    dsimp only [st2]; rw [hPc1]; exact stepUnified_nextPc (ctx := ctx) (by omega)
  have hstepU2 := ctx.stepUnified_at (by rwa [hMemR]) hPc2 hi2
  have hsi2 : stepInstr st2 (.addImm true regSp regSp (UInt16.ofNat fplan.frameBytes)) = .ok st3 := by
    unfold stepInstr
    have hfImm : (UInt16.ofNat fplan.frameBytes).toUInt64 = UInt64.ofNat fplan.frameBytes := by
      apply UInt64.toNat_inj.mp; simp [UInt16.toUInt64]; omega
    simp only [readRegSp, writeRegSp, maskSf, regSp, st2, st1, hSpR, beq_self_eq_true, ↓reduceIte, hfImm, st3]
  have hPc3 : st3.pc = ctx.basePc + UInt64.ofNat ((epStart + sLen + 3) * 4) := by
    dsimp only [st3]; rw [hPc2]; exact stepUnified_nextPc (ctx := ctx) (by omega)
  have hstepU3 := ctx.stepUnified_at (by rwa [hMemR]) hPc3 hi3
  have hsi3 : stepInstr st3 .ret = .ok st4 := by
    unfold stepInstr
    have hlr3 : readRegZr st3 regLr = origLr := by
      dsimp only [st3, st2]; exact readRegZr_writeRegZr_self st1 regLr origLr (by decide)
    simp [hlr3, hLrAl, st4]
  have hRunTail : runStepsUnified 4 stR = .ok st4 := by
    simp [runStepsUnified, hstepU0, hsi0, hstepU1, hsi1, hstepU2, hsi2, hstepU3, hsi3]
  have hRunAll : runStepsUnified (sLen + 4) st = .ok st4 := by
    rw [runStepsUnified_add sLen 4 st stR hRunR]; exact hRunTail
  have hMemRAll : ∀ k ≤ sLen, ∀ s, runStepsUnified k st = .ok s → s.mem = st.mem := by
    intro k hk s hr
    -- All `ldr` instructions in `checkEpilogueRestoresAux` leave memory untouched.
    have go : ∀ (regs : List Reg) (idx : Nat) (st0 : MachineState),
        (∀ r ∈ regs, isCalleeSavedRegA64 r = true) →
        checkEpilogueRestoresAux ctx.prog fplan.frameBytes regs idx epStart = true →
        st0.sp = initSp → st0.pc = ctx.basePc + UInt64.ofNat ((epStart + idx) * 4) →
        CodeLoaded st0.mem ctx.basePc ctx.codeBytes →
        (idx + regs.length) * 8 + 16 ≤ fplan.frameBytes →
        epStart + idx + regs.length ≤ ctx.prog.length →
        ∀ j ≤ regs.length, ∀ s', runStepsUnified j st0 = .ok s' → s'.mem = st0.mem := by
      intro regs; induction regs with
      | nil => intro _ _ _ _ _ _ _ _ _ j hj s' hr'; match j, hj with | 0, _ => simp [runStepsUnified] at hr'; subst hr'; rfl | j' + 1, hj => simp at hj
      | cons r rest ih =>
          intro idx st0 hcs hchk hsp0 hpc0 hc0 hfit0 hlen0 j hj s' hr'
          cases j with
          | zero => simp [runStepsUnified] at hr'; subst hr'; rfl
          | succ j' =>
              simp only [checkEpilogueRestoresAux] at hchk
              cases hri : ctx.prog[epStart + idx]? with
              | none => simp [hri] at hchk
              | some ins =>
                  simp only [hri, Bool.and_eq_true, beq_iff_eq] at hchk
                  have ⟨hrLo, hrHi⟩ := isCalleeSavedRegA64_bounds (hcs r (List.mem_cons_self ..))
                  have hwfR : wfA64Instr (.ldrXImm r regSp (UInt16.ofNat ((fplan.frameBytes - 24 - idx * 8) / 8))) = true := by
                    simp only [wfA64Instr, Bool.and_eq_true, decide_eq_true_eq, regSp]
                    refine ⟨⟨Nat.lt_of_le_of_lt hrHi (by decide), by decide⟩, ?_⟩
                    change ((fplan.frameBytes - 24 - idx * 8) / 8) % 2 ^ 16 < 4096; omega
                  have heqR := instr_eq_of_encode_eq hri hchk.1 hwfR; subst heqR
                  have hsu := ctx.stepUnified_at hc0 hpc0 hri
                  simp only [runStepsUnified, hsu] at hr'
                  unfold stepInstr at hr'
                  cases hdw : readDWordLE st0.mem (readRegSp st0 regSp + UInt64.ofNat ((UInt16.ofNat ((fplan.frameBytes - 24 - idx * 8) / 8)).toNat * 8)) with
                  | none => simp only [hdw] at hr'; cases hr'
                  | some v =>
                      simp only [hdw] at hr'
                      have hpcN := stepUnified_nextPc (ctx := ctx) (idx := epStart + idx) (by omega)
                      exact ih (idx + 1) { st0 with regs := writeRegZr st0 r v, pc := st0.pc + 4, steps := st0.steps + 1 }
                        (fun x hm => hcs x (List.mem_cons_of_mem _ hm)) hchk.2 hsp0
                        (by dsimp only; rw [hpc0, hpcN, show epStart + idx + 1 = epStart + (idx + 1) by omega]) hc0
                        (by simp only [List.length_cons] at hfit0; omega)
                        (by simp only [List.length_cons] at hlen0; omega) j' (by simp only [List.length_cons] at hj; omega) s' hr'
    exact go fplan.savedRegs 0 st hSavedCs hRestore hSp (by simpa using hPc) hCode (by simp only [Nat.zero_add]; exact hSpFitE) (by omega) k hk s hr
  refine ⟨sLen + 4, st4, hRunAll,
    fun k hk s hr => by
      by_cases h1 : k < sLen
      · exact hPcInR k h1 s hr
      · have hsub := runStepsUnified_add sLen (k - sLen) st stR hRunR
        rw [show sLen + (k - sLen) = k by omega] at hsub; rw [hsub] at hr
        match hks : k - sLen, show k - sLen < 4 by omega with
        | 0, _ => rw [hks] at hr; simp only [runStepsUnified, ExecOutcome.ok.injEq] at hr; subst hr; rw [hPcR', u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]; omega
        | 1, _ => rw [hks] at hr; simp only [runStepsUnified, hstepU0, hsi0, ExecOutcome.ok.injEq] at hr; subst hr; rw [hPc1, u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]; omega
        | 2, _ => rw [hks] at hr; simp only [runStepsUnified, hstepU0, hsi0, hstepU1, hsi1, ExecOutcome.ok.injEq] at hr; subst hr; rw [hPc2, u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]; omega
        | 3, _ => rw [hks] at hr; simp only [runStepsUnified, hstepU0, hsi0, hstepU1, hsi1, hstepU2, hsi2, ExecOutcome.ok.injEq] at hr; subst hr; rw [hPc3, u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]; omega,
    fun k hk s hr => by
      by_cases h1 : k ≤ sLen
      · exact hMemRAll k h1 s hr
      · have hsub := runStepsUnified_add sLen (k - sLen) st stR hRunR
        rw [show sLen + (k - sLen) = k by omega] at hsub; rw [hsub] at hr
        match hks : k - sLen, show k - sLen ≤ 4 by omega with
        | 0, _ => rw [hks] at hr; simp only [runStepsUnified, ExecOutcome.ok.injEq] at hr; subst hr; exact hMemR
        | 1, _ => rw [hks] at hr; simp only [runStepsUnified, hstepU0, hsi0, ExecOutcome.ok.injEq] at hr; subst hr; exact hMemR
        | 2, _ => rw [hks] at hr; simp only [runStepsUnified, hstepU0, hsi0, hstepU1, hsi1, ExecOutcome.ok.injEq] at hr; subst hr; exact hMemR
        | 3, _ => rw [hks] at hr; simp only [runStepsUnified, hstepU0, hsi0, hstepU1, hsi1, hstepU2, hsi2, ExecOutcome.ok.injEq] at hr; subst hr; exact hMemR
        | 4, _ => rw [hks] at hr; simp only [runStepsUnified, hstepU0, hsi0, hstepU1, hsi1, hstepU2, hsi2, hstepU3, hsi3, ExecOutcome.ok.injEq] at hr; subst hr; exact hMemR,
    rfl, rfl, hMemR,
    by
      have h1 := readRegZr_writeRegZr_ne st1 regLr regX0 origLr (by decide)
      have h2 := readRegZr_writeRegZr_ne stR regFp regX0 origFp (by decide)
      show readRegZr { st1 with regs := writeRegZr st1 regLr origLr } regX0 = readRegZr st regX0
      rw [h1]; show readRegZr { stR with regs := writeRegZr stR regFp origFp } regX0 = readRegZr st regX0; rw [h2]
      exact hOutR regX0 (fun hm => by have := isCalleeSavedRegA64_bounds (hSavedCs regX0 hm); simp [regX0] at this),
    by
      have h1 := readRegZr_writeRegZr_ne st1 regLr regFp origLr (by decide)
      show readRegZr { st1 with regs := writeRegZr st1 regLr origLr } regFp = origFp
      rw [h1]; exact readRegZr_writeRegZr_self stR regFp origFp (by decide),
    fun r hm => by
      have ⟨hlo, hhi⟩ := isCalleeSavedRegA64_bounds (hSavedCs r hm)
      have h1 := readRegZr_writeRegZr_ne st1 regLr r origLr (by intro e; rw [e] at hhi; simp [regLr] at hhi)
      have h2 := readRegZr_writeRegZr_ne stR regFp r origFp (by intro e; rw [e] at hhi; simp [regFp] at hhi)
      show readRegZr { st1 with regs := writeRegZr st1 regLr origLr } r = savedVals r
      rw [h1]; show readRegZr { stR with regs := writeRegZr stR regFp origFp } r = savedVals r; rw [h2]
      exact hInR r hm,
    fun r hnm hfp hlr => by
      have h1 := readRegZr_writeRegZr_ne st1 regLr r origLr hlr
      have h2 := readRegZr_writeRegZr_ne stR regFp r origFp hfp
      show readRegZr { st1 with regs := writeRegZr st1 regLr origLr } r = readRegZr st r
      rw [h1]; show readRegZr { stR with regs := writeRegZr stR regFp origFp } r = readRegZr st r; rw [h2]
      exact hOutR r hnm⟩

/-- Predicate stating that every function call of `ctx` up to `evalV2Core` fuel `maxFuel`
    satisfies `CalleeContract64`. -/
def FuncCorrectAt64 (ctx : ProgCtx64) (fw : Nat → Nat) (peakBound : Nat) (maxFuel : Nat) : Prop :=
  ∀ {callee : Nat} {cf : FunctionV2} {cfp : AArch64FuncPlan} {cb0 : BlockV2}
    {args : List UInt64} {cenv : List UInt64} {initMem finalMem : List UInt8}
    {retVal : UInt64} {fuel remFuel : Nat} {st0 : MachineState} {stackBudget : Nat},
    fuel ≤ maxFuel →
    ctx.m.functions[callee]? = some cf →
    ctx.plan.funcs[callee]? = some cfp →
    cf.blocks[0]? = some cb0 →
    bindParams cf.valueTypes.length cf.valueTypes cb0.params args = .ok cenv →
    evalV2Core ctx.m fuel initMem (.block callee 0 cenv) = .ok (retVal, finalMem, remFuel) →
    fw callee + evalV2CorePeak fw ctx.m fuel initMem (.block callee 0 cenv) ≤ peakBound →
    stackBudget ≤ st0.sp.toNat →
    fw callee + evalV2CorePeak fw ctx.m fuel initMem (.block callee 0 cenv) ≤ stackBudget →
    st0.sp.toNat % 16 = 0 →
    (readRegZr st0 regLr).toNat % 4 = 0 →
    MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length)
      (st0.sp.toNat - stackBudget) st0.sp.toNat →
    MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)
      (st0.sp.toNat - stackBudget) st0.sp.toNat →
    CodeLoaded st0.mem ctx.basePc ctx.codeBytes →
    LinearMemLoaded st0.mem ctx.memBase initMem →
    st0.pc = ctx.basePc + UInt64.ofNat (cfp.entryIdx * 4) →
    (ctx.m.memSize > 0 → readRegZr st0 regX0 = ctx.memBase) →
    (∀ (k : Nat) (v : UInt64), args[k]? = some v →
      readRegZr st0 ((if ctx.m.memSize > 0 then regX1 else regX0) + k) = v) →
    args.length = cb0.params.length →
    ∃ (steps : Nat) (stFinal : MachineState),
      runStepsUnified steps st0 = .ok stFinal ∧
      (∀ k, k < steps → ∀ s, runStepsUnified k st0 = .ok s →
        ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
      (∀ k, k ≤ steps → ∀ s, runStepsUnified k st0 = .ok s →
        CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
        MemEqOutside2 s.mem st0.mem
          (st0.sp.toNat - stackBudget) st0.sp.toNat
          ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
      stFinal.pc = readRegZr st0 regLr ∧
      stFinal.sp = st0.sp ∧
      (∀ r, isCalleeSavedRegA64 r = true → readRegZr stFinal r = readRegZr st0 r) ∧
      readRegZr stFinal regFp = readRegZr st0 regFp ∧
      readRegZr stFinal regX0 = retVal ∧
      CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
      LinearMemLoaded stFinal.mem ctx.memBase finalMem ∧
      MemEqOutside2 stFinal.mem st0.mem
        (st0.sp.toNat - stackBudget) st0.sp.toNat
        ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)

/-- Predicate stating that every function call of `ctx` up to `evalV2Core` fuel `maxFuel`
    satisfies `CalleeContractTrap64`. -/
def FuncTrappedAt64 (ctx : ProgCtx64) (maxFuel : Nat) : Prop :=
  ∀ {callee : Nat} {cf : FunctionV2} {cfp : AArch64FuncPlan} {cb0 : BlockV2}
    {args : List UInt64} {cenv : List UInt64} {initMem : List UInt8}
    {fuel : Nat} {st0 : MachineState} {stackBudget : Nat},
    fuel ≤ maxFuel →
    ctx.m.functions[callee]? = some cf →
    ctx.plan.funcs[callee]? = some cfp →
    cf.blocks[0]? = some cb0 →
    bindParams cf.valueTypes.length cf.valueTypes cb0.params args = .ok cenv →
    evalV2Core ctx.m fuel initMem (.block callee 0 cenv) = .error .trapped →
    stackBudget ≤ st0.sp.toNat →
    planFrameWeightA64 ctx.plan callee +
      evalV2CorePeak (planFrameWeightA64 ctx.plan) ctx.m fuel initMem (.block callee 0 cenv) ≤ stackBudget →
    st0.sp.toNat % 16 = 0 →
    (readRegZr st0 regLr).toNat % 4 = 0 →
    MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length)
      (st0.sp.toNat - stackBudget) st0.sp.toNat →
    MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)
      (st0.sp.toNat - stackBudget) st0.sp.toNat →
    CodeLoaded st0.mem ctx.basePc ctx.codeBytes →
    LinearMemLoaded st0.mem ctx.memBase initMem →
    st0.pc = ctx.basePc + UInt64.ofNat (cfp.entryIdx * 4) →
    (ctx.m.memSize > 0 → readRegZr st0 regX0 = ctx.memBase) →
    (∀ (k : Nat) (v : UInt64), args[k]? = some v →
      readRegZr st0 ((if ctx.m.memSize > 0 then regX1 else regX0) + k) = v) →
    args.length = cb0.params.length →
    ∃ (steps : Nat) (trapPc : UInt64) (stFinal : MachineState),
      trapPc.toNat % 4 = 0 ∧
      ctx.basePc.toNat ≤ trapPc.toNat ∧
      trapPc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length ∧
      runStepsUnified steps st0 = .ok stFinal ∧
      (∀ k, k ≤ steps → ∀ s, runStepsUnified k st0 = .ok s →
        CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
        MemEqOutside2 s.mem st0.mem
          (st0.sp.toNat - stackBudget) st0.sp.toNat
          ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
      stFinal.pc = trapPc ∧
      CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
      MemEqOutside2 stFinal.mem st0.mem
        (st0.sp.toNat - stackBudget) st0.sp.toNat
        ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
      readWordLE stFinal.mem trapPc = some 0x14000000 ∧
      decodeA64Word 0x14000000 = some (.b 0) ∧
      stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 }

/-- Helper: `bindParams` is always ok-and-masked when the parameter list is validated. -/
private theorem checkEdgeArgs_masked_of_rel {f : FunctionV2} {nodes : List Sym64}
    {params effs : List UInt64} {memBase : UInt64} {env : List UInt64} {st : IrLowerStateA64}
    {defB : List Bool} {tb : BlockV2} {target : Nat} {edgeArgs syms : List Nat} {nextArgs : List UInt64}
    (hrel : IrEnvRelA64 f nodes params effs memBase env st)
    (hEdge : checkEdgeArgs f defB target edgeArgs = true)
    (htb : f.blocks[target]? = some tb)
    (hgS : gatherSyms st.valSym st.valDef edgeArgs = some syms)
    (hga : gatherArgs env edgeArgs = .ok nextArgs) :
    ∀ (j p : Nat) (v : UInt64) (ty : IntTy), tb.params[j]? = some p → nextArgs[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v := by
  unfold checkEdgeArgs at hEdge; simp only [htb, Bool.and_eq_true] at hEdge
  have hall := List.all_eq_true.mp hEdge.2
  have hgo : ∀ (as ps ss : List Nat) (vs : List UInt64),
      (∀ x ∈ as.zip ps, (match defB[x.1]?, f.valueTypes[x.1]?, f.valueTypes[x.2]? with
        | some true, some ta, some tp => ta == tp | _, _, _ => false) = true) →
      gatherSyms st.valSym st.valDef as = some ss →
      gatherArgs env as = .ok vs →
      ∀ (j p : Nat) (v : UInt64) (ty : IntTy), ps[j]? = some p → vs[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v := by
    intro as; induction as with
    | nil =>
        intro ps ss vs _ _ hga j p v ty _ hv _
        simp [gatherArgs] at hga; subst hga; simp at hv
    | cons a rest ih =>
        intro ps ss vs hpair hgs hga j p v ty hp hv hty
        cases ps with
        | nil => simp at hp
        | cons p0 pRest =>
            simp only [gatherSyms] at hgs
            cases hsa : st.valSym[a]? with
            | none => simp [hsa] at hgs
            | some sa =>
                cases hda : st.valDef[a]? with
                | none => simp [hsa, hda] at hgs
                | some ba => cases ba with | false => simp [hsa, hda] at hgs | true =>
                  simp only [hsa, hda] at hgs
                  cases hgsR : gatherSyms st.valSym st.valDef rest with
                  | none => simp [hgsR] at hgs
                  | some ssR =>
                      simp only [hgsR, Option.some.injEq] at hgs
                      simp only [gatherArgs] at hga
                      cases hva : env[a]? with
                      | none => simp [hva] at hga
                      | some va =>
                          simp only [hva] at hga
                          cases hgaR : gatherArgs env rest with
                          | error _ => simp [hgaR] at hga
                          | ok vsR =>
                              simp only [hgaR, Except.ok.injEq] at hga; subst hga
                              cases j with
                              | zero =>
                                  simp at hp hv; subst hp; subst hv
                                  have h0 := hpair (a, p0) (List.mem_cons_self ..)
                                  cases hdb : defB[a]? with
                                  | none => simp [hdb] at h0
                                  | some b => cases b with | false => simp [hdb] at h0 | true =>
                                    cases hta : f.valueTypes[a]? with
                                    | none => simp [hdb, hta] at h0
                                    | some ta =>
                                        simp only [hdb, hta, hty, beq_iff_eq] at h0
                                        subst h0
                                        exact (irEnvRelA64_get hrel hda hsa hva hta).2
                              | succ j' =>
                                  exact ih pRest ssR vsR (fun x hx => hpair x (List.mem_cons_of_mem _ hx))
                                    hgsR hgaR j' p v ty hp hv hty
  exact hgo edgeArgs tb.params syms nextArgs hall hgS hga

private theorem initParamLocsAux_arena_ext {fplan : AArch64FuncPlan} {hasMem : Bool} :
    ∀ {nodes nodes' : List Sym64} {locs : List AArch64ValLoc} {i : Nat} {sym sym' : SymMachState},
      initParamLocsAux fplan hasMem nodes locs i sym = some (nodes', sym') →
      ArenaExtends nodes nodes'
  | _, _, [], _, _, _, h => by simp [initParamLocsAux] at h; rw [← h.1]; exact ArenaExtends.refl _
  | nodes, nodes', loc :: rest, i, sym, sym', h => by
      simp only [initParamLocsAux] at h
      split at h; · cases h
      cases loc with
      | reg64 r =>
          cases hr : sym.regs[r]? with
          | none => simp [hr] at h
          | some v =>
              simp only [hr] at h; split at h; · cases h
              exact (intern64_ext nodes (.param i)).trans (initParamLocsAux_arena_ext h)
      | spill64 s =>
          cases hs : sym.spills[s]? with
          | none => simp [hs] at h
          | some v =>
              simp only [hs] at h; split at h; · cases h
              exact (intern64_ext nodes (.param i)).trans (initParamLocsAux_arena_ext h)

private theorem progCtx_term_edges (ctx : ProgCtx64) {fi bi : Nat} {f : FunctionV2} {b : BlockV2}
    (hf : ctx.m.functions[fi]? = some f) (hb : f.blocks[bi]? = some b) :
    (∀ target args, b.term = .jump target args → ∃ defB, checkEdgeArgs f defB target args = true) ∧
    (∀ c tt ta et ea, b.term = .brIf c tt ta et ea →
      ∃ defB, checkEdgeArgs f defB tt ta = true ∧ checkEdgeArgs f defB et ea = true) := by
  have hMod := ctx.hValMod
  unfold validateModuleV2 at hMod; simp only [Bool.and_eq_true] at hMod
  have hvf : validateFunctionV2 ctx.m f = true := List.all_eq_true.mp hMod.2 f (List.mem_of_getElem? hf)
  unfold validateFunctionV2 at hvf
  split at hvf; · cases hvf
  cases hb0 : f.blocks[0]? with
  | none => simp [hb0] at hvf
  | some b0 =>
      simp only [hb0] at hvf; split at hvf; · cases hvf
      obtain ⟨d0, d1, hvb⟩ := validateFunctionV2_go_mem f.blocks _ hvf b (List.mem_of_getElem? hb)
      unfold validateSingleBlockV2 at hvb; dsimp only at hvb
      cases hp : validateBlockParams f.valueTypes.length b.params d0 (List.replicate f.valueTypes.length false) with
      | none => simp [hp] at hvb
      | some pp =>
          simp only [hp] at hvb
          cases hi : validateBlockInstrs ctx.m f b.instrs pp.1 pp.2 with
          | none => simp [hi] at hvb
          | some pd =>
              simp only [hi] at hvb
              cases ht : b.term with
              | trap =>
                  exact ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
              | ret v =>
                  exact ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
              | jump target args =>
                  simp only [ht] at hvb
                  split at hvb; rotate_left; · cases hvb
                  rename_i hok
                  exact ⟨fun t a h => by cases h; exact ⟨pd.2, hok⟩, fun _ _ _ _ _ h => (by cases h)⟩
              | brIf c tt ta et ea =>
                  simp only [ht] at hvb
                  split at hvb; rotate_left; · cases hvb
                  rename_i hok
                  simp only [Bool.and_eq_true] at hok
                  exact ⟨fun _ _ h => (by cases h), fun c' tt' ta' et' ea' h => by cases h; exact ⟨pd.2, hok.1.2, hok.2⟩⟩

private theorem initParamLocsAux_preserves_x28 {fplan : AArch64FuncPlan} {hasMem : Bool} :
    ∀ {nodes nodes' : List Sym64} {locs : List AArch64ValLoc} {i : Nat} {sym sym' : SymMachState},
      hasMem = true →
      initParamLocsAux fplan hasMem nodes locs i sym = some (nodes', sym') →
      sym'.regs[regX28]? = sym.regs[regX28]?
  | _, _, [], _, _, _, _, h => by simp [initParamLocsAux] at h; rw [← h.2]
  | nodes, nodes', loc :: rest, i, sym, sym', hm, h => by
      simp only [initParamLocsAux] at h
      split at h; · cases h
      rename_i hlvB
      have hlv : checkLocValid loc fplan true = true := by
        subst hm; cases h' : checkLocValid loc fplan true <;> simp [h'] at hlvB ⊢
      cases loc with
      | reg64 r =>
          obtain ⟨_, _, _, _, _, _, hx28, _⟩ := checkLocValid_reg hlv
          have hne := hx28 rfl
          cases hr : sym.regs[r]? with
          | none => simp [hr] at h
          | some v =>
              simp only [hr] at h
              split at h
              · cases h
              · exact (initParamLocsAux_preserves_x28 hm h).trans (by simp [List.getElem?_set_ne hne])
      | spill64 s =>
          cases hs : sym.spills[s]? with
          | none => simp [hs] at h
          | some v =>
              simp only [hs] at h
              split at h
              · cases h
              · exact initParamLocsAux_preserves_x28 (sym := { sym with spills := sym.spills.set s (intern64 nodes (.param i)).2 }) hm h

private theorem initParamLocsAux_effects {fplan : AArch64FuncPlan} {hasMem : Bool} :
    ∀ {nodes nodes' : List Sym64} {locs : List AArch64ValLoc} {i : Nat} {sym sym' : SymMachState},
      initParamLocsAux fplan hasMem nodes locs i sym = some (nodes', sym') →
      sym'.effects = sym.effects
  | _, _, [], _, _, _, h => by simp [initParamLocsAux] at h; rw [← h.2]
  | nodes, nodes', loc :: rest, i, sym, sym', h => by
      simp only [initParamLocsAux] at h
      split at h; · cases h
      cases loc with
      | reg64 r =>
          cases hr : sym.regs[r]? with
          | none => simp [hr] at h
          | some v =>
              simp only [hr] at h; split at h; · cases h
              exact (initParamLocsAux_effects h).trans rfl
      | spill64 s =>
          cases hs : sym.spills[s]? with
          | none => simp [hs] at h
          | some v =>
              simp only [hs] at h; split at h; · cases h
              exact (initParamLocsAux_effects h).trans rfl

private theorem initParamLocs_effects {fplan : AArch64FuncPlan} {hasMem : Bool}
    {nodes nodes' : List Sym64} {params : List Nat} {locs : List AArch64ValLoc} {sym sym' : SymMachState}
    (h : initParamLocs nodes fplan params locs hasMem sym = some (nodes', sym')) :
    sym'.effects = sym.effects := by
  unfold initParamLocs at h; split at h; · cases h
  exact initParamLocsAux_effects h

private theorem zext32_beq_zero_iff {ty : IntTy} {v : UInt64}
    (h32 : ty.is64 = false) (hm : maskVal ty v = v) :
    (zext32 v == 0) = (v == 0) := by
  have hlt : v.toNat < 2 ^ 32 := by
    rw [← hm]; unfold maskVal
    cases ty with
    | i64 | u64 => simp [IntTy.is64] at h32
    | i8 | u8 => rw [UInt64.toNat_and]; change (v.toNat &&& (2 ^ 8 - 1)) < 2 ^ 32; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    | i16 | u16 => rw [UInt64.toNat_and]; change (v.toNat &&& (2 ^ 16 - 1)) < 2 ^ 32; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    | i32 | u32 => rw [UInt64.toNat_and]; change (v.toNat &&& (2 ^ 32 - 1)) < 2 ^ 32; rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  have heq : zext32 v = v := by
    apply UInt64.toNat_inj.mp; unfold zext32; rw [UInt64.toNat_and]
    change v.toNat &&& (2 ^ 32 - 1) = v.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  rw [heq]

set_option maxHeartbeats 600000 in
private theorem execBlock_sound_core {ctx : ProgCtx64} {fi : Nat} {f : FunctionV2} {fplan : AArch64FuncPlan}
    {fw : Nat → Nat} {peakBound maxFuel : Nat} {initSp : UInt64} {stackBudget : Nat}
    {origFp origLr : UInt64} {savedVals : Reg → UInt64}
    (hf : ctx.m.functions[fi]? = some f)
    (_hfp : ctx.plan.funcs[fi]? = some fplan)
    (hPro : validateFuncPrologue ctx.m ctx.plan f fplan ctx.prog = true)
    (hBlocks : validateFuncBlocksA64Aux ctx.m ctx.plan f fplan ctx.prog f.blocks.length 0 = true)
    (hSpAlign : initSp.toNat % 16 = 0)
    (hBudgetLe : stackBudget ≤ initSp.toNat)
    (hStackBound : initSp.toNat + fplan.frameBytes ≤ 2 ^ 64)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length)
      (initSp.toNat - stackBudget) (initSp.toNat + fplan.frameBytes))
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)
      (initSp.toNat - stackBudget) (initSp.toNat + fplan.frameBytes))
    (hCallPeak : peakBound ≤ stackBudget)
    (hCallee : CalleeContract64 ctx fw peakBound maxFuel)
    (hLrAl : origLr.toNat % 4 = 0) :
    ∀ {fuel : Nat} {bi : Nat} {block : BlockV2} {bplan : AArch64BlockPlan}
      {paramVals env0 : List UInt64} {curMem finalMem : List UInt8}
      {retVal : UInt64} {finalFuel : Nat} {st : MachineState},
      fuel ≤ maxFuel →
      f.blocks[bi]? = some block →
      fplan.blocks[bi]? = some bplan →
      bindParams f.valueTypes.length f.valueTypes block.params paramVals = .ok env0 →
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy), block.params[j]? = some p →
        paramVals[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v) →
      evalV2Core ctx.m fuel curMem (.block fi bi env0) = .ok (retVal, finalMem, finalFuel) →
      evalV2CorePeak fw ctx.m fuel curMem (.block fi bi env0) ≤ peakBound →
      curMem.length = ctx.m.memSize →
      st.pc = ctx.basePc + UInt64.ofNat (bplan.startIdx * 4) →
      st.sp = initSp →
      CodeLoaded st.mem ctx.basePc ctx.codeBytes →
      LinearMemLoaded st.mem ctx.memBase curMem →
      (ctx.m.memSize > 0 → readRegZr st regX28 = ctx.memBase) →
      LocsLoadedA64 fplan initSp st bplan.paramLocs paramVals →
      readDWordLE st.mem (initSp + UInt64.ofNat (fplan.frameBytes - 16)) = some origFp →
      readDWordLE st.mem (initSp + UInt64.ofNat (fplan.frameBytes - 8)) = some origLr →
      (∀ k r, fplan.savedRegs[k]? = some r →
        readDWordLE st.mem (initSp + UInt64.ofNat (fplan.frameBytes - 24 - k * 8)) = some (savedVals r)) →
      ∃ (steps : Nat) (stFinal : MachineState),
        runStepsUnified steps st = .ok stFinal ∧
        (∀ k, k < steps → ∀ s, runStepsUnified k st = .ok s →
          ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
        (∀ k, k ≤ steps → ∀ s, runStepsUnified k st = .ok s →
          CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
          MemEqOutside2 s.mem st.mem (initSp.toNat - stackBudget) (initSp.toNat + fplan.spillSlots * 8)
            ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
        stFinal.pc = origLr ∧
        stFinal.sp = initSp + UInt64.ofNat fplan.frameBytes ∧
        readRegZr stFinal regX0 = retVal ∧
        readRegZr stFinal regFp = origFp ∧
        (∀ r, r ∈ fplan.savedRegs → readRegZr stFinal r = savedVals r) ∧
        (∀ r, r ∉ fplan.savedRegs → r ≠ regFp → r ≠ regLr →
          (isCalleeSavedRegA64 r = true → readRegZr stFinal r = readRegZr st r)) ∧
        CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
        LinearMemLoaded stFinal.mem ctx.memBase finalMem ∧
        MemEqOutside2 stFinal.mem st.mem (initSp.toNat - stackBudget) (initSp.toNat + fplan.spillSlots * 8)
          ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) := by
  intro fuel
  obtain ⟨hFbLo, hFbHi, hFbAl, hSrv, _, hSpFit, hBlen, _⟩ := validateFuncPrologue_extract hPro
  let stackLo := initSp.toNat - stackBudget
  let stackHi := initSp.toNat + fplan.spillSlots * 8
  have hStackLo : stackLo ≤ initSp.toNat := by omega
  have hStackHiSp : initSp.toNat + fplan.spillSlots * 8 ≤ stackHi := Nat.le_refl _
  have hStackBoundSp : stackHi ≤ 2 ^ 64 := by omega
  have hBudgetLo : stackLo ≤ initSp.toNat - stackBudget := Nat.le_refl _
  have hCodeStackT : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length) stackLo stackHi :=
    memDisjoint64_sub_right hCodeStack (Nat.le_refl _) (by omega)
  have hMemStackT : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) stackLo stackHi :=
    memDisjoint64_sub_right hMemStack (Nat.le_refl _) (by omega)
  refine Nat.strongRecOn fuel fun fuel ih bi block bplan paramVals env0 curMem finalMem retVal finalFuel st
      hFuelLe hb hbp hBp hMasked hEv hPeak hMemLen hPc hSp hCode hLin hX28 hLocs hFpMem hLrMem hSavedMem => by
    have hBVal : validateSingleAArch64Block ctx.m ctx.plan f fplan ctx.prog bi = true :=
      validateFuncBlocksA64Aux_get hBlocks (Nat.zero_le _) (by
        have := lt_length_of_getElem?_some hb; omega)
    have hBEndLe : bplan.endIdx ≤ ctx.prog.length := (validateSingleAArch64Block_startIdx_le hBVal hbp).2
    obtain ⟨hInstrWf, hCallTy, hRetTy, hBrIfTy⟩ := progCtx_block_props ctx hf hb
    have hCallArgTy := progCtx_block_callArgTy ctx hf hb
    obtain ⟨hJumpEdge, hBrIfEdge⟩ := progCtx_term_edges ctx hf hb
    have hB0Valid := validateSingleAArch64Block_get_paramLocs_valid hBVal hbp
    unfold validateSingleAArch64Block at hBVal; dsimp only at hBVal
    simp only [hb, hbp] at hBVal
    split at hBVal; · cases hBVal
    rename_i hHdr
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Nat.not_lt, Classical.not_not] at hHdr
    obtain ⟨⟨⟨hStartLeEnd, hEndLeProg⟩, hLocLen⟩, _⟩ := hHdr
    cases hLower : lowerIrBlockSymA64 [] ctx.m f block with
    | none => simp [hLower] at hBVal
    | some pL =>
        simp only [hLower] at hBVal
        split at hBVal; · cases hBVal
        let n0 := pL.1; let irSym := pL.2
        let mbPair := intern64 n0 .memBase
        let st0Sym : SymMachState :=
          { regs := (List.replicate 32 noSym).set regX28 (if ctx.m.memSize > 0 then mbPair.2 else noSym),
            spills := List.replicate fplan.spillSlots noSym, effects := [], flags := none }
        split at hBVal
        · cases hBVal
        · rename_i n2 st1Sym hInitP
          -- Lowering simulation via `bindIrBlockParamsA64_sim` + `irLowerInstrsA64_sim`.
          · rw [evalV2Core] at hEv; simp only [hf, hb] at hEv
            simp only [evalV2CorePeak, hf, hb] at hPeak
            have hBp' := hBp
            unfold bindParams at hBp'; split at hBp'; · cases hBp'
            rename_i hplen
            have hplenEq : block.params.length = paramVals.length := by
              cases h : (block.params.length != paramVals.length) <;> simp [h] at hplen
              exact beq_iff_eq.mp (by simpa [bne] using h)
            unfold lowerIrBlockSymA64 at hLower; dsimp only at hLower
            let irSt0 : IrLowerStateA64 := { valSym := List.replicate f.valueTypes.length 0, valDef := List.replicate f.valueTypes.length false, effects := [] }
            have hwf0 : Sym64Wf ([] : List Sym64) := fun _ hi => by cases hi
            have hrel0 : IrEnvRelA64 f [] paramVals [] ctx.memBase (List.replicate f.valueTypes.length 0) irSt0 :=
              ⟨List.length_replicate .., List.length_replicate .., List.length_replicate .., rfl,
               fun id hid => by simp only [irSt0, List.getElem?_replicate, hid, ↓reduceIte]⟩
            cases hbpL : bindIrBlockParamsA64 f.valueTypes.length [] block.params 0
                { valSym := List.replicate f.valueTypes.length 0, valDef := List.replicate f.valueTypes.length false, effects := [] } with
            | none => simp [hbpL] at hLower
            | some p1 =>
                simp only [hbpL] at hLower
                cases hiL : irLowerInstrsA64 ctx.m f.valueTypes.length p1.1 block.instrs p1.2 with
                | none => simp [hiL] at hLower
                | some p2 =>
                    simp only [hiL] at hLower
                    obtain ⟨he1L, hw1L, hrel1L⟩ := bindIrBlockParamsA64_sim hwf0 hrel0
                      (fun i p ty v hp ht hv => hMasked i p v ty hp hv ht) hbpL env0 hplenEq hBp'
                    obtain ⟨_, _, _, _, heff1L⟩ := bindIrBlockParamsA64_wf hwf0 hbpL
                    have hfinL : n0 = (c64 p2.1 0).1 ∧ irSym.effects = p2.2.effects := by
                      cases htm : block.term with
                      | trap => simp only [htm, Option.some.injEq] at hLower; exact ⟨(congrArg Prod.fst hLower).symm, by rw [show irSym = (Prod.snd pL) from rfl, ← hLower]⟩
                      | ret val =>
                          simp only [htm] at hLower; split at hLower; rotate_left; cases hLower
                          cases hd : p2.2.valDef[val]? with
                          | none => simp [hd] at hLower
                          | some b => cases b with | false => simp [hd] at hLower | true =>
                            cases hs : p2.2.valSym[val]? with
                            | none => simp [hd, hs] at hLower
                            | some _ => simp only [hd, hs, Option.some.injEq] at hLower; exact ⟨(congrArg Prod.fst hLower).symm, by rw [show irSym = (Prod.snd pL) from rfl, ← hLower]⟩
                      | jump _ args =>
                          simp only [htm] at hLower
                          cases hg : gatherSyms p2.2.valSym p2.2.valDef args with
                          | none => simp [hg] at hLower
                          | some _ => simp only [hg, Option.some.injEq] at hLower; exact ⟨(congrArg Prod.fst hLower).symm, by rw [show irSym = (Prod.snd pL) from rfl, ← hLower]⟩
                      | brIf cond _ ta _ ea =>
                          simp only [htm] at hLower; split at hLower; rotate_left; cases hLower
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
                                | some _ => simp only [hd, hs, hg1, hg2, Option.some.injEq] at hLower; exact ⟨(congrArg Prod.fst hLower).symm, by rw [show irSym = (Prod.snd pL) from rfl, ← hLower]⟩
                    obtain ⟨eI, allEffs, memMid, fuelMid, envMid, he2L, hw2L, heff2L, hvlen2L, hmlen2L, hfle2L, hex2L, hrel2L, hevMid, hpkMid⟩ :=
                      irLowerInstrsA64_sim hw1L hInstrWf hCallTy hCallArgTy hrel1L hiL hEv hPeak
                    have hc0 := c64_spec ⟨paramVals, allEffs, ctx.memBase⟩ p2.1 0 hw2L
                    have hwfN0 : Sym64Wf n0 := hfinL.1 ▸ hc0.2.1
                    have hrel3L : IrEnvRelA64 f n0 paramVals allEffs ctx.memBase envMid p2.2 :=
                      hfinL.1 ▸ irEnvRelA64_ext hc0.1 (by simpa using hrel2L)
                    have hex3L : ExecA64MachEffects fw peakBound ctx.m n0 paramVals ctx.memBase irSym.effects [] curMem fuel allEffs memMid fuelMid := by
                      rw [hfinL.1, hfinL.2, heff2L, heff1L, List.nil_append]
                      exact execA64MachEffects_ext hc0.1 (by simpa using hex2L)
                    have hEffLenAll : allEffs.length = irSym.effects.length := by
                      rw [hfinL.2, heff2L, heff1L, List.nil_append] at *; simpa using hvlen2L
                    have hSt1Eff : st1Sym.effects = [] := by
                      have := initParamLocs_effects hInitP; simpa [st0Sym] using this
                    -- Build initial `SymMachRel` after `initParamLocs`
                    have hMbSpec := intern64_spec n0 .memBase hwfN0 trivial
                    have hRel0 : SymMachRel mbPair.1 ⟨paramVals, [], ctx.memBase⟩ fplan initSp st0Sym st := by
                      refine ⟨by simp [st0Sym], List.length_replicate .., hSp, ?_, ?_, ?_, fun _ hc => by cases hc⟩
                      · simp only [st0Sym]; rw [List.getElem?_set_ne (by decide), List.getElem?_replicate]; simp [regLr]
                      · intro r hr s hs hne _ _ _
                        simp only [st0Sym] at hs
                        by_cases h28 : r = regX28
                        · subst h28
                          rw [List.getElem?_set_self (by simp [regX28])] at hs
                          cases Option.some.inj hs
                          by_cases hm : ctx.m.memSize > 0
                          · simp only [hm, ↓reduceIte] at *
                            exact ⟨ctx.memBase, evalSym64_memBase_eq _ hMbSpec.2.2.2, hX28 hm⟩
                          · simp only [hm, ↓reduceIte] at hne; exact absurd rfl hne
                        · rw [List.getElem?_set_ne (Ne.symm h28), List.getElem?_replicate] at hs
                          simp only [hr, ↓reduceIte] at hs; exact absurd (Option.some.inj hs).symm hne
                      · intro k hk s hs hne
                        simp only [st0Sym, List.getElem?_replicate, hk, ↓reduceIte] at hs
                        exact absurd (Option.some.inj hs).symm hne
                    unfold initParamLocs at hInitP; split at hInitP; · cases hInitP
                    have hExtP := initParamLocsAux_arena_ext hInitP
                    obtain ⟨_, hwfN2, hRelN2⟩ := initParamLocsAux_sound hMbSpec.2.1 hRel0 hInitP
                      (by omega) (fun j l v hl hv => hLocs.2 j l v hl (by simpa using hv))
                    have hExtEnd : ArenaExtends n0 n2 := hMbSpec.1.trans hExtP
                    have hSavePres : ∀ (stE : MachineState),
                        MemEqOutside2 stE.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) →
                        (readDWordLE stE.mem (initSp + UInt64.ofNat (fplan.frameBytes - 16)) = some origFp ∧
                         readDWordLE stE.mem (initSp + UInt64.ofNat (fplan.frameBytes - 8)) = some origLr ∧
                         (∀ k r, fplan.savedRegs[k]? = some r →
                           readDWordLE stE.mem (initSp + UInt64.ofNat (fplan.frameBytes - 24 - k * 8)) = some (savedVals r))) := by
                      intro stE hEqSp
                      have hslot : ∀ off, fplan.spillSlots * 8 ≤ off → off + 8 ≤ fplan.frameBytes →
                          readDWordLE stE.mem (initSp + UInt64.ofNat off) = readDWordLE st.mem (initSp + UInt64.ofNat off) := by
                        intro off hlo hhi
                        have hna := u64_add_ofNat_toNat (base := initSp) (k := off) (by omega)
                        have hEqAt : ∀ j < 8, stE.mem (initSp + UInt64.ofNat off + UInt64.ofNat j) =
                            st.mem (initSp + UInt64.ofNat off + UInt64.ofNat j) := by
                          intro j hj
                          have ha : (initSp + UInt64.ofNat off + UInt64.ofNat j).toNat = initSp.toNat + off + j := by
                            rw [u64_add_ofNat_toNat (by rw [hna]; omega), hna]
                          have h1 : (initSp + UInt64.ofNat off + UInt64.ofNat j).toNat < stackLo ∨
                              stackHi ≤ (initSp + UInt64.ofNat off + UInt64.ofNat j).toNat := by
                            right; omega
                          have h2 : (initSp + UInt64.ofNat off + UInt64.ofNat j).toNat < ctx.memBase.toNat ∨
                              ctx.memBase.toNat + ctx.m.memSize ≤ (initSp + UInt64.ofNat off + UInt64.ofNat j).toNat := by
                            by_cases hlt : (initSp + UInt64.ofNat off + UInt64.ofNat j).toNat < ctx.memBase.toNat
                            · exact Or.inl hlt
                            · right; exact Nat.le_of_not_lt fun hlt2 =>
                                hMemStack _ ⟨Nat.le_of_not_lt hlt, hlt2, by omega, by omega⟩
                          exact hEqSp _ h1 h2
                        unfold readDWordLE
                        have b0 := hEqAt 0 (by omega); rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at b0
                        have b1 := hEqAt 1 (by omega); rw [show UInt64.ofNat 1 = 1 from rfl] at b1
                        have b2 := hEqAt 2 (by omega); rw [show UInt64.ofNat 2 = 2 from rfl] at b2
                        have b3 := hEqAt 3 (by omega); rw [show UInt64.ofNat 3 = 3 from rfl] at b3
                        have b4 := hEqAt 4 (by omega); rw [show UInt64.ofNat 4 = 4 from rfl] at b4
                        have b5 := hEqAt 5 (by omega); rw [show UInt64.ofNat 5 = 5 from rfl] at b5
                        have b6 := hEqAt 6 (by omega); rw [show UInt64.ofNat 6 = 6 from rfl] at b6
                        have b7 := hEqAt 7 (by omega); rw [show UInt64.ofNat 7 = 7 from rfl] at b7
                        simp only [b0, b1, b2, b3, b4, b5, b6, b7]
                      refine ⟨by rw [hslot (fplan.frameBytes - 16) (by omega) (by omega)]; exact hFpMem,
                              by rw [hslot (fplan.frameBytes - 8) (by omega) (by omega)]; exact hLrMem,
                              fun k r hr => by
                                have hk := lt_length_of_getElem?_some hr
                                rw [hslot (fplan.frameBytes - 24 - k * 8) (by omega) (by omega)]
                                exact hSavedMem k r hr⟩
                    have hPresCs : ∀ {stE : MachineState},
                        (∀ r, r ≠ regFp → r ≠ regLr →
                          (isCalleeSavedRegA64 r = true → fplan.savedRegs.contains r = false → readRegZr stE r = readRegZr st r)) →
                        ∀ r, r ∉ fplan.savedRegs → r ≠ regFp → r ≠ regLr →
                          isCalleeSavedRegA64 r = true → readRegZr stE r = readRegZr st r := by
                      intro stE h r hnm hfp' hlr' hcs
                      exact h r hfp' hlr' hcs (by
                        cases hc : fplan.savedRegs.contains r
                        · rfl
                        · exact absurd (List.contains_iff_mem.mp hc) hnm)
                    -- `hX28` is preserved across every body instruction (`allowX28 = false`).
                    -- Dispatch on terminator
                    rw [evalV2Core.eq_def] at hevMid; dsimp only at hevMid; simp only [hf, hb] at hevMid
                    simp only [evalV2CorePeak, hf, hb] at hpkMid
                    cases ht : block.term with
                    | trap => simp [ht] at hevMid
                    | ret val =>
                        simp only [ht] at hBVal hLower hevMid
                        split at hBVal; · cases hBVal
                        rename_i hEpLen
                        cases hRng : symExecRange n2 ctx.m ctx.plan fplan ctx.prog bplan.startIdx (bplan.endIdx - (fplan.savedRegs.length + 4)) true false st1Sym with
                        | none => simp [hRng] at hBVal
                        | some pR =>
                            simp only [hRng] at hBVal
                            split at hBVal; · cases hBVal
                            rename_i hEffEqB
                            cases hRx0 : readSymReg pR.1 pR.2 regX0 with
                            | none => simp [hRx0] at hBVal
                            | some pX =>
                                simp only [hRx0] at hBVal
                                split at hBVal; · cases hBVal
                                rename_i hRvEq
                                split at hBVal; · cases hBVal
                                rename_i hRestChk
                                cases he0 : ctx.prog[bplan.endIdx - (fplan.savedRegs.length + 4) + fplan.savedRegs.length]? with
                                | none => simp [he0] at hBVal
                                | some i0 =>
                                  cases he1 : ctx.prog[bplan.endIdx - (fplan.savedRegs.length + 4) + fplan.savedRegs.length + 1]? with
                                  | none => simp [he0, he1] at hBVal
                                  | some i1 =>
                                    cases he2 : ctx.prog[bplan.endIdx - (fplan.savedRegs.length + 4) + fplan.savedRegs.length + 2]? with
                                    | none => simp [he0, he1, he2] at hBVal
                                    | some i2 =>
                                      cases he3 : ctx.prog[bplan.endIdx - (fplan.savedRegs.length + 4) + fplan.savedRegs.length + 3]? with
                                      | none => simp [he0, he1, he2, he3] at hBVal
                                      | some i3 =>
                                        simp only [he0, he1, he2, he3, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hBVal
                                        obtain ⟨⟨⟨⟨_, hc0e⟩, hc1e⟩, hc2e⟩, hc3e⟩ := hBVal
                                        cases hd : p2.2.valDef[val]? with
                                        | none => simp [hd] at hLower
                                        | some b => cases b with | false => simp [hd] at hLower | true =>
                                          cases hs : p2.2.valSym[val]? with
                                          | none => simp [hd, hs] at hLower
                                          | some rvSym =>
                                              simp [hd, hs] at hLower; obtain ⟨_, rfl⟩ := hLower
                                              cases hval : envMid[val]? with
                                              | none => simp [hval] at hevMid
                                              | some v =>
                                                  simp [hval] at hevMid; obtain ⟨rfl, rfl, rfl⟩ := hevMid
                                                  have hty := hRetTy val ht
                                                  obtain ⟨hevR, hmR⟩ := irEnvRelA64_get hrel3L hd hs hval hty
                                                  have hEffEq : pR.2.effects = irSym.effects := by
                                                    by_cases he : pR.2.effects = irSym.effects
                                                    · exact he
                                                    · exfalso; exact hEffEqB (by rw [← hfinL.2]; simp [bne, beq_false_of_ne he])
                                                  have hRv : pX.2 = rvSym := by
                                                    by_cases he : pX.2 = rvSym
                                                    · exact he
                                                    · exfalso; exact hRvEq (by simp [bne, beq_false_of_ne he])
                                                  have hRest : checkEpilogueRestores ctx.prog fplan.savedRegs fplan.frameBytes
                                                      (bplan.endIdx - (fplan.savedRegs.length + 4)) = true := by
                                                    cases h' : checkEpilogueRestores ctx.prog fplan.savedRegs fplan.frameBytes
                                                        (bplan.endIdx - (fplan.savedRegs.length + 4)) <;> simp [h'] at hRestChk ⊢
                                                  obtain ⟨sR, stR, effsR, memR, fuelR, hRunR, hPcInR, hInvR, hPcR, hSpR,
                                                    hAeR, hWfR, hRelR, hEffLenR, hMemLenR, hCodeR, hLinR, hEqR, hExecR, hCsR, hFpR⟩ :=
                                                    symExecRange_sound_eff (by omega) hSpAlign hStackLo hStackHiSp hStackBoundSp
                                                      hBudgetLe hBudgetLo hCodeStackT hMemStackT hCallPeak hFuelLe hCallee
                                                      hwfN2 hExtEnd hRelN2 (by rw [hSt1Eff]; rfl) hMemLen hPc hCode hLin hRng hex3L
                                                      (by rw [hSt1Eff, hEffEq]; simp only [List.nil_append, List.length_nil, Nat.sub_zero, List.take_length])
                                                      (remEffs' := []) (by rw [hSt1Eff, hEffEq]; simp only [List.length_nil, Nat.sub_zero, List.drop_length])
                                                  cases hExecR
                                                  obtain ⟨heX, _, vx', hvx', hrx0'⟩ := readSymReg_sound hWfR hRelR hRx0
                                                  rw [hRv] at hvx'
                                                  have hevRX := evalSym64_ext ⟨paramVals, allEffs, ctx.memBase⟩ ((hExtEnd.trans hAeR).trans heX) hevR
                                                  rw [hevRX] at hvx'; cases Option.some.inj hvx'
                                                  obtain ⟨hFpR', hLrR', hSvR'⟩ := hSavePres stR hEqR
                                                  obtain ⟨sE, stF, hRunE, hPcInE, hMemE, hPcF, hSpF, hMemF, hX0F, hFpF, hSavedF, hOutF⟩ :=
                                                    epilogue_sound hFbLo hFbHi hFbAl hSrv hSpFit hSpAlign hStackBound
                                                      (by omega) hRest ⟨i0, he0, hc0e⟩ ⟨i1, he1, hc1e⟩ ⟨i2, he2, hc2e⟩ ⟨i3, he3, hc3e⟩
                                                      hLrAl hSpR hPcR hCodeR hFpR' hLrR' hSvR'
                                                  refine ⟨sR + sE, stF,
                                                    by rw [runStepsUnified_add sR sE st stR hRunR]; exact hRunE,
                                                    fun k hk s hr => by
                                                      by_cases h1 : k < sR
                                                      · exact hPcInR k h1 s hr
                                                      · have hsub := runStepsUnified_add sR (k - sR) st stR hRunR
                                                        rw [show sR + (k - sR) = k by omega] at hsub; rw [hsub] at hr
                                                        exact hPcInE (k - sR) (by omega) s hr,
                                                    fun k hk s hr => by
                                                      by_cases h1 : k ≤ sR
                                                      · exact hInvR k h1 s hr
                                                      · have hsub := runStepsUnified_add sR (k - sR) st stR hRunR
                                                        rw [show sR + (k - sR) = k by omega] at hsub; rw [hsub] at hr
                                                        have hm := hMemE (k - sR) (by omega) s hr
                                                        exact ⟨by rwa [hm], by rwa [hm]⟩,
                                                    hPcF, hSpF, by rw [hX0F, hrx0', hmR], hFpF, hSavedF,
                                                    fun r hnm hfp' hlr' hcs => by
                                                      rw [hOutF r hnm hfp' hlr']
                                                      exact hPresCs hCsR r hnm hfp' hlr' hcs,
                                                    by rwa [hMemF], by rwa [hMemF], by rwa [hMemF]⟩
                    | jump target args =>
                        simp only [ht] at hBVal hLower hevMid hpkMid
                        obtain ⟨defB, hEdgeChk⟩ := hJumpEdge target args ht
                        cases hgS : gatherSyms p2.2.valSym p2.2.valDef args with
                        | none => simp [hgS] at hLower
                        | some e1 =>
                            simp [hgS] at hLower; obtain ⟨_, rfl⟩ := hLower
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
                                            cases htbp : fplan.blocks[target]? with
                                            | none => simp [htbp] at hBVal
                                            | some tbp =>
                                                simp only [htbp] at hBVal
                                                cases hce : checkEdgeJump ctx.prog bplan.startIdx bplan.endIdx tbp.startIdx with
                                                | mk bodyEnd jumpOk =>
                                                    simp only [hce] at hBVal
                                                    split at hBVal; · cases hBVal
                                                    rename_i hjok
                                                    cases hRng : symExecRange n2 ctx.m ctx.plan fplan ctx.prog bplan.startIdx bodyEnd true false st1Sym with
                                                    | none => simp [hRng] at hBVal
                                                    | some pR =>
                                                        simp only [hRng, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hBVal
                                                        obtain ⟨⟨hEffEq, hn3Lt⟩, hLocsChk⟩ := hBVal
                                                        have hNextMask := checkEdgeArgs_masked_of_rel hrel3L hEdgeChk htb hgS hgA
                                                        have ⟨hlenE, hallE⟩ := gatherSyms_eval hrel3L hgS hgA
                                                        have hbodyLe : bplan.startIdx ≤ bodyEnd ∧ bodyEnd ≤ bplan.endIdx := by
                                                          unfold checkEdgeJump at hce; split at hce
                                                          · cases hl : ctx.prog[bplan.endIdx - 1]? with
                                                            | none => simp [hl] at hce; exact absurd (hce.2 ▸ hjok) (by decide)
                                                            | some ins =>
                                                                simp only [hl] at hce
                                                                cases hbJ : asBImm26 ins with
                                                                | none => simp [hbJ] at hce; omega
                                                                | some _ => simp [hbJ] at hce; omega
                                                          · simp at hce; omega
                                                        obtain ⟨sR, stR, effsR, memR, fuelR, hRunR, hPcInR, hInvR, hPcR, hSpR,
                                                          hAeR, hWfR, hRelR, hEffLenR, hMemLenR, hCodeR, hLinR, hEqR, hExecR, hCsR, hFpR⟩ :=
                                                            symExecRange_sound_eff hbodyLe.1 hSpAlign hStackLo hStackHiSp hStackBoundSp
                                                              hBudgetLe hBudgetLo hCodeStackT hMemStackT hCallPeak hFuelLe hCallee
                                                              hwfN2 hExtEnd hRelN2 (by rw [hSt1Eff]; rfl) hMemLen hPc hCode hLin hRng hex3L
                                                              (by rw [hSt1Eff, hEffEq, hfinL.2]; simp only [List.nil_append, List.length_nil, Nat.sub_zero, List.take_length])
                                                              (remEffs' := []) (by rw [hSt1Eff, hEffEq, hfinL.2]; simp only [List.length_nil, Nat.sub_zero, List.drop_length])
                                                        cases hExecR
                                                        have hTBVal : validateSingleAArch64Block ctx.m ctx.plan f fplan ctx.prog target = true :=
                                                          validateFuncBlocksA64Aux_get hBlocks (Nat.zero_le _) (by
                                                            have := lt_length_of_getElem?_some htb; omega)
                                                        have hTbpValid := validateSingleAArch64Block_get_paramLocs_valid hTBVal htbp
                                                        have hTbpEnd : tbp.startIdx ≤ ctx.prog.length := by
                                                          have hh := validateSingleAArch64Block_startIdx_le hTBVal htbp
                                                          exact Nat.le_trans hh.1 hh.2
                                                        have hLocsT : LocsLoadedA64 fplan initSp stR tbp.paramLocs nextArgs :=
                                                          checkLocsMatchSyms_sound hRelR hTbpValid hLocsChk
                                                            (by omega) (fun j s v hs hv => by
                                                              have hj := lt_length_of_getElem?_some hs
                                                              obtain ⟨v', hev', hv'⟩ := hallE j hj
                                                              rw [List.getElem?_eq_getElem hj] at hs; cases Option.some.inj hs
                                                              rw [hv] at hv'; cases Option.some.inj hv'
                                                              exact evalSym64_ext _ (hExtEnd.trans hAeR) hev')
                                                        have hStepTgt : ∃ jSteps stT,
                                                            jSteps ≤ 1 ∧
                                                            runStepsUnified jSteps stR = .ok stT ∧
                                                            (∀ k, k < jSteps → ∀ s, runStepsUnified k stR = .ok s →
                                                              ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
                                                            stT.pc = ctx.basePc + UInt64.ofNat (tbp.startIdx * 4) ∧
                                                            stT.sp = stR.sp ∧ stT.regs = stR.regs ∧ stT.mem = stR.mem := by
                                                          have hjok' : jumpOk = true := by cases hj : jumpOk with | false => simp [hj] at hjok | true => rfl
                                                          unfold checkEdgeJump at hce
                                                          by_cases hgt : bplan.endIdx > bplan.startIdx
                                                          · simp only [hgt, ↓reduceIte] at hce
                                                            cases hl : ctx.prog[bplan.endIdx - 1]? with
                                                            | none => simp [hl] at hce; exact absurd (hce.2 ▸ hjok') (by decide)
                                                            | some ins =>
                                                                simp only [hl] at hce
                                                                cases hbJ : asBImm26 ins with
                                                                | none =>
                                                                    simp only [hbJ, Prod.mk.injEq] at hce
                                                                    exact ⟨0, stR, by decide, rfl, fun _ hk => by omega, by rw [hPcR, ← hce.1, beq_iff_eq.mp (hce.2.trans hjok')], rfl, rfl, rfl⟩
                                                                | some imm26 =>
                                                                    simp only [hbJ, Prod.mk.injEq] at hce
                                                                    obtain ⟨hmE, hdst⟩ := hce; subst hmE
                                                                    cases ins with
                                                                    | b imm' =>
                                                                        simp only [asBImm26, Option.some.injEq] at hbJ; subst hbJ
                                                                        have hsu := ctx.stepUnified_at hCodeR hPcR hl
                                                                        have hlen4 := ctx.prog_len_mul4
                                                                        have hPcT := u64_shift2_pc_eq (basePc := ctx.basePc) (cur := bplan.endIdx - 1) (progLen := ctx.prog.length) (off := sext26 imm') (by have := hbodyLe.2; omega) (by have := ctx.hBaseBound; have := ctx.prog_len_mul4; omega) (by rw [beq_iff_eq.mp (hdst.trans hjok')]; exact hTbpEnd)
                                                                        have hAl : (stR.pc + (sext26 imm' <<< 2)).toNat % 4 = 0 := by
                                                                          rw [hPcR, hPcT, beq_iff_eq.mp (hdst.trans hjok'), UInt64.toNat_add, show (UInt64.ofNat (tbp.startIdx * 4)).toNat = (tbp.startIdx * 4) % 2 ^ 64 from rfl]
                                                                          have := ctx.hBaseAlign; omega
                                                                        let stT : MachineState := { stR with pc := stR.pc + (sext26 imm' <<< 2), steps := stR.steps + 1 }
                                                                        have hsi : stepInstr stR (.b imm') = .ok stT := by
                                                                          dsimp only [stepInstr]; have hbEq : ((stR.pc + (sext26 imm' <<< 2)).toNat % 4 == 0) = true := by rw [beq_iff_eq]; exact hAl
                                                                          rw [hbEq]; rfl
                                                                        exact ⟨1, stT, by decide, by rw [runStepsUnified, hsu, hsi]; rfl,
                                                                          fun k hk s hr => by
                                                                            have : k = 0 := by omega
                                                                            subst this; simp [runStepsUnified] at hr; subst hr
                                                                            rw [hPcR, u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]; omega,
                                                                          by dsimp only [stT]; rw [hPcR, hPcT, beq_iff_eq.mp (hdst.trans hjok')], rfl, rfl, rfl⟩
                                                                    | _ => simp [asBImm26] at hbJ
                                                          · simp only [hgt, ↓reduceIte, Prod.mk.injEq] at hce
                                                            exact ⟨0, stR, by decide, rfl, fun _ hk => by omega, by rw [hPcR, ← hce.1, beq_iff_eq.mp (hce.2.trans hjok')], rfl, rfl, rfl⟩
                                                        obtain ⟨jSteps, stT, hjLe1, hRunJ, hPcInJ, hPcT, hSpT, hRegsT, hMemT⟩ := hStepTgt
                                                        obtain ⟨hFpT, hLrT, hSvT⟩ := hSavePres stR hEqR
                                                        have hX28R : ctx.m.memSize > 0 → readRegZr stT regX28 = ctx.memBase := fun hm => by
                                                          have h1 := symExecRangeAux_preserves_x28 hm hRng
                                                          have h2 := initParamLocsAux_preserves_x28 (decide_eq_true hm) hInitP
                                                          have hmb28 : pR.2.regs[regX28]? = some mbPair.2 := by
                                                            rw [h1, h2]; simp only ; rw [List.getElem?_set_self (by simp [regX28])]; simp only [hm, ↓reduceIte]; exact congrArg (fun n => some (intern64 n .memBase).2) hfinL.1.symm
                                                          have hmbEv : evalSym64 ⟨paramVals, allEffs, ctx.memBase⟩ pR.1 mbPair.2 = some ctx.memBase :=
                                                            evalSym64_ext ⟨paramVals, allEffs, ctx.memBase⟩ (hExtP.trans hAeR) (evalSym64_memBase_eq _ hMbSpec.2.2.2)
                                                          have hneNo : mbPair.2 ≠ noSym := by
                                                            have hltM := hMbSpec.2.2.1; have hle1 := hExtP.1; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hltM (Nat.le_trans hle1 (Nat.le_trans hAeR.1 (Nat.le_of_lt hn3Lt))))
                                                          obtain ⟨v, hv, hr⟩ := hRelR.regRel regX28 (by decide) mbPair.2 hmb28 hneNo (by decide) (by decide) (by decide)
                                                          rw [hmbEv] at hv; cases Option.some.inj hv
                                                          simpa [readRegZr, hRegsT] using hr
                                                        have hpkNext : evalV2CorePeak fw ctx.m fuelNext memMid (.block fi target nextEnv) ≤ peakBound := by
                                                          simp only [evalV2CorePeak, hf, htb]; exact hpkMid
                                                        obtain ⟨tSteps, stF, hRunT, hPcInT, hInvT, hPcF, hSpF, hX0F, hFpF, hSavedF, hOutF, hCodeF, hLinF, hEqF⟩ :=
                                                          ih fuelNext (by omega)
                                                            (by omega) htb htbp hbpN hNextMask hevMid hpkNext hMemLenR hPcT (hSpT.trans hSpR)
                                                            (by rwa [hMemT]) (by rwa [hMemT]) hX28R
                                                            ⟨hLocsT.1, fun j l v hl hv => by
                                                              have h := hLocsT.2 j l v hl hv
                                                              cases l with
                                                              | reg64 r => simpa [readRegZr, hRegsT] using h
                                                              | spill64 sp => simpa [hMemT] using h⟩
                                                            (by rwa [hMemT]) (by rwa [hMemT]) (fun k r hr => by rw [hMemT]; exact hSvT k r hr)
                                                        have hRunRJ : runStepsUnified (sR + jSteps) st = .ok stT := by
                                                          rw [runStepsUnified_add sR jSteps st stR hRunR]; exact hRunJ
                                                        refine ⟨(sR + jSteps) + tSteps, stF,
                                                          by rw [runStepsUnified_add (sR + jSteps) tSteps st stT hRunRJ]; exact hRunT,
                                                          fun k hk s hr => by
                                                            by_cases h1 : k < sR
                                                            · exact hPcInR k h1 s hr
                                                            · by_cases h2 : k < sR + jSteps
                                                              · have hsub := runStepsUnified_add sR (k - sR) st stR hRunR
                                                                rw [show sR + (k - sR) = k by omega] at hsub; rw [hsub] at hr
                                                                exact hPcInJ (k - sR) (by omega) s hr
                                                              · have hsub := runStepsUnified_add (sR + jSteps) (k - (sR + jSteps)) st stT hRunRJ
                                                                rw [show sR + jSteps + (k - (sR + jSteps)) = k by omega] at hsub; rw [hsub] at hr
                                                                exact hPcInT (k - (sR + jSteps)) (by omega) s hr,
                                                          fun k hk s hr => by
                                                            by_cases h1 : k ≤ sR
                                                            · exact hInvR k h1 s hr
                                                            · by_cases h2 : k ≤ sR + jSteps
                                                              · have hsub := runStepsUnified_add sR (k - sR) st stR hRunR
                                                                rw [show sR + (k - sR) = k by omega] at hsub; rw [hsub] at hr
                                                                have : k - sR = 0 ∨ k - sR = 1 := by omega
                                                                have hmEq : s.mem = stR.mem := by
                                                                  cases hsub2 : k - sR with
                                                                  | zero => rw [hsub2] at hr; simp [runStepsUnified] at hr; subst hr; rfl
                                                                  | succ j' =>
                                                                      rw [hsub2] at hr
                                                                      have hj1 : jSteps = 1 := by omega
                                                                      have hj0 : j' = 0 := by omega
                                                                      subst hj0; rw [hj1] at hRunJ; simp only [runStepsUnified] at hr hRunJ
                                                                      cases hsu : stepUnified stR with
                                                                      | ok s' => simp only [hsu, ExecOutcome.ok.injEq] at hr hRunJ; rw [← hr, hRunJ, hMemT]
                                                                      | trap _ => simp [hsu] at hr
                                                                      | outOfFuel => simp [hsu] at hr
                                                                exact ⟨by rwa [hmEq], by rwa [hmEq]⟩
                                                              · have hsub := runStepsUnified_add (sR + jSteps) (k - (sR + jSteps)) st stT hRunRJ
                                                                rw [show sR + jSteps + (k - (sR + jSteps)) = k by omega] at hsub; rw [hsub] at hr
                                                                obtain ⟨hc, he⟩ := hInvT (k - (sR + jSteps)) (by omega) s hr
                                                                exact ⟨hc, memEqOutside2_trans he (by rwa [hMemT])⟩,
                                                          hPcF, hSpF, hX0F, hFpF, hSavedF,
                                                          fun r hnm hfp' hlr' hcs => by
                                                            rw [hOutF r hnm hfp' hlr' hcs]; simpa [readRegZr, hRegsT] using hPresCs hCsR r hnm hfp' hlr' hcs,
                                                          hCodeF, hLinF, memEqOutside2_trans hEqF (by rwa [hMemT])⟩
                    | brIf cond tt ta et ea =>
                        simp only [ht] at hBVal hLower hevMid hpkMid
                        obtain ⟨defB, hEdge1Chk, hEdge2Chk⟩ := hBrIfEdge cond tt ta et ea ht
                        obtain ⟨condTy, hCondTy⟩ := hBrIfTy cond tt ta et ea ht
                        split at hBVal; · cases hBVal
                        rename_i hBrBounds
                        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hBrBounds
                        obtain ⟨⟨hBrLo, hBrMid⟩, hBrHi⟩ := hBrBounds
                        simp only [hCondTy] at hBVal
                        cases hRng : symExecRange n2 ctx.m ctx.plan fplan ctx.prog bplan.startIdx bplan.brIdx true false st1Sym with
                        | none => simp [hRng] at hBVal
                        | some pR =>
                            simp only [hRng] at hBVal
                            split at hBVal; · cases hBVal
                            rename_i hEffEqB
                            cases hBrIns : ctx.prog[bplan.brIdx]? with
                            | none => simp [hBrIns] at hBVal
                            | some brIns =>
                                simp only [hBrIns] at hBVal
                                cases hCbz : asCbzOrCbnz brIns with
                                | none => simp [hCbz] at hBVal
                                | some brData =>
                                    rcases brData with ⟨isCbnz, sf, rt, imm19⟩
                                    simp only [hCbz] at hBVal
                                    split at hBVal; · cases hBVal
                                    rename_i hSfEqB
                                    cases hRt : readSymReg pR.1 pR.2 rt with
                                    | none => simp [hRt] at hBVal
                                    | some pC =>
                                        simp only [hRt] at hBVal
                                        split at hBVal; · cases hBVal
                                        rename_i hCvEqB
                                        split at hBVal; · cases hBVal
                                        rename_i hDstEqB
                                        cases hdc : p2.2.valDef[cond]? with
                                        | none => simp [hdc] at hLower
                                        | some bc => cases bc with | false => simp [hdc] at hLower | true =>
                                          cases hsc : p2.2.valSym[cond]? with
                                          | none => simp [hdc, hsc] at hLower
                                          | some cs =>
                                              cases hg1 : gatherSyms p2.2.valSym p2.2.valDef ta with
                                              | none => simp [hdc, hsc, hg1] at hLower
                                              | some e1 =>
                                                  cases hg2 : gatherSyms p2.2.valSym p2.2.valDef ea with
                                                  | none => simp [hdc, hsc, hg1, hg2] at hLower
                                                  | some e2 =>
                                                      split at hLower; rotate_left; · cases hLower
                                                      simp only [hdc, hsc, hg1, hg2, Option.some.injEq] at hLower
                                                      have hIrEq : irSym = { effects := p2.2.effects, retSym := (c64 p2.1 0).2, edge1Syms := e1, edge2Syms := e2, condSym := cs } := (congrArg Prod.snd hLower).symm
                                                      cases fuelMid with
                                                      | zero => simp at hevMid
                                                      | succ fuelNext =>
                                                          cases hcv : envMid[cond]? with
                                                          | none => simp [hcv] at hevMid
                                                          | some cv =>
                                                              simp only [hcv] at hevMid hpkMid
                                                              obtain ⟨hevC, hcvMask⟩ := irEnvRelA64_get hrel3L hdc hsc hcv hCondTy
                                                              have hEffEq : pR.2.effects = irSym.effects := by
                                                                by_cases he : pR.2.effects = irSym.effects
                                                                · exact he
                                                                · exfalso; exact hEffEqB (by change (pR.2.effects != irSym.effects) = true; rw [bne_iff_ne]; exact he)
                                                              have hSfEq : sf = condTy.is64 := by
                                                                by_cases he : sf = condTy.is64
                                                                · exact he
                                                                · exfalso; exact hSfEqB (by change (sf != condTy.is64) = true; rw [bne_iff_ne]; exact he)
                                                              have hCvEq : pC.2 = cs := by
                                                                have hCsEq : pL.2.condSym = cs := by rw [← hLower]
                                                                by_cases he : pC.2 = cs
                                                                · exact he
                                                                · exfalso; exact hCvEqB (by rw [hCsEq]; change (pC.2 != cs) = true; rw [bne_iff_ne]; exact he)
                                                              have hDstEq : (UInt64.ofNat bplan.brIdx + sext19 imm19).toNat = bplan.elseStubIdx := by
                                                                by_cases he : (UInt64.ofNat bplan.brIdx + sext19 imm19).toNat = bplan.elseStubIdx
                                                                · exact he
                                                                · exfalso; exact hDstEqB (by change ((UInt64.ofNat bplan.brIdx + sext19 imm19).toNat != bplan.elseStubIdx) = true; rw [bne_iff_ne]; exact he)
                                                              obtain ⟨sR, stR, effsR, memR, fuelR, hRunR, hPcInR, hInvR, hPcR, hSpR,
                                                                hAeR, hWfR, hRelR, hEffLenR, hMemLenR, hCodeR, hLinR, hEqR, hExecR, hCsR, hFpR⟩ :=
                                                                symExecRange_sound_eff hBrLo hSpAlign hStackLo hStackHiSp hStackBoundSp
                                                                  hBudgetLe hBudgetLo hCodeStackT hMemStackT hCallPeak hFuelLe hCallee
                                                                  hwfN2 hExtEnd hRelN2 (by rw [hSt1Eff]; rfl) hMemLen hPc hCode hLin hRng hex3L
                                                                  (by rw [hSt1Eff, hEffEq]; simp only [List.nil_append, List.length_nil, Nat.sub_zero, List.take_length])
                                                                  (remEffs' := []) (by rw [hSt1Eff, hEffEq]; simp only [List.length_nil, Nat.sub_zero, List.drop_length])
                                                              cases hExecR
                                                              obtain ⟨heC, hwC, cv', hcv', hrt⟩ := readSymReg_sound hWfR hRelR hRt
                                                              rw [hCvEq] at hcv'
                                                              have hevCE := evalSym64_ext ⟨paramVals, allEffs, ctx.memBase⟩ ((hExtEnd.trans hAeR).trans heC) hevC
                                                              rw [hevCE] at hcv'; cases Option.some.inj hcv'
                                                              have hZeroEq : (if sf then (readRegZr stR rt == 0) else (readRegZr stR rt).toUInt32 == 0) = (cv == 0) := by
                                                                rw [hrt, hSfEq]
                                                                cases hc64 : condTy.is64
                                                                · exact maskVal_toUInt32_eq_zero_iff hc64 hcvMask
                                                                · rfl
                                                              -- Step the `cbz`/`cbnz` instruction
                                                              have hlen4 := ctx.prog_len_mul4
                                                              have hPcStub := u64_shift2_pc_eq (basePc := ctx.basePc) (cur := bplan.brIdx) (progLen := ctx.prog.length) (off := sext19 imm19) (by omega : bplan.brIdx < ctx.prog.length) (by have := ctx.hBaseBound; have := ctx.prog_len_mul4; omega) (by rw [hDstEq]; exact Nat.le_trans hBrHi hBEndLe)
                                                              have hStubAl : (stR.pc + (sext19 imm19 <<< 2)).toNat % 4 = 0 := by
                                                                rw [hPcR, hPcStub, UInt64.toNat_add, show (UInt64.ofNat ((UInt64.ofNat bplan.brIdx + sext19 imm19).toNat * 4)).toNat = ((UInt64.ofNat bplan.brIdx + sext19 imm19).toNat * 4) % 2 ^ 64 from rfl]
                                                                have := ctx.hBaseAlign; omega
                                                              let takeBranch := if isCbnz then (cv != 0) else (cv == 0)
                                                              let nextIdx := if takeBranch then bplan.elseStubIdx else bplan.brIdx + 1
                                                              let stB : MachineState := { stR with pc := ctx.basePc + UInt64.ofNat (nextIdx * 4), steps := stR.steps + 1 }
                                                              have hbrStep : stepUnified stR = .ok stB := by
                                                                rw [ctx.stepUnified_at hCodeR hPcR hBrIns]
                                                                cases brIns with
                                                                | cbz sf' rt' imm' =>
                                                                    simp only [asCbzOrCbnz, Option.some.injEq, Prod.mk.injEq] at hCbz
                                                                    obtain ⟨rfl, rfl, rfl, rfl⟩ := hCbz
                                                                    have hSfZero : (readRegSf stR sf' rt' == 0) = (cv == 0) := by
                                                                      unfold readRegSf; cases hsf : sf'
                                                                      · simp only [maskSf, hrt, Bool.false_eq_true, ↓reduceIte]
                                                                        exact zext32_beq_zero_iff (hSfEq.symm.trans hsf) hcvMask
                                                                      · simp only [maskSf, hrt, ↓reduceIte]
                                                                    unfold stepInstr; dsimp only
                                                                    rw [hSfZero]
                                                                    have hnextPcB : (if (cv == 0) = true then stR.pc + (sext19 imm' <<< 2) else stR.pc + 4) =
                                                                        ctx.basePc + UInt64.ofNat (nextIdx * 4) := by
                                                                      by_cases hz : cv = 0
                                                                      · simp only [hz, beq_self_eq_true, ↓reduceIte, takeBranch, nextIdx]; rw [hPcR, hPcStub, hDstEq]; rfl
                                                                      · have hne : (cv == 0) = false := beq_false_of_ne hz
                                                                        simp only [hne, Bool.false_eq_true, ↓reduceIte, takeBranch, nextIdx]; rw [hPcR, stepUnified_nextPc (ctx := ctx) (idx := bplan.brIdx) (by omega)]
                                                                    have halB : (ctx.basePc + UInt64.ofNat (nextIdx * 4)).toNat % 4 = 0 := by
                                                                      rw [UInt64.toNat_add, show (UInt64.ofNat (nextIdx * 4)).toNat = (nextIdx * 4) % 2 ^ 64 from rfl]
                                                                      have := ctx.hBaseAlign; omega
                                                                    simp only [hnextPcB, halB, beq_self_eq_true, ↓reduceIte, stB]
                                                                | cbnz sf' rt' imm' =>
                                                                    simp only [asCbzOrCbnz, Option.some.injEq, Prod.mk.injEq] at hCbz
                                                                    obtain ⟨rfl, rfl, rfl, rfl⟩ := hCbz
                                                                    have hSfZero : (readRegSf stR sf' rt' != 0) = (cv != 0) := by
                                                                      have h0 : (readRegSf stR sf' rt' == 0) = (cv == 0) := by
                                                                        unfold readRegSf; cases hsf : sf'
                                                                        · simp only [maskSf, hrt, Bool.false_eq_true, ↓reduceIte]
                                                                          exact zext32_beq_zero_iff (hSfEq.symm.trans hsf) hcvMask
                                                                        · simp only [maskSf, hrt, ↓reduceIte]
                                                                      simp [bne, h0]
                                                                    unfold stepInstr; dsimp only
                                                                    rw [hSfZero]
                                                                    have hnextPcB : (if (cv != 0) = true then stR.pc + (sext19 imm' <<< 2) else stR.pc + 4) =
                                                                        ctx.basePc + UInt64.ofNat (nextIdx * 4) := by
                                                                      by_cases hz : cv = 0
                                                                      · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, takeBranch, nextIdx]; rw [hPcR, stepUnified_nextPc (ctx := ctx) (idx := bplan.brIdx) (by omega)]
                                                                      · have hne : (cv != 0) = true := by simp [bne, beq_false_of_ne hz]
                                                                        simp only [hne, ↓reduceIte, takeBranch, nextIdx]; rw [hPcR, hPcStub, hDstEq]
                                                                    have halB : (ctx.basePc + UInt64.ofNat (nextIdx * 4)).toNat % 4 = 0 := by
                                                                      rw [UInt64.toNat_add, show (UInt64.ofNat (nextIdx * 4)).toNat = (nextIdx * 4) % 2 ^ 64 from rfl]
                                                                      have := ctx.hBaseAlign; omega
                                                                    simp only [hnextPcB, halB, beq_self_eq_true, ↓reduceIte, stB]
                                                                | _ => simp [asCbzOrCbnz] at hCbz
                                                              -- Dispatch taken edge slice via `validateEdgeSlice_sound`
                                                              have hEdgeRun : ∀ {tgt : Nat} {edgeArgs edgeSyms : List Nat} {slS slE : Nat}
                                                                  {nIn : List Sym64} {symIn : SymMachState} {nOut : List Sym64},
                                                                  ArenaExtends n2 nIn → Sym64Wf nIn →
                                                                  SymMachRel nIn ⟨paramVals, allEffs, ctx.memBase⟩ fplan initSp symIn stB →
                                                                  (ctx.m.memSize > 0 → symIn.regs[regX28]? = some mbPair.2) →
                                                                  validateEdgeSlice nIn ctx.m ctx.plan fplan ctx.prog slS slE tgt edgeSyms symIn = some nOut →
                                                                  stB.pc = ctx.basePc + UInt64.ofNat (slS * 4) →
                                                                  checkEdgeArgs f defB tgt edgeArgs = true →
                                                                  gatherSyms p2.2.valSym p2.2.valDef edgeArgs = some edgeSyms →
                                                                  (match f.blocks[tgt]? with
                                                                   | none => Except.error EvalErrorV2.internalInvariant
                                                                   | some tb =>
                                                                     match gatherArgs envMid edgeArgs with
                                                                     | .error e => .error e
                                                                     | .ok na =>
                                                                       match bindParams f.valueTypes.length f.valueTypes tb.params na with
                                                                       | .error e => .error e
                                                                       | .ok ne => evalV2Core ctx.m fuelNext memMid (.block fi tgt ne)) = .ok (retVal, finalMem, finalFuel) →
                                                                  (match f.blocks[tgt]? with
                                                                   | none => 0
                                                                   | some tb =>
                                                                     match gatherArgs envMid edgeArgs with
                                                                     | .error _ => 0
                                                                     | .ok na =>
                                                                       match bindParams f.valueTypes.length f.valueTypes tb.params na with
                                                                       | .error _ => 0
                                                                       | .ok ne =>
                                                                         match f.blocks[tgt]? with
                                                                         | none => 0
                                                                         | some b => evalV2CorePeak fw ctx.m fuelNext memMid (.instrs fi tgt b.instrs ne)) ≤ peakBound →
                                                                  ∃ (steps : Nat) (stFinal : MachineState),
                                                                    runStepsUnified steps st = .ok stFinal ∧
                                                                    (∀ k, k < steps → ∀ s, runStepsUnified k st = .ok s →
                                                                      ctx.basePc.toNat ≤ s.pc.toNat ∧ s.pc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length) ∧
                                                                    (∀ k, k ≤ steps → ∀ s, runStepsUnified k st = .ok s →
                                                                      CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
                                                                      MemEqOutside2 s.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
                                                                    stFinal.pc = origLr ∧
                                                                    stFinal.sp = initSp + UInt64.ofNat fplan.frameBytes ∧
                                                                    readRegZr stFinal regX0 = retVal ∧
                                                                    readRegZr stFinal regFp = origFp ∧
                                                                    (∀ r, r ∈ fplan.savedRegs → readRegZr stFinal r = savedVals r) ∧
                                                                    (∀ r, r ∉ fplan.savedRegs → r ≠ regFp → r ≠ regLr →
                                                                      (isCalleeSavedRegA64 r = true → readRegZr stFinal r = readRegZr st r)) ∧
                                                                    CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
                                                                    LinearMemLoaded stFinal.mem ctx.memBase finalMem ∧
                                                                    MemEqOutside2 stFinal.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) := by
                                                                intro tgt edgeArgs edgeSyms slS slE nIn symIn nOut hAeIn hWfIn hRelIn hx28In hValE hPcE hEdgeE hgSE hevE hpkE
                                                                cases htb : f.blocks[tgt]? with
                                                                | none =>
                                                                    have : (checkEdgeArgs f defB tgt edgeArgs) = false := by simp [checkEdgeArgs, htb]
                                                                    rw [this] at hEdgeE; cases hEdgeE
                                                                | some tb =>
                                                                    simp only [htb] at hevE hpkE
                                                                    cases hgA : gatherArgs envMid edgeArgs with
                                                                    | error er => simp only [hgA] at hevE; cases hevE
                                                                    | ok na =>
                                                                        simp only [hgA] at hevE hpkE
                                                                        cases hbpN : bindParams f.valueTypes.length f.valueTypes tb.params na with
                                                                        | error _ => simp only [hbpN] at hevE; cases hevE
                                                                        | ok ne =>
                                                                            simp only [hbpN] at hevE hpkE
                                                                            have hTBVal : validateSingleAArch64Block ctx.m ctx.plan f fplan ctx.prog tgt = true :=
                                                                              validateFuncBlocksA64Aux_get hBlocks (Nat.zero_le _) (by
                                                                                have := lt_length_of_getElem?_some htb; omega)
                                                                            cases htbp : fplan.blocks[tgt]? with
                                                                            | none => simp [validateEdgeSlice, htbp] at hValE
                                                                            | some tbp =>
                                                                                have hTbpValid := validateSingleAArch64Block_get_paramLocs_valid hTBVal htbp
                                                                                have hTbpEnd : tbp.startIdx ≤ ctx.prog.length := by
                                                                                  have hh := validateSingleAArch64Block_startIdx_le hTBVal htbp
                                                                                  exact Nat.le_trans hh.1 hh.2
                                                                                have ⟨hlenE, hallE⟩ := gatherSyms_eval hrel3L hgSE hgA
                                                                                have hNextMask := checkEdgeArgs_masked_of_rel hrel3L hEdgeE htb hgSE hgA
                                                                                obtain ⟨eSteps, stE, hRunE, hPcInE, hInvE, hPcT, hSpT, hCodeT, hLinT, hEqT, hLocsT, hCsT, hFpT, hX28T⟩ :=
                                                                                  validateEdgeSlice_sound hSpAlign hStackLo hStackHiSp hStackBoundSp hCodeStackT hMemStackT
                                                                                    hMemLenR hWfIn hRelIn htbp hTbpValid hTbpEnd hValE hPcE hCodeR hLinR hlenE
                                                                                    (fun j s v hs hv => by
                                                                                      have hj := lt_length_of_getElem?_some hs
                                                                                      obtain ⟨v', hev', hv'⟩ := hallE j hj
                                                                                      rw [List.getElem?_eq_getElem hj] at hs; cases Option.some.inj hs
                                                                                      rw [hv] at hv'; cases Option.some.inj hv'
                                                                                      exact evalSym64_ext _ (hExtEnd.trans hAeIn) hev')
                                                                                have hEqRB : MemEqOutside2 stE.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) :=
                                                                                  memEqOutside2_trans hEqT hEqR
                                                                                obtain ⟨hFpE, hLrE, hSvE⟩ := hSavePres stE hEqRB
                                                                                have hX28E : ctx.m.memSize > 0 → readRegZr stE regX28 = ctx.memBase := fun hm =>
                                                                                  hX28T mbPair.2 ctx.memBase hm (hx28In hm)
                                                                                    (by have hltM := hMbSpec.2.2.1; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hltM (Nat.le_trans hExtP.1 (Nat.le_trans hAeIn.1 (Nat.le_trans (validateEdgeSlice_ext_wf hSpAlign hStackLo hStackHiSp hStackBoundSp hCodeStackT hMemStackT hMemLenR hWfIn hRelIn hCodeR hLinR hValE).1.1 (Nat.le_of_lt (validateEdgeSlice_len_lt hValE)))))))
                                                                                    (evalSym64_ext ⟨paramVals, allEffs, ctx.memBase⟩ (hExtP.trans hAeIn) (evalSym64_memBase_eq _ hMbSpec.2.2.2))
                                                                                have hpkNext : evalV2CorePeak fw ctx.m fuelNext memMid (.block fi tgt ne) ≤ peakBound := by
                                                                                  simp only [evalV2CorePeak, hf, htb]; exact hpkE
                                                                                obtain ⟨tSteps, stF, hRunT, hPcInT, hInvT, hPcF, hSpF, hX0F, hFpF, hSavedF, hOutF, hCodeF, hLinF, hEqF⟩ :=
                                                                                  ih fuelNext (by omega)
                                                                                    (by omega) htb htbp hbpN hNextMask hevE hpkNext hMemLenR hPcT hSpT
                                                                                    hCodeT hLinT hX28E hLocsT hFpE hLrE hSvE
                                                                                have hRunRB : runStepsUnified (sR + 1) st = .ok stB := by
                                                                                  rw [runStepsUnified_add sR 1 st stR hRunR]; simp [runStepsUnified, hbrStep]
                                                                                have hRunRBE : runStepsUnified ((sR + 1) + eSteps) st = .ok stE := by
                                                                                  rw [runStepsUnified_add (sR + 1) eSteps st stB hRunRB]; exact hRunE
                                                                                refine ⟨((sR + 1) + eSteps) + tSteps, stF,
                                                                                  by rw [runStepsUnified_add ((sR + 1) + eSteps) tSteps st stE hRunRBE]; exact hRunT,
                                                                                  fun k hk s hr => by
                                                                                    by_cases h1 : k < sR
                                                                                    · exact hPcInR k h1 s hr
                                                                                    · by_cases h2 : k = sR
                                                                                      · subst h2; rw [hRunR] at hr; have hsrEq : s = stR := (ExecOutcome.ok.inj hr).symm
                                                                                        rw [hsrEq, hPcR, u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]; omega
                                                                                      · by_cases h3 : k < (sR + 1) + eSteps
                                                                                        · have hsub := runStepsUnified_add (sR + 1) (k - (sR + 1)) st stB hRunRB
                                                                                          rw [show sR + 1 + (k - (sR + 1)) = k by omega] at hsub; rw [hsub] at hr
                                                                                          exact hPcInE (k - (sR + 1)) (by omega) s hr
                                                                                        · have hsub := runStepsUnified_add ((sR + 1) + eSteps) (k - ((sR + 1) + eSteps)) st stE hRunRBE
                                                                                          rw [show sR + 1 + eSteps + (k - (sR + 1 + eSteps)) = k by omega] at hsub; rw [hsub] at hr
                                                                                          exact hPcInT (k - ((sR + 1) + eSteps)) (by omega) s hr,
                                                                                  fun k hk s hr => by
                                                                                    by_cases h1 : k ≤ sR
                                                                                    · exact hInvR k h1 s hr
                                                                                    · by_cases h2 : k ≤ (sR + 1) + eSteps
                                                                                      · have hsub := runStepsUnified_add (sR + 1) (k - (sR + 1)) st stB hRunRB
                                                                                        rw [show sR + 1 + (k - (sR + 1)) = k by omega] at hsub; rw [hsub] at hr
                                                                                        obtain ⟨hc, he⟩ := hInvE (k - (sR + 1)) (by omega) s hr
                                                                                        exact ⟨hc, memEqOutside2_trans he hEqR⟩
                                                                                      · have hsub := runStepsUnified_add ((sR + 1) + eSteps) (k - ((sR + 1) + eSteps)) st stE hRunRBE
                                                                                        rw [show sR + 1 + eSteps + (k - (sR + 1 + eSteps)) = k by omega] at hsub; rw [hsub] at hr
                                                                                        obtain ⟨hc, he⟩ := hInvT (k - ((sR + 1) + eSteps)) (by omega) s hr
                                                                                        exact ⟨hc, memEqOutside2_trans he hEqRB⟩,
                                                                                  hPcF, hSpF, hX0F, hFpF, hSavedF,
                                                                                  fun r hnm hfp' hlr' hcs => by
                                                                                    rw [hOutF r hnm hfp' hlr' hcs]
                                                                                    have h1 : readRegZr stE r = readRegZr stB r := hCsT r hfp' hlr' hcs (by simp [List.contains_eq_mem, hnm])
                                                                                    have h2 : readRegZr stB r = readRegZr stR r := rfl
                                                                                    have h3 : readRegZr stR r = readRegZr st r := hPresCs hCsR r hnm hfp' hlr' hcs
                                                                                    exact h1.trans (h2.trans h3),
                                                                                  hCodeF, hLinF, memEqOutside2_trans hEqF hEqRB⟩
                                                              have hRelB : SymMachRel pR.1 ⟨paramVals, allEffs, ctx.memBase⟩ fplan initSp pR.2 stB :=
                                                                ⟨hRelR.regsLen, hRelR.spillsLen, hRelR.spEq, hRelR.lrNone,
                                                                 hRelR.regRel, hRelR.spillRel, hRelR.flagsRel⟩
                                                              have hX28PR : ctx.m.memSize > 0 → pR.2.regs[regX28]? = some mbPair.2 := fun hm => by
                                                                rw [symExecRangeAux_preserves_x28 hm hRng,
                                                                    initParamLocsAux_preserves_x28 (decide_eq_true hm) hInitP]
                                                                simp only ; rw [List.getElem?_set_self (by simp [regX28])]; simp only [hm, ↓reduceIte]
                                                                have hpL1 : pL.1 = n0 := (congrArg Prod.fst hLower).symm.trans hfinL.1.symm
                                                                exact congrArg (fun n => some (intern64 n .memBase).2) hpL1
                                                              have he1Eq : pL.2.edge1Syms = e1 := by rw [← hLower]
                                                              have he2Eq : pL.2.edge2Syms = e2 := by rw [← hLower]
                                                              rw [he1Eq, he2Eq] at hBVal
                                                              cases hic : isCbnz with
                                                              | false =>
                                                                  simp only [hic, Bool.not_false, ↓reduceIte] at hBVal
                                                                  cases hS1 : validateEdgeSlice pC.1 ctx.m ctx.plan fplan ctx.prog (bplan.brIdx + 1) bplan.elseStubIdx tt e1 pR.2 with
                                                                  | none => simp [hS1] at hBVal
                                                                  | some n5 =>
                                                                      simp only [hS1, Option.isSome_iff_exists] at hBVal
                                                                      obtain ⟨n6, hS2⟩ := hBVal
                                                                      cases htak : (cv != 0) with
                                                                      | false =>
                                                                          have hz : (cv == 0) = true := by by_cases h0 : cv = 0 <;> simp [h0, bne] at htak ⊢
                                                                          have ⟨hAe5, hWf5, _⟩ := validateEdgeSlice_ext_wf hSpAlign hStackLo hStackHiSp hStackBoundSp hCodeStackT hMemStackT hMemLenR hwC (symMachRel_ext hRelB heC) hCodeR hLinR hS1
                                                                          simp only [htak, Bool.false_eq_true, ↓reduceIte] at hevMid hpkMid
                                                                          exact hEdgeRun (symIn := { regs := pR.2.regs, spills := pR.2.spills, effects := [], flags := pR.2.flags })
                                                                            ((hAeR.trans heC).trans hAe5) hWf5
                                                                            (symMachRel_ext ⟨hRelR.regsLen, hRelR.spillsLen, hRelR.spEq, hRelR.lrNone, hRelR.regRel, hRelR.spillRel, hRelR.flagsRel⟩ (heC.trans hAe5))
                                                                            hX28PR hS2
                                                                            (by simp [stB, nextIdx, takeBranch, hic, hz])
                                                                            hEdge2Chk hg2 hevMid hpkMid
                                                                      | true =>
                                                                          have hz : (cv == 0) = false := by by_cases h0 : cv = 0 <;> simp [h0, bne] at htak ⊢
                                                                          simp only [htak, ↓reduceIte] at hevMid hpkMid
                                                                          exact hEdgeRun (hAeR.trans heC) hwC
                                                                            (symMachRel_ext hRelB heC) hX28PR hS1
                                                                            (by simp [stB, nextIdx, takeBranch, hic, hz])
                                                                            hEdge1Chk hg1 hevMid hpkMid
                                                              | true =>
                                                                  simp only [hic, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBVal
                                                                  cases hS1 : validateEdgeSlice pC.1 ctx.m ctx.plan fplan ctx.prog (bplan.brIdx + 1) bplan.elseStubIdx et e2 pR.2 with
                                                                  | none => simp [hS1] at hBVal
                                                                  | some n5 =>
                                                                      simp only [hS1, Option.isSome_iff_exists] at hBVal
                                                                      obtain ⟨n6, hS2⟩ := hBVal
                                                                      cases htak : (cv != 0) with
                                                                      | true =>
                                                                          have ⟨hAe5, hWf5, _⟩ := validateEdgeSlice_ext_wf hSpAlign hStackLo hStackHiSp hStackBoundSp hCodeStackT hMemStackT hMemLenR hwC (symMachRel_ext hRelB heC) hCodeR hLinR hS1
                                                                          simp only [htak, ↓reduceIte] at hevMid hpkMid
                                                                          exact hEdgeRun (symIn := { regs := pR.2.regs, spills := pR.2.spills, effects := [], flags := pR.2.flags })
                                                                            ((hAeR.trans heC).trans hAe5) hWf5
                                                                            (symMachRel_ext ⟨hRelR.regsLen, hRelR.spillsLen, hRelR.spEq, hRelR.lrNone, hRelR.regRel, hRelR.spillRel, hRelR.flagsRel⟩ (heC.trans hAe5))
                                                                            hX28PR hS2
                                                                            (by simp [stB, nextIdx, takeBranch, hic, htak])
                                                                            hEdge1Chk hg1 hevMid hpkMid
                                                                      | false =>
                                                                          simp only [htak, Bool.false_eq_true, ↓reduceIte] at hevMid hpkMid
                                                                          exact hEdgeRun (hAeR.trans heC) hwC
                                                                            (symMachRel_ext hRelB heC) hX28PR hS1
                                                                            (by simp [stB, nextIdx, takeBranch, hic, htak])
                                                                            hEdge2Chk hg2 hevMid hpkMid

/-- Full function-level soundness by strong induction on `evalV2Core` fuel `maxFuel`. -/
theorem execFunc_sound (ctx : ProgCtx64) (fw : Nat → Nat) (peakBound : Nat)
    (hFwEq : fw = planFrameWeightA64 ctx.plan) :
    ∀ (maxFuel : Nat), CalleeContract64 ctx fw peakBound maxFuel := by
  intro maxFuel
  refine Nat.strongRecOn (motive := fun m => CalleeContract64 ctx fw peakBound m) maxFuel ?_
  intro maxFuel ih callee cf cfp cb0 args cenv initMem finalMem retVal fuel remFuel st0 stackBudget
    hFuelLt hf hfp hb0 hbp hArgsMask hMemLen hEv hPeak hBudgetLe hPeakLe hSpAlign hLrAlign hCodeStack hMemStack
    hCode hLin hPc0 hX0 hArgs hArgsLen
  have hMod := ctx.hValMod
  unfold validateModuleV2 at hMod; simp only [Bool.and_eq_true] at hMod
  have hLenF := ctx.hFuncLen
  have hfiLt : callee < ctx.m.functions.length := lt_length_of_getElem?_some hf
  obtain ⟨hPro, hBlocks⟩ := validatePlanFuncsA64Aux_get ctx.hValFuncs (Nat.zero_le _) (by omega) hf hfp
  have hFbFit : cfp.frameBytes ≤ stackBudget := by
    have hfwC : fw callee = cfp.frameBytes := by rw [hFwEq]; unfold planFrameWeightA64; simp [hfp]
    rw [hfwC] at hPeakLe; omega
  obtain ⟨bp0, initSp, pSteps, st1, hbp0, rfl, hInitSpAl, hInitSpAdd, hInitSpLo, hRunP, hPcInP, hInvP,
    hPc1, hSp1, hCode1, hLin1, hEq1, hX28_1, hLocs1, hFp1, hLr1, hSaved1, hCs1, hFpReg1⟩ :=
    validateFuncPrologue_sound hf hfp hb0 hPro hBlocks hArgsLen hMemLen hSpAlign hBudgetLe hFbFit
      hCodeStack hMemStack hCode hLin hPc0 hX0 hArgs
  have hCalleeSub : CalleeContract64 ctx fw peakBound fuel := ih fuel hFuelLt
  have hfwC : fw callee = cfp.frameBytes := by rw [hFwEq]; unfold planFrameWeightA64; simp [hfp]
  let subBudget := stackBudget - cfp.frameBytes
  let subPeak := min (peakBound - cfp.frameBytes) subBudget
  have hSubLo : st0.sp.toNat - stackBudget ≤ (st0.sp - UInt64.ofNat cfp.frameBytes).toNat - subBudget := by omega
  have hSubHi : (st0.sp - UInt64.ofNat cfp.frameBytes).toNat + cfp.frameBytes ≤ st0.sp.toNat := by omega
  have hCalleeSub : CalleeContract64 ctx fw subPeak fuel := by
    intro callee' cf' cfp' cb0' args' cenv' iM fM rV fl rf s0 sB
      hFL hf' hfp' hb0' hbp' hAM hML hE hPk hBL hPL hSA hLA hCS hMS hCd hLn hP0 hX hAr hAL
    exact ih fuel hFuelLt hFL hf' hfp' hb0' hbp' hAM hML hE
      (Nat.le_trans hPk (Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _)))
      hBL hPL hSA hLA hCS hMS hCd hLn hP0 hX hAr hAL
  obtain ⟨bSteps, stF, hRunB, hPcInB, hInvB, hPcF, hSpF, hX0F, hFpF, hSavedF, hOutF, hCodeF, hLinF, hEqF⟩ :=
    execBlock_sound_core (peakBound := subPeak) (stackBudget := subBudget) hf hfp hPro hBlocks hInitSpAl (by omega)
      (by rw [hInitSpAdd]; exact Nat.le_of_lt st0.sp.toBitVec.isLt)
      (memDisjoint64_sub_right hCodeStack hSubLo hSubHi)
      (memDisjoint64_sub_right hMemStack hSubLo hSubHi)
      (Nat.min_le_right _ _) hCalleeSub hLrAlign
      (Nat.le_refl fuel) hb0 hbp0 hbp hArgsMask hEv (by rw [hfwC] at hPeak hPeakLe; omega)
      hMemLen hPc1 hSp1 hCode1 hLin1 hX28_1 hLocs1 hFp1 hLr1 hSaved1
  have hSpillFit : (cfp.spillSlots + cfp.savedRegs.length + 2) * 8 ≤ cfp.frameBytes :=
    (validateFuncPrologue_extract hPro).2.2.2.2.2.1
  have hSubHiSp : (st0.sp - UInt64.ofNat cfp.frameBytes).toNat + cfp.spillSlots * 8 ≤ st0.sp.toNat := by
    simp only [Nat.add_mul] at hSpillFit; omega
  have hEqBW : MemEqOutside2 stF.mem st1.mem (st0.sp.toNat - stackBudget) st0.sp.toNat
      ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) :=
    memEqOutside2_mono hEqF hSubLo hSubHiSp (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨pSteps + bSteps, stF,
    by rw [runStepsUnified_add pSteps bSteps st0 st1 hRunP]; exact hRunB,
    fun k hk s hr => by
      by_cases h1 : k < pSteps
      · exact hPcInP k h1 s hr
      · have hsub := runStepsUnified_add pSteps (k - pSteps) st0 st1 hRunP
        rw [show pSteps + (k - pSteps) = k by omega] at hsub; rw [hsub] at hr
        exact hPcInB (k - pSteps) (by omega) s hr,
    fun k hk s hr => by
      by_cases h1 : k ≤ pSteps
      · exact hInvP k h1 s hr
      · have hsub := runStepsUnified_add pSteps (k - pSteps) st0 st1 hRunP
        rw [show pSteps + (k - pSteps) = k by omega] at hsub; rw [hsub] at hr
        obtain ⟨hc, he⟩ := hInvB (k - pSteps) (by omega) s hr
        exact ⟨hc, memEqOutside2_trans (memEqOutside2_mono he hSubLo hSubHiSp (Nat.le_refl _) (Nat.le_refl _)) hEq1⟩,
    hPcF,
    by rw [hSpF]; exact UInt64.sub_add_cancel st0.sp (UInt64.ofNat cfp.frameBytes),
    fun r hcs => by
      by_cases hm : r ∈ cfp.savedRegs
      · exact hSavedF r hm
      · have ⟨hlo, hhi⟩ := isCalleeSavedRegA64_bounds hcs
        rw [hOutF r hm (by intro e; rw [e] at hhi; simp [regFp] at hhi) (by intro e; rw [e] at hhi; simp [regLr] at hhi) hcs]
        exact hCs1 r hcs (by
          cases hc : cfp.savedRegs.contains r
          · rfl
          · exact absurd (List.contains_iff_mem.mp hc) hm),
    by rw [hFpF], hX0F, hCodeF, hLinF, memEqOutside2_trans hEqBW hEq1⟩

/-- **Gate 2 Soundness Theorem (`validateAArch64V2_sound`)** on raw AArch64 `.text` bytes. -/
theorem validateAArch64V2_sound
    {m : ModuleV2} {plan : AArch64Plan} {codeBytes : List UInt8}
    {fi : Nat} {f : FunctionV2} {fplan : AArch64FuncPlan} {b0 : BlockV2}
    {args : List UInt64} {initMem finalMem : List UInt8} {retVal : UInt64} {fuel : Nat}
    {basePc memBase : UInt64} {st0 : MachineState} {stackBudget : Nat}
    (hVal : validateAArch64V2 m plan codeBytes = true)
    (hf : m.functions[fi]? = some f)
    (hfp : plan.funcs[fi]? = some fplan)
    (hb0 : f.blocks[0]? = some b0)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0.params[j]? = some p → args[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v)
    (hEval : evalModuleV2 m fi args initMem fuel = .ok (retVal, finalMem))
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + codeBytes.length ≤ 2 ^ 64)
    (hMemAlign : memBase.toNat % 8 = 0)
    (hMemBound : memBase.toNat + m.memSize ≤ 2 ^ 64)
    (hCodeMem : MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length)
      memBase.toNat (memBase.toNat + m.memSize))
    (hCode : CodeLoaded st0.mem basePc codeBytes)
    (hLin : LinearMemLoaded st0.mem memBase initMem)
    (hPc0 : st0.pc = basePc + UInt64.ofNat (fplan.entryIdx * 4))
    (hSpAlign : st0.sp.toNat % 16 = 0)
    (hLrAlign : (readRegZr st0 regLr).toNat % 4 = 0)
    (hLrOut : (readRegZr st0 regLr).toNat < basePc.toNat ∨
      basePc.toNat + codeBytes.length ≤ (readRegZr st0 regLr).toNat)
    (hBudgetLe : stackBudget ≤ st0.sp.toNat)
    (hBudgetPeak : evalFuncV2Peak (planFrameWeightA64 plan) m fi args initMem fuel ≤ stackBudget)
    (hCodeStack : MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hMemStack : MemDisjoint64 memBase.toNat (memBase.toNat + m.memSize)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hX0 : m.memSize > 0 → readRegZr st0 regX0 = memBase)
    (hArgs : ∀ (k : Nat) (v : UInt64), args[k]? = some v →
      readRegZr st0 ((if m.memSize > 0 then regX1 else regX0) + k) = v) :
    ∃ (steps : Nat) (stFinal : MachineState),
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified (readRegZr st0 regLr) stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = readRegZr st0 regLr ∧
      stFinal.sp = st0.sp ∧
      (∀ r, isCalleeSavedRegA64 r = true → readRegZr stFinal r = readRegZr st0 r) ∧
      readRegZr stFinal regFp = readRegZr st0 regFp ∧
      readRegZr stFinal regX0 = retVal ∧
      CodeLoaded stFinal.mem basePc codeBytes ∧
      LinearMemLoaded stFinal.mem memBase finalMem ∧
      MemEqOutside2 stFinal.mem st0.mem
        (st0.sp.toNat - stackBudget) st0.sp.toNat
        memBase.toNat (memBase.toNat + m.memSize) := by
  unfold validateAArch64V2 at hVal
  split at hVal; · cases hVal
  rename_i hvm
  have hValMod : validateModuleV2 m = true := by cases h' : validateModuleV2 m <;> simp [h'] at hvm ⊢
  split at hVal; · cases hVal
  rename_i hfl
  have hFuncLen : plan.funcs.length = m.functions.length := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Classical.not_not, Nat.not_le] at hfl
    exact hfl.1
  have hFuncsLt : m.functions.length < noSym := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Classical.not_not, Nat.not_le] at hfl
    exact hfl.2
  split at hVal; · cases hVal
  rename_i hcl
  cases hdec : decodeA64Bytes codeBytes with
  | none => simp [hdec] at hVal
  | some prog =>
      simp only [hdec] at hVal
      let ctx : ProgCtx64 := ⟨m, plan, codeBytes, prog, basePc, memBase, hValMod, hFuncLen, hFuncsLt,
        Nat.le_of_not_lt hcl, hdec, hVal, hBaseAlign, hBaseBound, hMemAlign, hMemBound, hCodeMem⟩
      unfold evalModuleV2 at hEval
      simp only [hValMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hf] at hEval
      split at hEval; · cases hEval
      split at hEval; · cases hEval
      rename_i hMemNe
      have hMemLen : initMem.length = m.memSize := by
        cases h' : (initMem.length == m.memSize)
        · exfalso; exact hMemNe (by simp [bne, h'])
        · exact beq_iff_eq.mp h'
      unfold evalFuncV2 at hEval; simp only [hf, hb0] at hEval
      cases hbp : bindParams f.valueTypes.length f.valueTypes b0.params args with
      | error _ => cases fuel <;> simp only [hbp] at hEval <;> cases hEval
      | ok env0 =>
          simp only [hbp] at hEval
          cases fuel with
          | zero => simp at hEval
          | succ fuel' =>
              cases hc : evalV2Core m fuel' initMem (.block fi 0 env0) with
              | error _ => simp only [hc] at hEval; cases hEval
              | ok res =>
                  simp only [hc, Except.ok.injEq, Prod.mk.injEq] at hEval
                  obtain ⟨rfl, rfl⟩ := hEval
                  unfold evalFuncV2Peak at hBudgetPeak; simp only [hf, hb0, hbp] at hBudgetPeak
                  have hArgsLen : args.length = b0.params.length := by
                    unfold bindParams at hbp; split at hbp; · cases hbp
                    rename_i hp; cases h : (b0.params.length != args.length) <;> simp [h] at hp
                    exact (beq_iff_eq.mp (by simpa [bne] using h)).symm
                  obtain ⟨steps, stF, hRun, hPcIn, _, hPcF, hSpF, hCsF, hFpF, hX0F, hCodeF, hLinF, hEqF⟩ :=
                    execFunc_sound ctx (planFrameWeightA64 plan) stackBudget rfl (fuel' + 1)
                      (Nat.lt_succ_self fuel') hf hfp hb0 hbp hArgsMask hMemLen hc hBudgetPeak hBudgetLe hBudgetPeak
                      hSpAlign hLrAlign hCodeStack hMemStack hCode hLin hPc0 hX0 hArgs hArgsLen
                  refine ⟨steps, stF, fun sf hsf => runStepsUnified_to_runUntilPc _ hRun
                    (fun k hk s hr e => by
                      obtain ⟨hlo, hhi⟩ := hPcIn k hk s hr
                      dsimp only [ctx] at hlo hhi
                      rcases hLrOut with h | h <;> rw [← e] at h <;> omega)
                    hPcF sf hsf,
                    hPcF, hSpF, hCsF, hFpF, hX0F, hCodeF, hLinF, hEqF⟩

set_option maxHeartbeats 600000 in
/-- Trapping intra-function block simulation (`evalV2Core ... = .error .trapped`). -/
private theorem execBlock_sound_trap {ctx : ProgCtx64} {fi : Nat} {f : FunctionV2} {fplan : AArch64FuncPlan}
    {fw : Nat → Nat} {peakBound maxFuel : Nat} {initSp : UInt64} {stackBudget : Nat}
    (hf : ctx.m.functions[fi]? = some f)
    (_hfp : ctx.plan.funcs[fi]? = some fplan)
    (hPro : validateFuncPrologue ctx.m ctx.plan f fplan ctx.prog = true)
    (hBlocks : validateFuncBlocksA64Aux ctx.m ctx.plan f fplan ctx.prog f.blocks.length 0 = true)
    (hSpAlign : initSp.toNat % 16 = 0)
    (hBudgetLe : stackBudget ≤ initSp.toNat)
    (hStackBound : initSp.toNat + fplan.frameBytes ≤ 2 ^ 64)
    (hCodeStack : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length)
      (initSp.toNat - stackBudget) (initSp.toNat + fplan.frameBytes))
    (hMemStack : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)
      (initSp.toNat - stackBudget) (initSp.toNat + fplan.frameBytes))
    (hCallPeak : peakBound ≤ stackBudget)
    (hFwEq : fw = planFrameWeightA64 ctx.plan)
    (hCalleeOk : CalleeContract64 ctx fw peakBound maxFuel)
    (hCalleeTrap : CalleeContractTrap64 ctx maxFuel) :
    ∀ {fuel : Nat} {bi : Nat} {block : BlockV2} {bplan : AArch64BlockPlan}
      {paramVals env0 : List UInt64} {curMem : List UInt8} {st : MachineState},
      fuel ≤ maxFuel →
      f.blocks[bi]? = some block →
      fplan.blocks[bi]? = some bplan →
      bindParams f.valueTypes.length f.valueTypes block.params paramVals = .ok env0 →
      (∀ (j p : Nat) (v : UInt64) (ty : IntTy), block.params[j]? = some p →
        paramVals[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v) →
      evalV2Core ctx.m fuel curMem (.block fi bi env0) = .error .trapped →
      evalV2CorePeak fw ctx.m fuel curMem (.block fi bi env0) ≤ peakBound →
      curMem.length = ctx.m.memSize →
      st.pc = ctx.basePc + UInt64.ofNat (bplan.startIdx * 4) →
      st.sp = initSp →
      CodeLoaded st.mem ctx.basePc ctx.codeBytes →
      LinearMemLoaded st.mem ctx.memBase curMem →
      (ctx.m.memSize > 0 → readRegZr st regX28 = ctx.memBase) →
      LocsLoadedA64 fplan initSp st bplan.paramLocs paramVals →
      ∃ (steps : Nat) (trapPc : UInt64) (stFinal : MachineState),
        trapPc.toNat % 4 = 0 ∧
        ctx.basePc.toNat ≤ trapPc.toNat ∧
        trapPc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length ∧
        runStepsUnified steps st = .ok stFinal ∧
        (∀ k, k ≤ steps → ∀ s, runStepsUnified k st = .ok s →
          CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
          MemEqOutside2 s.mem st.mem (initSp.toNat - stackBudget) (initSp.toNat + fplan.spillSlots * 8)
            ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
        stFinal.pc = trapPc ∧
        CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
        MemEqOutside2 stFinal.mem st.mem (initSp.toNat - stackBudget) (initSp.toNat + fplan.spillSlots * 8)
          ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
        readWordLE stFinal.mem trapPc = some 0x14000000 ∧
        decodeA64Word 0x14000000 = some (.b 0) ∧
        stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 } := by
  intro fuel
  obtain ⟨_, _, _, _, _, hSpFit, _, _⟩ := validateFuncPrologue_extract hPro
  let stackLo := initSp.toNat - stackBudget
  let stackHi := initSp.toNat + fplan.spillSlots * 8
  have hStackLo : stackLo ≤ initSp.toNat := by omega
  have hStackHiSp : initSp.toNat + fplan.spillSlots * 8 ≤ stackHi := Nat.le_refl _
  have hStackBoundSp : stackHi ≤ 2 ^ 64 := by omega
  have hBudgetLo : stackLo ≤ initSp.toNat - stackBudget := Nat.le_refl _
  have hCodeStackT : MemDisjoint64 ctx.basePc.toNat (ctx.basePc.toNat + ctx.codeBytes.length) stackLo stackHi :=
    memDisjoint64_sub_right hCodeStack (Nat.le_refl _) (by omega)
  have hMemStackT : MemDisjoint64 ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) stackLo stackHi :=
    memDisjoint64_sub_right hMemStack (Nat.le_refl _) (by omega)
  have hb0Dec : decodeA64Word 0x14000000 = some (.b 0) := by decide
  have hb0Enc : encodeA64Instr (.b 0) = 0x14000000 := by decide
  refine Nat.strongRecOn fuel fun fuel ih bi block bplan paramVals env0 curMem st
      hFuelLe hb hbp hBp hMasked hEv hPeak hMemLen hPc hSp hCode hLin hX28 hLocs => by
    have hBVal : validateSingleAArch64Block ctx.m ctx.plan f fplan ctx.prog bi = true :=
      validateFuncBlocksA64Aux_get hBlocks (Nat.zero_le _) (by
        have := lt_length_of_getElem?_some hb; omega)
    have hBEndLe : bplan.endIdx ≤ ctx.prog.length := (validateSingleAArch64Block_startIdx_le hBVal hbp).2
    obtain ⟨hInstrWf, hCallTy, _, hBrIfTy⟩ := progCtx_block_props ctx hf hb
    have hCallArgTy := progCtx_block_callArgTy ctx hf hb
    obtain ⟨hJumpEdge, hBrIfEdge⟩ := progCtx_term_edges ctx hf hb
    unfold validateSingleAArch64Block at hBVal; dsimp only at hBVal
    simp only [hb, hbp] at hBVal
    split at hBVal; · cases hBVal
    rename_i hHdr
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Nat.not_lt, Classical.not_not] at hHdr
    obtain ⟨⟨⟨hStartLeEnd, hEndLeProg⟩, hLocLen⟩, _⟩ := hHdr
    cases hLower : lowerIrBlockSymA64 [] ctx.m f block with
    | none => simp [hLower] at hBVal
    | some pL =>
        simp only [hLower] at hBVal
        split at hBVal; · cases hBVal
        let n0 := pL.1; let irSym := pL.2
        let mbPair := intern64 n0 .memBase
        let st0Sym : SymMachState :=
          { regs := (List.replicate 32 noSym).set regX28 (if ctx.m.memSize > 0 then mbPair.2 else noSym),
            spills := List.replicate fplan.spillSlots noSym, effects := [], flags := none }
        split at hBVal
        · cases hBVal
        · rename_i n2 st1Sym hInitP
          · rw [evalV2Core] at hEv; simp only [hf, hb] at hEv
            simp only [evalV2CorePeak, hf, hb] at hPeak
            have hBp' := hBp
            unfold bindParams at hBp'; split at hBp'; · cases hBp'
            rename_i hplen
            have hplenEq : block.params.length = paramVals.length := by
              cases h : (block.params.length != paramVals.length) <;> simp [h] at hplen
              exact beq_iff_eq.mp (by simpa [bne] using h)
            unfold lowerIrBlockSymA64 at hLower; dsimp only at hLower
            let irSt0 : IrLowerStateA64 := { valSym := List.replicate f.valueTypes.length 0, valDef := List.replicate f.valueTypes.length false, effects := [] }
            have hwf0 : Sym64Wf ([] : List Sym64) := fun _ hi => by cases hi
            have hrel0 : IrEnvRelA64 f [] paramVals [] ctx.memBase (List.replicate f.valueTypes.length 0) irSt0 :=
              ⟨List.length_replicate .., List.length_replicate .., List.length_replicate .., rfl,
               fun id hid => by simp only [irSt0, List.getElem?_replicate, hid, ↓reduceIte]⟩
            cases hbpL : bindIrBlockParamsA64 f.valueTypes.length [] block.params 0
                { valSym := List.replicate f.valueTypes.length 0, valDef := List.replicate f.valueTypes.length false, effects := [] } with
            | none => simp [hbpL] at hLower
            | some p1 =>
                simp only [hbpL] at hLower
                cases hiL : irLowerInstrsA64 ctx.m f.valueTypes.length p1.1 block.instrs p1.2 with
                | none => simp [hiL] at hLower
                | some p2 =>
                    simp only [hiL] at hLower
                    obtain ⟨_, hw1L, hrel1L⟩ := bindIrBlockParamsA64_sim hwf0 hrel0
                      (fun i p ty v hp ht hv => hMasked i p v ty hp hv ht) hbpL env0 hplenEq hBp'
                    obtain ⟨_, _, _, _, heff1L⟩ := bindIrBlockParamsA64_wf hwf0 hbpL
                    have hfinL : n0 = (c64 p2.1 0).1 ∧ irSym.effects = p2.2.effects := by
                      cases htm : block.term with
                      | trap => simp only [htm, Option.some.injEq] at hLower; exact ⟨(congrArg Prod.fst hLower).symm, by rw [show irSym = (Prod.snd pL) from rfl, ← hLower]⟩
                      | ret val =>
                          simp only [htm] at hLower; split at hLower; rotate_left; cases hLower
                          cases hd : p2.2.valDef[val]? with
                          | none => simp [hd] at hLower
                          | some b => cases b with | false => simp [hd] at hLower | true =>
                            cases hs : p2.2.valSym[val]? with
                            | none => simp [hd, hs] at hLower
                            | some _ => simp only [hd, hs, Option.some.injEq] at hLower; exact ⟨(congrArg Prod.fst hLower).symm, by rw [show irSym = (Prod.snd pL) from rfl, ← hLower]⟩
                      | jump _ args =>
                          simp only [htm] at hLower
                          cases hg : gatherSyms p2.2.valSym p2.2.valDef args with
                          | none => simp [hg] at hLower
                          | some _ => simp only [hg, Option.some.injEq] at hLower; exact ⟨(congrArg Prod.fst hLower).symm, by rw [show irSym = (Prod.snd pL) from rfl, ← hLower]⟩
                      | brIf cond _ ta _ ea =>
                          simp only [htm] at hLower; split at hLower; rotate_left; cases hLower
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
                                | some _ => simp only [hd, hs, hg1, hg2, Option.some.injEq] at hLower; exact ⟨(congrArg Prod.fst hLower).symm, by rw [show irSym = (Prod.snd pL) from rfl, ← hLower]⟩
                    have hSt1Eff : st1Sym.effects = [] := by
                      have := initParamLocs_effects hInitP; simpa [st0Sym] using this
                    have hTrapHelper : ∀ (eT : List A64MachEffect) (hw2 : Sym64Wf p2.1) (heff2 : p2.2.effects = irSym.effects)
                        (htrap2 : ExecA64MachEffectsTrap fw peakBound ctx.m p2.1 paramVals ctx.memBase eT [] curMem fuel)
                        (heT : eT = irSym.effects),
                        ∃ (steps : Nat) (trapPc : UInt64) (stFinal : MachineState),
                          trapPc.toNat % 4 = 0 ∧ ctx.basePc.toNat ≤ trapPc.toNat ∧
                          trapPc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length ∧
                          runStepsUnified steps st = .ok stFinal ∧
                          (∀ k, k ≤ steps → ∀ s, runStepsUnified k st = .ok s →
                            CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
                            MemEqOutside2 s.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
                          stFinal.pc = trapPc ∧ CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
                          MemEqOutside2 stFinal.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
                          readWordLE stFinal.mem trapPc = some 0x14000000 ∧
                          decodeA64Word 0x14000000 = some (.b 0) ∧
                          stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 } := by
                      intro eT hw2 _ htrap2 heT
                      have hc0 := c64_spec ⟨paramVals, [], ctx.memBase⟩ p2.1 0 hw2
                      have hwfN0 : Sym64Wf n0 := hfinL.1 ▸ hc0.2.1
                      have hMbSpec := intern64_spec n0 .memBase hwfN0 trivial
                      have hRel0 : SymMachRel mbPair.1 ⟨paramVals, [], ctx.memBase⟩ fplan initSp st0Sym st := by
                        refine ⟨by simp [st0Sym], List.length_replicate .., hSp, ?_, ?_, ?_, fun _ hc => by cases hc⟩
                        · simp only [st0Sym]; rw [List.getElem?_set_ne (by decide), List.getElem?_replicate]; simp [regLr]
                        · intro r hr s hs hne _ _ _
                          simp only [st0Sym] at hs
                          by_cases h28 : r = regX28
                          · subst h28
                            rw [List.getElem?_set_self (by simp [regX28])] at hs
                            cases Option.some.inj hs
                            by_cases hm : ctx.m.memSize > 0
                            · simp only [hm, ↓reduceIte] at *; exact ⟨ctx.memBase, evalSym64_memBase_eq _ hMbSpec.2.2.2, hX28 hm⟩
                            · simp only [hm, ↓reduceIte] at hne; exact absurd rfl hne
                          · rw [List.getElem?_set_ne (Ne.symm h28), List.getElem?_replicate] at hs
                            simp only [hr, ↓reduceIte] at hs; exact absurd (Option.some.inj hs).symm hne
                        · intro k hk s hs hne
                          simp only [st0Sym, List.getElem?_replicate, hk, ↓reduceIte] at hs; exact absurd (Option.some.inj hs).symm hne
                      unfold initParamLocs at hInitP; split at hInitP; · cases hInitP
                      have hExtP := initParamLocsAux_arena_ext hInitP
                      obtain ⟨_, hwfN2, hRelN2⟩ := initParamLocsAux_sound hMbSpec.2.1 hRel0 hInitP
                        (by omega) (fun j l v hl hv => hLocs.2 j l v hl (by simpa using hv))
                      have hExtEnd : ArenaExtends n0 n2 := hMbSpec.1.trans hExtP
                      have htrapN0 : ExecA64MachEffectsTrap fw peakBound ctx.m n0 paramVals ctx.memBase irSym.effects [] curMem fuel := by
                        rw [hfinL.1, ← heT]; exact execA64MachEffectsTrap_ext hc0.1 htrap2
                      cases ht : block.term with
                      | trap =>
                          simp only [ht] at hBVal; split at hBVal; · cases hBVal
                          cases hRng : symExecRange n2 ctx.m ctx.plan fplan ctx.prog bplan.startIdx (bplan.endIdx - 1) true false st1Sym with
                          | none => simp [hRng] at hBVal
                          | some pR =>
                              simp only [hRng] at hBVal; split at hBVal; · cases hBVal
                              rename_i hEffEqB
                              have hEffEq : pR.2.effects = irSym.effects := by
                                by_cases he : pR.2.effects = irSym.effects
                                · exact he
                                · exfalso; exact hEffEqB (by change (pR.2.effects != irSym.effects) = true; rw [bne_iff_ne]; exact he)
                              exact symExecRange_sound_eff_trap hSpAlign hStackLo hStackHiSp hStackBoundSp
                                hBudgetLe hBudgetLo hCodeStackT hMemStackT hCallPeak hFuelLe hCalleeOk hCalleeTrap hFwEq
                                hwfN2 hExtEnd hRelN2 (by rw [hSt1Eff]; rfl) hMemLen hPc hCode hLin hRng htrapN0
                                (by rw [hSt1Eff, hEffEq]; rfl)
                      | ret _ =>
                          simp only [ht] at hBVal; split at hBVal; · cases hBVal
                          cases hRng : symExecRange n2 ctx.m ctx.plan fplan ctx.prog bplan.startIdx (bplan.endIdx - (fplan.savedRegs.length + 4)) true false st1Sym with
                          | none => simp [hRng] at hBVal
                          | some pR =>
                              simp only [hRng] at hBVal; split at hBVal; · cases hBVal
                              rename_i hEffEqB
                              have hEffEq : pR.2.effects = irSym.effects := by
                                by_cases he : pR.2.effects = irSym.effects
                                · exact he
                                · exfalso; exact hEffEqB (by change (pR.2.effects != irSym.effects) = true; rw [bne_iff_ne]; exact he)
                              exact symExecRange_sound_eff_trap hSpAlign hStackLo hStackHiSp hStackBoundSp
                                hBudgetLe hBudgetLo hCodeStackT hMemStackT hCallPeak hFuelLe hCalleeOk hCalleeTrap hFwEq
                                hwfN2 hExtEnd hRelN2 (by rw [hSt1Eff]; rfl) hMemLen hPc hCode hLin hRng htrapN0
                                (by rw [hSt1Eff, hEffEq]; rfl)
                      | jump target _ =>
                          simp only [ht] at hBVal
                          cases htbp : fplan.blocks[target]? with
                          | none => simp [htbp] at hBVal
                          | some tbp =>
                              simp only [htbp] at hBVal
                              cases hce : checkEdgeJump ctx.prog bplan.startIdx bplan.endIdx tbp.startIdx with
                              | mk bodyEnd jumpOk =>
                                  simp only [hce] at hBVal; split at hBVal; · cases hBVal
                                  cases hRng : symExecRange n2 ctx.m ctx.plan fplan ctx.prog bplan.startIdx bodyEnd true false st1Sym with
                                  | none => simp [hRng] at hBVal
                                  | some pR =>
                                      simp only [hRng, Bool.and_eq_true, beq_iff_eq] at hBVal
                                      exact symExecRange_sound_eff_trap hSpAlign hStackLo hStackHiSp hStackBoundSp
                                        hBudgetLe hBudgetLo hCodeStackT hMemStackT hCallPeak hFuelLe hCalleeOk hCalleeTrap hFwEq
                                        hwfN2 hExtEnd hRelN2 (by rw [hSt1Eff]; rfl) hMemLen hPc hCode hLin hRng htrapN0
                                        (by rw [hSt1Eff, hBVal.1.1]; rfl)
                      | brIf cond _ _ _ _ =>
                          simp only [ht] at hBVal; split at hBVal; · cases hBVal
                          obtain ⟨condTy, hCondTy⟩ := hBrIfTy cond _ _ _ _ ht
                          simp only [hCondTy] at hBVal
                          cases hRng : symExecRange n2 ctx.m ctx.plan fplan ctx.prog bplan.startIdx bplan.brIdx true false st1Sym with
                          | none => simp [hRng] at hBVal
                          | some pR =>
                              simp only [hRng] at hBVal; split at hBVal; · cases hBVal
                              rename_i hEffEqB
                              have hEffEq : pR.2.effects = irSym.effects := by
                                by_cases he : pR.2.effects = irSym.effects
                                · exact he
                                · exfalso; exact hEffEqB (by change (pR.2.effects != irSym.effects) = true; rw [bne_iff_ne]; exact he)
                              exact symExecRange_sound_eff_trap hSpAlign hStackLo hStackHiSp hStackBoundSp
                                hBudgetLe hBudgetLo hCodeStackT hMemStackT hCallPeak hFuelLe hCalleeOk hCalleeTrap hFwEq
                                hwfN2 hExtEnd hRelN2 (by rw [hSt1Eff]; rfl) hMemLen hPc hCode hLin hRng htrapN0
                                (by rw [hSt1Eff, hEffEq]; rfl)
                    rcases irLowerInstrsA64_sim_trapped hw1L hInstrWf hCallTy hCallArgTy hrel1L hiL hEv hPeak with
                      ⟨eT, _, hw2L, heff2L, htrap2L⟩ |
                      ⟨eI, allEffs, memMid, fuelMid, envMid, _, hw2L, heff2L, hvlen2L, hmlen2L, hfle2L, hex2L, hrel2L, hevMid, hpkMid⟩
                    · exact hTrapHelper eT hw2L (by rw [hfinL.2, heff2L, heff1L]) htrap2L
                        (by rw [hfinL.2, heff2L, heff1L]; rfl)
                    · -- Instructions completed normally; terminator traps (`.trap`, `.jump`, or `.brIf`).
                      have hc0 := c64_spec ⟨paramVals, allEffs, ctx.memBase⟩ p2.1 0 hw2L
                      have hwfN0 : Sym64Wf n0 := hfinL.1 ▸ hc0.2.1
                      have hrel3L : IrEnvRelA64 f n0 paramVals allEffs ctx.memBase envMid p2.2 :=
                        hfinL.1 ▸ irEnvRelA64_ext hc0.1 (by simpa using hrel2L)
                      have hex3L : ExecA64MachEffects fw peakBound ctx.m n0 paramVals ctx.memBase irSym.effects [] curMem fuel allEffs memMid fuelMid := by
                        rw [hfinL.1, hfinL.2, heff2L, heff1L, List.nil_append]
                        exact execA64MachEffects_ext hc0.1 (by simpa using hex2L)
                      have hMbSpec := intern64_spec n0 .memBase hwfN0 trivial
                      have hRel0 : SymMachRel mbPair.1 ⟨paramVals, [], ctx.memBase⟩ fplan initSp st0Sym st := by
                        refine ⟨by simp [st0Sym], List.length_replicate .., hSp, ?_, ?_, ?_, fun _ hc => by cases hc⟩
                        · simp only [st0Sym]; rw [List.getElem?_set_ne (by decide), List.getElem?_replicate]; simp [regLr]
                        · intro r hr s hs hne _ _ _
                          simp only [st0Sym] at hs
                          by_cases h28 : r = regX28
                          · subst h28
                            rw [List.getElem?_set_self (by simp [regX28])] at hs
                            cases Option.some.inj hs
                            by_cases hm : ctx.m.memSize > 0
                            · simp only [hm, ↓reduceIte] at *; exact ⟨ctx.memBase, evalSym64_memBase_eq _ hMbSpec.2.2.2, hX28 hm⟩
                            · simp only [hm, ↓reduceIte] at hne; exact absurd rfl hne
                          · rw [List.getElem?_set_ne (Ne.symm h28), List.getElem?_replicate] at hs
                            simp only [hr, ↓reduceIte] at hs; exact absurd (Option.some.inj hs).symm hne
                        · intro k hk s hs hne
                          simp only [st0Sym, List.getElem?_replicate, hk, ↓reduceIte] at hs; exact absurd (Option.some.inj hs).symm hne
                      unfold initParamLocs at hInitP; split at hInitP; · cases hInitP
                      have hExtP := initParamLocsAux_arena_ext hInitP
                      obtain ⟨_, hwfN2, hRelN2⟩ := initParamLocsAux_sound hMbSpec.2.1 hRel0 hInitP
                        (by omega) (fun j l v hl hv => hLocs.2 j l v hl (by simpa using hv))
                      have hExtEnd : ArenaExtends n0 n2 := hMbSpec.1.trans hExtP
                      rw [evalV2Core.eq_def] at hevMid; dsimp only at hevMid; simp only [hf, hb] at hevMid
                      simp only [evalV2CorePeak, hf, hb] at hpkMid
                      cases ht : block.term with
                      | ret val =>
                          simp only [ht] at hevMid
                          cases hval : envMid[val]? with
                          | none => simp [hval] at hevMid
                          | some _ => simp [hval] at hevMid
                      | trap =>
                          simp only [ht] at hBVal; split at hBVal; · cases hBVal
                          rename_i hTrapGt
                          cases hRng : symExecRange n2 ctx.m ctx.plan fplan ctx.prog bplan.startIdx (bplan.endIdx - 1) true false st1Sym with
                          | none => simp [hRng] at hBVal
                          | some pR =>
                              simp only [hRng] at hBVal; split at hBVal; · cases hBVal
                              rename_i hEffEqB
                              cases hTIns : ctx.prog[bplan.endIdx - 1]? with
                              | none => simp [hTIns] at hBVal
                              | some tIns =>
                                  simp only [hTIns, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hBVal
                                  have hEffEq : pR.2.effects = irSym.effects := by
                                    by_cases he : pR.2.effects = irSym.effects
                                    · exact he
                                    · exfalso; exact hEffEqB (by change (pR.2.effects != irSym.effects) = true; rw [bne_iff_ne]; exact he)
                                  have hInsEq : tIns = .b 0 := instr_eq_of_encode_eq hTIns hBVal.2 rfl
                                  obtain ⟨sR, stR, effsR, memR, fuelR, hRunR, _, hInvR, hPcR, _, _, _, _, _, _, hCodeR, _, hEqR, _, _, _⟩ :=
                                    symExecRange_sound_eff (by omega) hSpAlign hStackLo hStackHiSp hStackBoundSp
                                      hBudgetLe hBudgetLo hCodeStackT hMemStackT hCallPeak hFuelLe hCalleeOk
                                      hwfN2 hExtEnd hRelN2 (by rw [hSt1Eff]; rfl) hMemLen hPc hCode hLin hRng hex3L
                                      (by rw [hSt1Eff, hEffEq]; simp only [List.nil_append, List.length_nil, Nat.sub_zero, List.take_length])
                                      (remEffs' := []) (by rw [hSt1Eff, hEffEq]; simp only [List.length_nil, Nat.sub_zero, List.drop_length])
                                  have hlen4 := ctx.prog_len_mul4
                                  have hPcNat : stR.pc.toNat = ctx.basePc.toNat + (bplan.endIdx - 1) * 4 := by
                                    rw [hPcR, u64_add_ofNat_toNat (by have := ctx.hBaseBound; omega)]
                                  have ⟨w, hread, hdec⟩ := readWordLE_of_codeLoaded ctx.hBaseAlign ctx.hBaseBound ctx.hDecode hCodeR hTIns
                                  have hwEq : w = 0x14000000 := by
                                    have := decodeA64Word_some_encode hdec; rw [hInsEq, hb0Enc] at this; exact this.symm
                                  rw [hwEq] at hread
                                  have hread' : readWordLE stR.mem stR.pc = some 0x14000000 := by
                                    rw [hPcR, show (UInt64.ofNat ((bplan.endIdx - 1) * 4)) = UInt64.ofNat (bplan.endIdx - 1) * 4 by
                                      rw [Nat.mul_comm, ← u64_ofNat_mul4]]
                                    exact hread
                                  have hstepTrap : stepUnified stR = .ok { stR with steps := stR.steps + 1 } := by
                                    rw [ctx.stepUnified_at hCodeR hPcR hTIns, hInsEq]; unfold stepInstr
                                    have h0 : (stR.pc + (sext26 0 <<< 2)) = stR.pc := by simp [sext26]
                                    have hal : stR.pc.toNat % 4 = 0 := by rw [hPcNat]; have := ctx.hBaseAlign; omega
                                    simp [h0, hal]
                                  exact ⟨sR, stR.pc, stR,
                                    by rw [hPcNat]; have := ctx.hBaseAlign; omega,
                                    by rw [hPcNat]; omega, by rw [hPcNat]; omega,
                                    hRunR, hInvR, rfl, hCodeR, hEqR, hread', hb0Dec, hstepTrap⟩
                      | jump target args =>
                          simp only [ht] at hBVal hLower hevMid hpkMid
                          obtain ⟨defB, hEdgeChk⟩ := hJumpEdge target args ht
                          cases hgS : gatherSyms p2.2.valSym p2.2.valDef args with
                          | none => simp [hgS] at hLower
                          | some e1 =>
                              simp [hgS] at hLower; obtain ⟨_, rfl⟩ := hLower
                              cases fuelMid with
                              | zero => simp at hevMid
                              | succ fuelNext =>
                                  cases htb : f.blocks[target]? with
                                  | none => simp [htb] at hevMid
                                  | some tb =>
                                      cases hgA : gatherArgs envMid args with
                                      | error e => exfalso; simp only [htb, hgA] at hevMid; cases Except.error.inj hevMid; exact gatherArgs_error_ne_trapped hgA rfl
                                      | ok nextArgs =>
                                          cases hbpN : bindParams f.valueTypes.length f.valueTypes tb.params nextArgs with
                                          | error e => exfalso; simp only [htb, hgA, hbpN] at hevMid; cases Except.error.inj hevMid; exact bindParams_error_ne_trapped hbpN rfl
                                          | ok nextEnv =>
                                              simp only [htb, hgA, hbpN] at hevMid hpkMid
                                              cases htbp : fplan.blocks[target]? with
                                              | none => simp [htbp] at hBVal
                                              | some tbp =>
                                                  simp only [htbp] at hBVal
                                                  cases hce : checkEdgeJump ctx.prog bplan.startIdx bplan.endIdx tbp.startIdx with
                                                  | mk bodyEnd jumpOk =>
                                                      simp only [hce] at hBVal; split at hBVal; · cases hBVal
                                                      rename_i hjok
                                                      cases hRng : symExecRange n2 ctx.m ctx.plan fplan ctx.prog bplan.startIdx bodyEnd true false st1Sym with
                                                      | none => simp [hRng] at hBVal
                                                      | some pR =>
                                                          simp only [hRng, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hBVal
                                                          obtain ⟨⟨hEffEq, hn3Lt⟩, hLocsChk⟩ := hBVal
                                                          have hNextMask := checkEdgeArgs_masked_of_rel hrel3L hEdgeChk htb hgS hgA
                                                          have ⟨hlenE, hallE⟩ := gatherSyms_eval hrel3L hgS hgA
                                                          have hbodyLe : bplan.startIdx ≤ bodyEnd ∧ bodyEnd ≤ bplan.endIdx := by
                                                            have hjok' : jumpOk = true := by cases hj : jumpOk with | false => simp [hj] at hjok | true => rfl
                                                            unfold checkEdgeJump at hce; split at hce
                                                            · cases hl : ctx.prog[bplan.endIdx - 1]? with
                                                              | none => simp [hl] at hce; exact absurd (hce.2 ▸ hjok') (by decide)
                                                              | some ins =>
                                                                  simp only [hl] at hce
                                                                  cases hbJ : asBImm26 ins with
                                                                  | none => simp [hbJ] at hce; omega
                                                                  | some _ => simp [hbJ] at hce; omega
                                                            · simp at hce; omega
                                                          obtain ⟨sR, stR, effsR, memR, fuelR, hRunR, _, hInvR, hPcR, hSpR,
                                                            hAeR, hWfR, hRelR, _, hMemLenR, hCodeR, hLinR, hEqR, hExecR, _, _⟩ :=
                                                            symExecRange_sound_eff hbodyLe.1 hSpAlign hStackLo hStackHiSp hStackBoundSp
                                                              hBudgetLe hBudgetLo hCodeStackT hMemStackT hCallPeak hFuelLe hCalleeOk
                                                              hwfN2 hExtEnd hRelN2 (by rw [hSt1Eff]; rfl) hMemLen hPc hCode hLin hRng hex3L
                                                              (by rw [hSt1Eff, hEffEq, hfinL.2]; simp only [List.nil_append, List.length_nil, Nat.sub_zero, List.take_length])
                                                              (remEffs' := []) (by rw [hSt1Eff, hEffEq, hfinL.2]; simp only [List.length_nil, Nat.sub_zero, List.drop_length])
                                                          cases hExecR
                                                          have hTBVal : validateSingleAArch64Block ctx.m ctx.plan f fplan ctx.prog target = true :=
                                                            validateFuncBlocksA64Aux_get hBlocks (Nat.zero_le _) (by
                                                              have := lt_length_of_getElem?_some htb; omega)
                                                          have hTbpValid := validateSingleAArch64Block_get_paramLocs_valid hTBVal htbp
                                                          have hLocsT : LocsLoadedA64 fplan initSp stR tbp.paramLocs nextArgs :=
                                                            checkLocsMatchSyms_sound hRelR hTbpValid hLocsChk
                                                              (by omega) (fun j s v hs hv => by
                                                                have hj := lt_length_of_getElem?_some hs
                                                                obtain ⟨v', hev', hv'⟩ := hallE j hj
                                                                rw [List.getElem?_eq_getElem hj] at hs; cases Option.some.inj hs
                                                                rw [hv] at hv'; cases Option.some.inj hv'
                                                                exact evalSym64_ext _ (hExtEnd.trans hAeR) hev')
                                                          have hStepTgt : ∃ jSteps stT,
                                                              jSteps ≤ 1 ∧
                                                              runStepsUnified jSteps stR = .ok stT ∧
                                                              stT.pc = ctx.basePc + UInt64.ofNat (tbp.startIdx * 4) ∧
                                                              stT.sp = stR.sp ∧ stT.regs = stR.regs ∧ stT.mem = stR.mem := by
                                                            have hjok' : jumpOk = true := by cases hj : jumpOk with | false => simp [hj] at hjok | true => rfl
                                                            unfold checkEdgeJump at hce
                                                            by_cases hgt : bplan.endIdx > bplan.startIdx
                                                            · simp only [hgt, ↓reduceIte] at hce
                                                              cases hl : ctx.prog[bplan.endIdx - 1]? with
                                                              | none => simp [hl] at hce; exact absurd (hce.2 ▸ hjok') (by decide)
                                                              | some ins =>
                                                                  simp only [hl] at hce
                                                                  cases hbJ : asBImm26 ins with
                                                                  | none =>
                                                                      simp only [hbJ, Prod.mk.injEq] at hce
                                                                      exact ⟨0, stR, by decide, rfl, by rw [hPcR, ← hce.1, beq_iff_eq.mp (hce.2.trans hjok')], rfl, rfl, rfl⟩
                                                                  | some imm26 =>
                                                                      simp only [hbJ, Prod.mk.injEq] at hce
                                                                      obtain ⟨hmE, hdst⟩ := hce; subst hmE
                                                                      cases ins with
                                                                      | b imm' =>
                                                                          simp only [asBImm26, Option.some.injEq] at hbJ; subst hbJ
                                                                          have hsu := ctx.stepUnified_at hCodeR hPcR hl
                                                                          have hlen4 := ctx.prog_len_mul4
                                                                          have hTbpEnd : tbp.startIdx ≤ ctx.prog.length := by
                                                                            have hh := validateSingleAArch64Block_startIdx_le hTBVal htbp
                                                                            exact Nat.le_trans hh.1 hh.2
                                                                          have hPcT := u64_shift2_pc_eq (basePc := ctx.basePc) (cur := bplan.endIdx - 1) (progLen := ctx.prog.length) (off := sext26 imm') (by have := hbodyLe.2; omega) (by have := ctx.hBaseBound; have := ctx.prog_len_mul4; omega) (by rw [beq_iff_eq.mp (hdst.trans hjok')]; exact hTbpEnd)
                                                                          have hAl : (stR.pc + (sext26 imm' <<< 2)).toNat % 4 = 0 := by
                                                                            rw [hPcR, hPcT, beq_iff_eq.mp (hdst.trans hjok'), UInt64.toNat_add, show (UInt64.ofNat (tbp.startIdx * 4)).toNat = (tbp.startIdx * 4) % 2 ^ 64 from rfl]
                                                                            have := ctx.hBaseAlign; omega
                                                                          let stT : MachineState := { stR with pc := stR.pc + (sext26 imm' <<< 2), steps := stR.steps + 1 }
                                                                          have hsi : stepInstr stR (.b imm') = .ok stT := by
                                                                            dsimp only [stepInstr]; have hbEq : ((stR.pc + (sext26 imm' <<< 2)).toNat % 4 == 0) = true := by rw [beq_iff_eq]; exact hAl
                                                                            rw [hbEq]; rfl
                                                                          exact ⟨1, stT, by decide, by rw [runStepsUnified, hsu, hsi]; rfl,
                                                                            by dsimp only [stT]; rw [hPcR, hPcT, beq_iff_eq.mp (hdst.trans hjok')], rfl, rfl, rfl⟩
                                                                      | _ => simp [asBImm26] at hbJ
                                                            · simp only [hgt, ↓reduceIte, Prod.mk.injEq] at hce
                                                              exact ⟨0, stR, by decide, rfl, by rw [hPcR, ← hce.1, beq_iff_eq.mp (hce.2.trans hjok')], rfl, rfl, rfl⟩
                                                          obtain ⟨jSteps, stT, hjle, hRunJ, hPcT, hSpT, hRegsT, hMemT⟩ := hStepTgt
                                                          have hX28R : ctx.m.memSize > 0 → readRegZr stT regX28 = ctx.memBase := fun hm => by
                                                            have hmb28 : pR.2.regs[regX28]? = some mbPair.2 := by
                                                              rw [symExecRangeAux_preserves_x28 hm hRng,
                                                                  initParamLocsAux_preserves_x28 (decide_eq_true hm) hInitP]; simp only ; rw [List.getElem?_set_self (by simp [regX28])]; simp only [hm, ↓reduceIte]; exact congrArg (fun n => some (intern64 n .memBase).2) hfinL.1.symm
                                                            have hmbEv := evalSym64_ext ⟨paramVals, allEffs, ctx.memBase⟩ (hExtP.trans hAeR) (evalSym64_memBase_eq _ hMbSpec.2.2.2)
                                                            have hneNo : mbPair.2 ≠ noSym := by have hltM := hMbSpec.2.2.1; have hle1 := hExtP.1; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hltM (Nat.le_trans hle1 (Nat.le_trans hAeR.1 (Nat.le_of_lt hn3Lt))))
                                                            obtain ⟨v, hv, hr⟩ := hRelR.regRel regX28 (by decide) mbPair.2 hmb28 hneNo (by decide) (by decide) (by decide)
                                                            rw [hmbEv] at hv; cases Option.some.inj hv; simpa [readRegZr, hRegsT] using hr
                                                          have hpkNext : evalV2CorePeak fw ctx.m fuelNext memMid (.block fi target nextEnv) ≤ peakBound := by
                                                            simp only [evalV2CorePeak, hf, htb]; exact hpkMid
                                                          obtain ⟨tSteps, trapPc, stF, hTAl, hTLo, hTHi, hRunT, hInvT, hTPc, hCCode, hCEq, hTW, hTDec, hTStep⟩ :=
                                                            ih fuelNext (by omega)
                                                              (by omega) htb htbp hbpN hNextMask hevMid hpkNext hMemLenR hPcT (hSpT.trans hSpR)
                                                              (by rwa [hMemT]) (by rwa [hMemT]) hX28R
                                                              ⟨hLocsT.1, fun j l v hl hv => by
                                                                have h := hLocsT.2 j l v hl hv
                                                                cases l with
                                                                | reg64 r => simpa [readRegZr, hRegsT] using h
                                                                | spill64 sp => simpa [hMemT] using h⟩
                                                          have hRunRJ : runStepsUnified (sR + jSteps) st = .ok stT := by
                                                            rw [runStepsUnified_add sR jSteps st stR hRunR]; exact hRunJ
                                                          refine ⟨(sR + jSteps) + tSteps, trapPc, stF, hTAl, hTLo, hTHi,
                                                            by rw [runStepsUnified_add (sR + jSteps) tSteps st stT hRunRJ]; exact hRunT,
                                                            fun k hk s hr => by
                                                              by_cases h1 : k ≤ sR
                                                              · exact hInvR k h1 s hr
                                                              · by_cases h2 : k ≤ sR + jSteps
                                                                · have hsub := runStepsUnified_add sR (k - sR) st stR hRunR
                                                                  rw [show sR + (k - sR) = k by omega] at hsub; rw [hsub] at hr
                                                                  have hmEq : s.mem = stR.mem := by
                                                                    cases hsub2 : k - sR with
                                                                    | zero => rw [hsub2] at hr; simp [runStepsUnified] at hr; subst hr; rfl
                                                                    | succ j' =>
                                                                        rw [hsub2] at hr
                                                                        have hj1 : jSteps = 1 := by omega
                                                                        have hj0 : j' = 0 := by omega
                                                                        rw [hj1] at hRunJ; rw [hj0] at hr
                                                                        simp only [runStepsUnified] at hr hRunJ
                                                                        cases hsu : stepUnified stR with
                                                                        | ok s' => simp only [hsu, ExecOutcome.ok.injEq] at hr hRunJ; exact (congrArg MachineState.mem (hr.symm.trans hRunJ)).trans hMemT
                                                                        | trap _ => simp [hsu] at hr
                                                                        | outOfFuel => simp [hsu] at hr
                                                                  exact ⟨by rwa [hmEq], by rwa [hmEq]⟩
                                                                · have hsub := runStepsUnified_add (sR + jSteps) (k - (sR + jSteps)) st stT hRunRJ
                                                                  rw [show sR + jSteps + (k - (sR + jSteps)) = k by omega] at hsub; rw [hsub] at hr
                                                                  obtain ⟨hc, he⟩ := hInvT (k - (sR + jSteps)) (by omega) s hr
                                                                  exact ⟨hc, memEqOutside2_trans he (by rwa [hMemT])⟩,
                                                            hTPc, hCCode, memEqOutside2_trans hCEq (by rwa [hMemT]), hTW, hTDec, hTStep⟩
                      | brIf cond tt ta et ea =>
                          simp only [ht] at hBVal hLower hevMid hpkMid
                          obtain ⟨defB, hEdge1Chk, hEdge2Chk⟩ := hBrIfEdge cond tt ta et ea ht
                          obtain ⟨condTy, hCondTy⟩ := hBrIfTy cond tt ta et ea ht
                          split at hBVal; · cases hBVal
                          rename_i hBrBounds
                          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hBrBounds
                          obtain ⟨⟨hBrLo, hBrMid⟩, hBrHi⟩ := hBrBounds
                          simp only [hCondTy] at hBVal
                          cases hRng : symExecRange n2 ctx.m ctx.plan fplan ctx.prog bplan.startIdx bplan.brIdx true false st1Sym with
                          | none => simp [hRng] at hBVal
                          | some pR =>
                              simp only [hRng] at hBVal; split at hBVal; · cases hBVal
                              rename_i hEffEqB
                              cases hBrIns : ctx.prog[bplan.brIdx]? with
                              | none => simp [hBrIns] at hBVal
                              | some brIns =>
                                  simp only [hBrIns] at hBVal
                                  cases hCbz : asCbzOrCbnz brIns with
                                  | none => simp [hCbz] at hBVal
                                  | some brData =>
                                      rcases brData with ⟨isCbnz, sf, rt, imm19⟩
                                      simp only [hCbz] at hBVal; split at hBVal; · cases hBVal
                                      rename_i hSfEqB
                                      cases hRt : readSymReg pR.1 pR.2 rt with
                                      | none => simp [hRt] at hBVal
                                      | some pC =>
                                          simp only [hRt] at hBVal; split at hBVal; · cases hBVal
                                          rename_i hCvEqB; split at hBVal; · cases hBVal
                                          rename_i hDstEqB
                                          cases hdc : p2.2.valDef[cond]? with
                                          | none => simp [hdc] at hLower
                                          | some bc => cases bc with | false => simp [hdc] at hLower | true =>
                                            cases hsc : p2.2.valSym[cond]? with
                                            | none => simp [hdc, hsc] at hLower
                                            | some cs =>
                                                cases hg1 : gatherSyms p2.2.valSym p2.2.valDef ta with
                                                | none => simp [hdc, hsc, hg1] at hLower
                                                | some e1 =>
                                                    cases hg2 : gatherSyms p2.2.valSym p2.2.valDef ea with
                                                    | none => simp [hdc, hsc, hg1, hg2] at hLower
                                                    | some e2 =>
                                                        split at hLower; rotate_left; · cases hLower
                                                        simp only [hdc, hsc, hg1, hg2, Option.some.injEq] at hLower
                                                        have hIrEq : irSym = { effects := p2.2.effects, retSym := (c64 p2.1 0).2, edge1Syms := e1, edge2Syms := e2, condSym := cs } := (congrArg Prod.snd hLower).symm
                                                        cases fuelMid with
                                                        | zero => simp at hevMid
                                                        | succ fuelNext =>
                                                            cases hcv : envMid[cond]? with
                                                            | none => simp [hcv] at hevMid
                                                            | some cv =>
                                                                simp only [hcv] at hevMid hpkMid
                                                                obtain ⟨hevC, hcvMask⟩ := irEnvRelA64_get hrel3L hdc hsc hcv hCondTy
                                                                have hEffEq : pR.2.effects = irSym.effects := by
                                                                  by_cases he : pR.2.effects = irSym.effects
                                                                  · exact he
                                                                  · exfalso; exact hEffEqB (by change (pR.2.effects != irSym.effects) = true; rw [bne_iff_ne]; exact he)
                                                                have hSfEq : sf = condTy.is64 := by
                                                                  by_cases he : sf = condTy.is64
                                                                  · exact he
                                                                  · exfalso; exact hSfEqB (by change (sf != condTy.is64) = true; rw [bne_iff_ne]; exact he)
                                                                have hCvEq : pC.2 = cs := by
                                                                  have hCsEq : pL.2.condSym = cs := by rw [← hLower]
                                                                  by_cases he : pC.2 = cs
                                                                  · exact he
                                                                  · exfalso; exact hCvEqB (by rw [hCsEq]; change (pC.2 != cs) = true; rw [bne_iff_ne]; exact he)
                                                                have hDstEq : (UInt64.ofNat bplan.brIdx + sext19 imm19).toNat = bplan.elseStubIdx := by
                                                                  by_cases he : (UInt64.ofNat bplan.brIdx + sext19 imm19).toNat = bplan.elseStubIdx
                                                                  · exact he
                                                                  · exfalso; exact hDstEqB (by change ((UInt64.ofNat bplan.brIdx + sext19 imm19).toNat != bplan.elseStubIdx) = true; rw [bne_iff_ne]; exact he)
                                                                obtain ⟨sR, stR, effsR, memR, fuelR, hRunR, _, hInvR, hPcR, hSpR,
                                                                  hAeR, hWfR, hRelR, _, hMemLenR, hCodeR, hLinR, hEqR, hExecR, _, _⟩ :=
                                                                  symExecRange_sound_eff hBrLo hSpAlign hStackLo hStackHiSp hStackBoundSp
                                                                    hBudgetLe hBudgetLo hCodeStackT hMemStackT hCallPeak hFuelLe hCalleeOk
                                                                    hwfN2 hExtEnd hRelN2 (by rw [hSt1Eff]; rfl) hMemLen hPc hCode hLin hRng hex3L
                                                                    (by rw [hSt1Eff, hEffEq]; simp only [List.nil_append, List.length_nil, Nat.sub_zero, List.take_length])
                                                                    (remEffs' := []) (by rw [hSt1Eff, hEffEq]; simp only [List.length_nil, Nat.sub_zero, List.drop_length])
                                                                cases hExecR
                                                                obtain ⟨heC, hwC, cv', hcv', hrt⟩ := readSymReg_sound hWfR hRelR hRt
                                                                rw [hCvEq] at hcv'
                                                                have hevCE := evalSym64_ext ⟨paramVals, allEffs, ctx.memBase⟩ ((hExtEnd.trans hAeR).trans heC) hevC
                                                                rw [hevCE] at hcv'; cases Option.some.inj hcv'
                                                                have hZeroEq : (if sf then (readRegZr stR rt == 0) else (readRegZr stR rt).toUInt32 == 0) = (cv == 0) := by
                                                                  rw [hrt, hSfEq]; cases hc64 : condTy.is64
                                                                  · exact maskVal_toUInt32_eq_zero_iff hc64 hcvMask
                                                                  · rfl
                                                                have hlen4 := ctx.prog_len_mul4
                                                                have hPcStub := u64_shift2_pc_eq (basePc := ctx.basePc) (cur := bplan.brIdx) (progLen := ctx.prog.length) (off := sext19 imm19) (by omega : bplan.brIdx < ctx.prog.length) (by have := ctx.hBaseBound; have := ctx.prog_len_mul4; omega) (by rw [hDstEq]; exact Nat.le_trans hBrHi hBEndLe)
                                                                have hStubAl : (stR.pc + (sext19 imm19 <<< 2)).toNat % 4 = 0 := by
                                                                  rw [hPcR, hPcStub, UInt64.toNat_add, show (UInt64.ofNat ((UInt64.ofNat bplan.brIdx + sext19 imm19).toNat * 4)).toNat = ((UInt64.ofNat bplan.brIdx + sext19 imm19).toNat * 4) % 2 ^ 64 from rfl]
                                                                  have := ctx.hBaseAlign; omega
                                                                let takeBranch := if isCbnz then (cv != 0) else (cv == 0)
                                                                let nextIdx := if takeBranch then bplan.elseStubIdx else bplan.brIdx + 1
                                                                let stB : MachineState := { stR with pc := ctx.basePc + UInt64.ofNat (nextIdx * 4), steps := stR.steps + 1 }
                                                                have hbrStep : stepUnified stR = .ok stB := by
                                                                  rw [ctx.stepUnified_at hCodeR hPcR hBrIns]
                                                                  cases brIns with
                                                                  | cbz sf' rt' imm' =>
                                                                      simp only [asCbzOrCbnz, Option.some.injEq, Prod.mk.injEq] at hCbz
                                                                      obtain ⟨rfl, rfl, rfl, rfl⟩ := hCbz; unfold stepInstr; dsimp only
                                                                      have hSfZero : (readRegSf stR sf' rt' == 0) = (cv == 0) := by
                                                                        unfold readRegSf; cases hsf : sf'
                                                                        · simp only [maskSf, hrt, Bool.false_eq_true, ↓reduceIte]
                                                                          exact zext32_beq_zero_iff (hSfEq.symm.trans hsf) hcvMask
                                                                        · simp only [maskSf, hrt, ↓reduceIte]
                                                                      rw [hSfZero]
                                                                      have hnextPcB : (if (cv == 0) = true then stR.pc + (sext19 imm' <<< 2) else stR.pc + 4) =
                                                                          ctx.basePc + UInt64.ofNat (nextIdx * 4) := by
                                                                        by_cases hz : cv = 0
                                                                        · simp only [hz, beq_self_eq_true, ↓reduceIte, takeBranch, nextIdx]; rw [hPcR, hPcStub, hDstEq]; rfl
                                                                        · have hne : (cv == 0) = false := beq_false_of_ne hz
                                                                          simp only [hne, Bool.false_eq_true, ↓reduceIte, takeBranch, nextIdx]; rw [hPcR, stepUnified_nextPc (ctx := ctx) (idx := bplan.brIdx) (by omega)]
                                                                      have halB : (ctx.basePc + UInt64.ofNat (nextIdx * 4)).toNat % 4 = 0 := by
                                                                        rw [UInt64.toNat_add, show (UInt64.ofNat (nextIdx * 4)).toNat = (nextIdx * 4) % 2 ^ 64 from rfl]
                                                                        have := ctx.hBaseAlign; omega
                                                                      simp only [hnextPcB, halB, beq_self_eq_true, ↓reduceIte, stB]
                                                                  | cbnz sf' rt' imm' =>
                                                                      simp only [asCbzOrCbnz, Option.some.injEq, Prod.mk.injEq] at hCbz
                                                                      obtain ⟨rfl, rfl, rfl, rfl⟩ := hCbz; unfold stepInstr; dsimp only
                                                                      have hSfZero : (readRegSf stR sf' rt' != 0) = (cv != 0) := by
                                                                        have h0 : (readRegSf stR sf' rt' == 0) = (cv == 0) := by
                                                                          unfold readRegSf; cases hsf : sf'
                                                                          · simp only [maskSf, hrt, Bool.false_eq_true, ↓reduceIte]
                                                                            exact zext32_beq_zero_iff (hSfEq.symm.trans hsf) hcvMask
                                                                          · simp only [maskSf, hrt, ↓reduceIte]
                                                                        simp [bne, h0]
                                                                      rw [hSfZero]
                                                                      have hnextPcB : (if (cv != 0) = true then stR.pc + (sext19 imm' <<< 2) else stR.pc + 4) =
                                                                          ctx.basePc + UInt64.ofNat (nextIdx * 4) := by
                                                                        by_cases hz : cv = 0
                                                                        · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, takeBranch, nextIdx]; rw [hPcR, stepUnified_nextPc (ctx := ctx) (idx := bplan.brIdx) (by omega)]
                                                                        · have hne : (cv != 0) = true := by simp [bne, beq_false_of_ne hz]
                                                                          simp only [hne, ↓reduceIte, takeBranch, nextIdx]; rw [hPcR, hPcStub, hDstEq]
                                                                      have halB : (ctx.basePc + UInt64.ofNat (nextIdx * 4)).toNat % 4 = 0 := by
                                                                        rw [UInt64.toNat_add, show (UInt64.ofNat (nextIdx * 4)).toNat = (nextIdx * 4) % 2 ^ 64 from rfl]
                                                                        have := ctx.hBaseAlign; omega
                                                                      simp only [hnextPcB, halB, beq_self_eq_true, ↓reduceIte, stB]
                                                                  | _ => simp [asCbzOrCbnz] at hCbz
                                                                have hEdgeTrap : ∀ {tgt : Nat} {edgeArgs edgeSyms : List Nat} {slS slE : Nat}
                                                                    {nIn : List Sym64} {symIn : SymMachState} {nOut : List Sym64},
                                                                    ArenaExtends n2 nIn → Sym64Wf nIn →
                                                                    SymMachRel nIn ⟨paramVals, allEffs, ctx.memBase⟩ fplan initSp symIn stB →
                                                                    (ctx.m.memSize > 0 → symIn.regs[regX28]? = some mbPair.2) →
                                                                    validateEdgeSlice nIn ctx.m ctx.plan fplan ctx.prog slS slE tgt edgeSyms symIn = some nOut →
                                                                    stB.pc = ctx.basePc + UInt64.ofNat (slS * 4) →
                                                                    checkEdgeArgs f defB tgt edgeArgs = true →
                                                                    gatherSyms p2.2.valSym p2.2.valDef edgeArgs = some edgeSyms →
                                                                    (match f.blocks[tgt]? with
                                                                     | none => Except.error EvalErrorV2.internalInvariant
                                                                     | some tb =>
                                                                       match gatherArgs envMid edgeArgs with
                                                                       | .error e => .error e
                                                                       | .ok na =>
                                                                         match bindParams f.valueTypes.length f.valueTypes tb.params na with
                                                                         | .error e => .error e
                                                                         | .ok ne => evalV2Core ctx.m fuelNext memMid (.block fi tgt ne)) = .error .trapped →
                                                                    (match f.blocks[tgt]? with
                                                                     | none => 0
                                                                     | some tb =>
                                                                       match gatherArgs envMid edgeArgs with
                                                                       | .error _ => 0
                                                                       | .ok na =>
                                                                         match bindParams f.valueTypes.length f.valueTypes tb.params na with
                                                                         | .error _ => 0
                                                                         | .ok ne =>
                                                                           match f.blocks[tgt]? with
                                                                           | none => 0
                                                                           | some b => evalV2CorePeak fw ctx.m fuelNext memMid (.instrs fi tgt b.instrs ne)) ≤ peakBound →
                                                                    ∃ (steps : Nat) (trapPc : UInt64) (stFinal : MachineState),
                                                                      trapPc.toNat % 4 = 0 ∧ ctx.basePc.toNat ≤ trapPc.toNat ∧
                                                                      trapPc.toNat + 4 ≤ ctx.basePc.toNat + ctx.codeBytes.length ∧
                                                                      runStepsUnified steps st = .ok stFinal ∧
                                                                      (∀ k, k ≤ steps → ∀ s, runStepsUnified k st = .ok s →
                                                                        CodeLoaded s.mem ctx.basePc ctx.codeBytes ∧
                                                                        MemEqOutside2 s.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize)) ∧
                                                                      stFinal.pc = trapPc ∧ CodeLoaded stFinal.mem ctx.basePc ctx.codeBytes ∧
                                                                      MemEqOutside2 stFinal.mem st.mem stackLo stackHi ctx.memBase.toNat (ctx.memBase.toNat + ctx.m.memSize) ∧
                                                                      readWordLE stFinal.mem trapPc = some 0x14000000 ∧
                                                                      decodeA64Word 0x14000000 = some (.b 0) ∧
                                                                      stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 } := by
                                                                  intro tgt edgeArgs edgeSyms slS slE nIn symIn nOut hAeIn hWfIn hRelIn hx28In hValE hPcE hEdgeE hgSE hevE hpkE
                                                                  cases htb : f.blocks[tgt]? with
                                                                  | none =>
                                                                      have : checkEdgeArgs f defB tgt edgeArgs = false := by simp [checkEdgeArgs, htb]
                                                                      rw [this] at hEdgeE; cases hEdgeE
                                                                  | some tb =>
                                                                      simp only [htb] at hevE hpkE
                                                                      cases hgA : gatherArgs envMid edgeArgs with
                                                                      | error e => exfalso; rw [hgA] at hevE; exact gatherArgs_error_ne_trapped hgA (Except.error.inj hevE)
                                                                      | ok na =>
                                                                          rw [hgA] at hevE hpkE
                                                                          cases hbpN : bindParams f.valueTypes.length f.valueTypes tb.params na with
                                                                          | error e => exfalso; dsimp only at hevE; rw [hbpN] at hevE; exact bindParams_error_ne_trapped hbpN (Except.error.inj hevE)
                                                                          | ok ne =>
                                                                              simp only [hbpN] at hevE hpkE
                                                                              have hTBVal : validateSingleAArch64Block ctx.m ctx.plan f fplan ctx.prog tgt = true :=
                                                                                validateFuncBlocksA64Aux_get hBlocks (Nat.zero_le _) (by
                                                                                  have := lt_length_of_getElem?_some htb; omega)
                                                                              cases htbp : fplan.blocks[tgt]? with
                                                                              | none => simp [validateEdgeSlice, htbp] at hValE
                                                                              | some tbp =>
                                                                                  have hTbpValid := validateSingleAArch64Block_get_paramLocs_valid hTBVal htbp
                                                                                  have hTbpEnd : tbp.startIdx ≤ ctx.prog.length := by
                                                                                    have hh := validateSingleAArch64Block_startIdx_le hTBVal htbp
                                                                                    exact Nat.le_trans hh.1 hh.2
                                                                                  have ⟨hlenE, hallE⟩ := gatherSyms_eval hrel3L hgSE hgA
                                                                                  have hNextMask := checkEdgeArgs_masked_of_rel hrel3L hEdgeE htb hgSE hgA
                                                                                  obtain ⟨eSteps, stE, hRunE, _, hInvE, hPcT, hSpT, hCodeT, hLinT, hEqT, hLocsT, _, _, hX28T⟩ :=
                                                                                    validateEdgeSlice_sound hSpAlign hStackLo hStackHiSp hStackBoundSp hCodeStackT hMemStackT
                                                                                      hMemLenR hWfIn hRelIn htbp hTbpValid hTbpEnd hValE hPcE hCodeR hLinR hlenE
                                                                                      (fun j s v hs hv => by
                                                                                        have hj := lt_length_of_getElem?_some hs
                                                                                        obtain ⟨v', hev', hv'⟩ := hallE j hj
                                                                                        rw [List.getElem?_eq_getElem hj] at hs; cases Option.some.inj hs
                                                                                        rw [hv] at hv'; cases Option.some.inj hv'
                                                                                        exact evalSym64_ext _ (hExtEnd.trans hAeIn) hev')
                                                                                  have hEqRB := memEqOutside2_trans hEqT hEqR
                                                                                  have hX28E : ctx.m.memSize > 0 → readRegZr stE regX28 = ctx.memBase := fun hm =>
                                                                                    hX28T mbPair.2 ctx.memBase hm (hx28In hm)
                                                                                      (by have hltM := hMbSpec.2.2.1; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hltM (Nat.le_trans hExtP.1 (Nat.le_trans hAeIn.1 (Nat.le_trans (validateEdgeSlice_ext_wf hSpAlign hStackLo hStackHiSp hStackBoundSp hCodeStackT hMemStackT hMemLenR hWfIn hRelIn hCodeR hLinR hValE).1.1 (Nat.le_of_lt (validateEdgeSlice_len_lt hValE)))))))
                                                                                      (evalSym64_ext ⟨paramVals, allEffs, ctx.memBase⟩ (hExtP.trans hAeIn) (evalSym64_memBase_eq _ hMbSpec.2.2.2))
                                                                                  have hpkNext : evalV2CorePeak fw ctx.m fuelNext memMid (.block fi tgt ne) ≤ peakBound := by
                                                                                    simp only [evalV2CorePeak, hf, htb]; exact hpkE
                                                                                  obtain ⟨tSteps, trapPc, stF, hTAl, hTLo, hTHi, hRunT, hInvT, hTPc, hCCode, hCEq, hTW, hTDec, hTStep⟩ :=
                                                                                    ih fuelNext (by omega)
                                                                                      (by omega) htb htbp hbpN hNextMask hevE hpkNext hMemLenR hPcT hSpT hCodeT hLinT hX28E hLocsT
                                                                                  have hRunRB : runStepsUnified (sR + 1) st = .ok stB := by
                                                                                    rw [runStepsUnified_add sR 1 st stR hRunR]; simp [runStepsUnified, hbrStep]
                                                                                  have hRunRBE : runStepsUnified ((sR + 1) + eSteps) st = .ok stE := by
                                                                                    rw [runStepsUnified_add (sR + 1) eSteps st stB hRunRB]; exact hRunE
                                                                                  refine ⟨((sR + 1) + eSteps) + tSteps, trapPc, stF, hTAl, hTLo, hTHi,
                                                                                    by rw [runStepsUnified_add ((sR + 1) + eSteps) tSteps st stE hRunRBE]; exact hRunT,
                                                                                    fun k hk s hr => by
                                                                                      by_cases h1 : k ≤ sR
                                                                                      · exact hInvR k h1 s hr
                                                                                      · by_cases h2 : k ≤ (sR + 1) + eSteps
                                                                                        · have hsub := runStepsUnified_add (sR + 1) (k - (sR + 1)) st stB hRunRB
                                                                                          rw [show sR + 1 + (k - (sR + 1)) = k by omega] at hsub; rw [hsub] at hr
                                                                                          obtain ⟨hc, he⟩ := hInvE (k - (sR + 1)) (by omega) s hr
                                                                                          exact ⟨hc, memEqOutside2_trans he hEqR⟩
                                                                                        · have hsub := runStepsUnified_add ((sR + 1) + eSteps) (k - ((sR + 1) + eSteps)) st stE hRunRBE
                                                                                          rw [show sR + 1 + eSteps + (k - (sR + 1 + eSteps)) = k by omega] at hsub; rw [hsub] at hr
                                                                                          obtain ⟨hc, he⟩ := hInvT (k - ((sR + 1) + eSteps)) (by omega) s hr
                                                                                          exact ⟨hc, memEqOutside2_trans he hEqRB⟩,
                                                                                    hTPc, hCCode, memEqOutside2_trans hCEq hEqRB, hTW, hTDec, hTStep⟩
                                                                have hRelB : SymMachRel pR.1 ⟨paramVals, allEffs, ctx.memBase⟩ fplan initSp pR.2 stB :=
                                                                  ⟨hRelR.regsLen, hRelR.spillsLen, hRelR.spEq, hRelR.lrNone, hRelR.regRel, hRelR.spillRel, hRelR.flagsRel⟩
                                                                have hX28PR : ctx.m.memSize > 0 → pR.2.regs[regX28]? = some mbPair.2 := fun hm => by
                                                                  rw [symExecRangeAux_preserves_x28 hm hRng,
                                                                      initParamLocsAux_preserves_x28 (decide_eq_true hm) hInitP]
                                                                  simp only ; rw [List.getElem?_set_self (by simp [regX28])]; simp only [hm, ↓reduceIte]
                                                                  have hpL1 : pL.1 = n0 := (congrArg Prod.fst hLower).symm.trans hfinL.1.symm
                                                                  exact congrArg (fun n => some (intern64 n .memBase).2) hpL1
                                                                have he1Eq : pL.2.edge1Syms = e1 := by rw [← hLower]
                                                                have he2Eq : pL.2.edge2Syms = e2 := by rw [← hLower]
                                                                rw [he1Eq, he2Eq] at hBVal
                                                                cases hic : isCbnz with
                                                                | false =>
                                                                    simp only [hic, Bool.not_false, ↓reduceIte] at hBVal
                                                                    cases hS1 : validateEdgeSlice pC.1 ctx.m ctx.plan fplan ctx.prog (bplan.brIdx + 1) bplan.elseStubIdx tt e1 pR.2 with
                                                                    | none => simp [hS1] at hBVal
                                                                    | some n5 =>
                                                                        simp only [hS1, Option.isSome_iff_exists] at hBVal; obtain ⟨n6, hS2⟩ := hBVal
                                                                        cases htak : (cv != 0) with
                                                                        | false =>
                                                                            have hz : (cv == 0) = true := by by_cases h0 : cv = 0 <;> simp [h0, bne] at htak ⊢
                                                                            have ⟨hAe5, hWf5, _⟩ := validateEdgeSlice_ext_wf hSpAlign hStackLo hStackHiSp hStackBoundSp hCodeStackT hMemStackT hMemLenR hwC (symMachRel_ext hRelB heC) hCodeR hLinR hS1
                                                                            simp only [htak, Bool.false_eq_true, ↓reduceIte] at hevMid hpkMid
                                                                            exact hEdgeTrap (symIn := { regs := pR.2.regs, spills := pR.2.spills, effects := [], flags := pR.2.flags })
                                                                              ((hAeR.trans heC).trans hAe5) hWf5
                                                                              (symMachRel_ext ⟨hRelR.regsLen, hRelR.spillsLen, hRelR.spEq, hRelR.lrNone, hRelR.regRel, hRelR.spillRel, hRelR.flagsRel⟩ (heC.trans hAe5))
                                                                              hX28PR hS2
                                                                              (by simp [stB, nextIdx, takeBranch, hic, hz]) hEdge2Chk hg2 hevMid hpkMid
                                                                        | true =>
                                                                            have hz : (cv == 0) = false := by by_cases h0 : cv = 0 <;> simp [h0, bne] at htak ⊢
                                                                            simp only [htak, ↓reduceIte] at hevMid hpkMid
                                                                            exact hEdgeTrap (hAeR.trans heC) hwC (symMachRel_ext hRelB heC) hX28PR hS1
                                                                              (by simp [stB, nextIdx, takeBranch, hic, hz]) hEdge1Chk hg1 hevMid hpkMid
                                                                | true =>
                                                                    simp only [hic, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBVal
                                                                    cases hS1 : validateEdgeSlice pC.1 ctx.m ctx.plan fplan ctx.prog (bplan.brIdx + 1) bplan.elseStubIdx et e2 pR.2 with
                                                                    | none => simp [hS1] at hBVal
                                                                    | some n5 =>
                                                                        simp only [hS1, Option.isSome_iff_exists] at hBVal; obtain ⟨n6, hS2⟩ := hBVal
                                                                        cases htak : (cv != 0) with
                                                                        | true =>
                                                                            have ⟨hAe5, hWf5, _⟩ := validateEdgeSlice_ext_wf hSpAlign hStackLo hStackHiSp hStackBoundSp hCodeStackT hMemStackT hMemLenR hwC (symMachRel_ext hRelB heC) hCodeR hLinR hS1
                                                                            simp only [htak, ↓reduceIte] at hevMid hpkMid
                                                                            exact hEdgeTrap (symIn := { regs := pR.2.regs, spills := pR.2.spills, effects := [], flags := pR.2.flags })
                                                                              ((hAeR.trans heC).trans hAe5) hWf5
                                                                              (symMachRel_ext ⟨hRelR.regsLen, hRelR.spillsLen, hRelR.spEq, hRelR.lrNone, hRelR.regRel, hRelR.spillRel, hRelR.flagsRel⟩ (heC.trans hAe5))
                                                                              hX28PR hS2
                                                                              (by simp [stB, nextIdx, takeBranch, hic, htak]) hEdge1Chk hg1 hevMid hpkMid
                                                                        | false =>
                                                                            simp only [htak, Bool.false_eq_true, ↓reduceIte] at hevMid hpkMid
                                                                            exact hEdgeTrap (hAeR.trans heC) hwC (symMachRel_ext hRelB heC) hX28PR hS1
                                                                              (by simp [stB, nextIdx, takeBranch, hic, htak]) hEdge2Chk hg2 hevMid hpkMid

/-- Full function-level trapped soundness by strong induction on `evalV2Core` fuel `maxFuel`. -/
theorem execFunc_sound_trap (ctx : ProgCtx64) :
    ∀ (maxFuel : Nat), CalleeContractTrap64 ctx maxFuel := by
  intro maxFuel
  refine Nat.strongRecOn (motive := fun m => CalleeContractTrap64 ctx m) maxFuel ?_
  intro maxFuel ih callee cf cfp cb0 args cenv initMem fuel st0 stackBudget
    hFuelLt hf hfp hb0 hbp hArgsMask hMemLen hEv hBudgetLe hPeakLe hSpAlign hLrAlign hCodeStack hMemStack
    hCode hLin hPc0 hX0 hArgs hArgsLen
  have hLenF := ctx.hFuncLen
  have hfiLt : callee < ctx.m.functions.length := lt_length_of_getElem?_some hf
  obtain ⟨hPro, hBlocks⟩ := validatePlanFuncsA64Aux_get ctx.hValFuncs (Nat.zero_le _) (by omega) hf hfp
  have hfwC : planFrameWeightA64 ctx.plan callee = cfp.frameBytes := by unfold planFrameWeightA64; simp [hfp]
  have hFbFit : cfp.frameBytes ≤ stackBudget := by rw [hfwC] at hPeakLe; omega
  obtain ⟨bp0, initSp, pSteps, st1, hbp0, rfl, hInitSpAl, hInitSpAdd, hInitSpLo, hRunP, _, hInvP,
    hPc1, hSp1, hCode1, hLin1, hEq1, hX28_1, hLocs1, _, _, _, _, _⟩ :=
    validateFuncPrologue_sound hf hfp hb0 hPro hBlocks hArgsLen hMemLen hSpAlign hBudgetLe hFbFit
      hCodeStack hMemStack hCode hLin hPc0 hX0 hArgs
  let subBudget := stackBudget - cfp.frameBytes
  have hSubLo : st0.sp.toNat - stackBudget ≤ (st0.sp - UInt64.ofNat cfp.frameBytes).toNat - subBudget := by omega
  have hSubHi : (st0.sp - UInt64.ofNat cfp.frameBytes).toNat + cfp.frameBytes ≤ st0.sp.toNat := by omega
  have hCalleeOk : CalleeContract64 ctx (planFrameWeightA64 ctx.plan) subBudget fuel :=
    execFunc_sound ctx (planFrameWeightA64 ctx.plan) subBudget rfl fuel
  have hCalleeTrap : CalleeContractTrap64 ctx fuel := ih fuel hFuelLt
  obtain ⟨bSteps, trapPc, stF, hTAl, hTLo, hTHi, hRunB, hInvB, hTPc, hCCode, hCEq, hTW, hTDec, hTStep⟩ :=
    execBlock_sound_trap (stackBudget := subBudget) hf hfp hPro hBlocks hInitSpAl (by omega)
      (by rw [hInitSpAdd]; exact Nat.le_of_lt st0.sp.toBitVec.isLt)
      (memDisjoint64_sub_right hCodeStack hSubLo hSubHi)
      (memDisjoint64_sub_right hMemStack hSubLo hSubHi)
      (Nat.le_refl _) rfl hCalleeOk hCalleeTrap
      (Nat.le_refl fuel) hb0 hbp0 hbp hArgsMask hEv (by rw [hfwC] at hPeakLe; omega)
      hMemLen hPc1 hSp1 hCode1 hLin1 hX28_1 hLocs1
  have hSpillFit : (cfp.spillSlots + cfp.savedRegs.length + 2) * 8 ≤ cfp.frameBytes :=
    (validateFuncPrologue_extract hPro).2.2.2.2.2.1
  have hSubHiSp : (st0.sp - UInt64.ofNat cfp.frameBytes).toNat + cfp.spillSlots * 8 ≤ st0.sp.toNat := by
    simp only [Nat.add_mul] at hSpillFit; omega
  have hEqBW := memEqOutside2_mono hCEq hSubLo hSubHiSp (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨pSteps + bSteps, trapPc, stF, hTAl, hTLo, hTHi,
    by rw [runStepsUnified_add pSteps bSteps st0 st1 hRunP]; exact hRunB,
    fun k hk s hr => by
      by_cases h1 : k ≤ pSteps
      · exact hInvP k h1 s hr
      · have hsub := runStepsUnified_add pSteps (k - pSteps) st0 st1 hRunP
        rw [show pSteps + (k - pSteps) = k by omega] at hsub; rw [hsub] at hr
        obtain ⟨hc, he⟩ := hInvB (k - pSteps) (by omega) s hr
        exact ⟨hc, memEqOutside2_trans (memEqOutside2_mono he hSubLo hSubHiSp (Nat.le_refl _) (Nat.le_refl _)) hEq1⟩,
    hTPc, hCCode, memEqOutside2_trans hEqBW hEq1, hTW, hTDec, hTStep⟩

/-- **Gate 2 Trapped Soundness Theorem (`validateAArch64V2_sound_trapped`)** on raw AArch64 `.text` bytes. -/
theorem validateAArch64V2_sound_trapped
    {m : ModuleV2} {plan : AArch64Plan} {codeBytes : List UInt8}
    {fi : Nat} {f : FunctionV2} {fplan : AArch64FuncPlan} {b0 : BlockV2}
    {args : List UInt64} {initMem : List UInt8} {fuel : Nat}
    {basePc memBase : UInt64} {st0 : MachineState} {stackBudget : Nat}
    (hVal : validateAArch64V2 m plan codeBytes = true)
    (hf : m.functions[fi]? = some f)
    (hfp : plan.funcs[fi]? = some fplan)
    (hb0 : f.blocks[0]? = some b0)
    (hArgsMask : ∀ (j p : Nat) (v : UInt64) (ty : IntTy),
      b0.params[j]? = some p → args[j]? = some v → f.valueTypes[p]? = some ty → maskVal ty v = v)
    (hEval : evalModuleV2 m fi args initMem fuel = .error .trapped)
    (hBaseAlign : basePc.toNat % 4 = 0)
    (hBaseBound : basePc.toNat + codeBytes.length ≤ 2 ^ 64)
    (hMemAlign : memBase.toNat % 8 = 0)
    (hMemBound : memBase.toNat + m.memSize ≤ 2 ^ 64)
    (hCodeMem : MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length)
      memBase.toNat (memBase.toNat + m.memSize))
    (hCode : CodeLoaded st0.mem basePc codeBytes)
    (hLin : LinearMemLoaded st0.mem memBase initMem)
    (hPc0 : st0.pc = basePc + UInt64.ofNat (fplan.entryIdx * 4))
    (hSpAlign : st0.sp.toNat % 16 = 0)
    (hLrAlign : (readRegZr st0 regLr).toNat % 4 = 0)
    (hBudgetLe : stackBudget ≤ st0.sp.toNat)
    (hBudgetPeak : evalFuncV2Peak (planFrameWeightA64 plan) m fi args initMem fuel ≤ stackBudget)
    (hCodeStack : MemDisjoint64 basePc.toNat (basePc.toNat + codeBytes.length)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hMemStack : MemDisjoint64 memBase.toNat (memBase.toNat + m.memSize)
      (st0.sp.toNat - stackBudget) st0.sp.toNat)
    (hX0 : m.memSize > 0 → readRegZr st0 regX0 = memBase)
    (hArgs : ∀ (k : Nat) (v : UInt64), args[k]? = some v →
      readRegZr st0 ((if m.memSize > 0 then regX1 else regX0) + k) = v) :
    ∃ (steps : Nat) (trapPc : UInt64) (stFinal : MachineState),
      trapPc.toNat % 4 = 0 ∧
      basePc.toNat ≤ trapPc.toNat ∧
      trapPc.toNat + 4 ≤ basePc.toNat + codeBytes.length ∧
      (∀ stepFuel, steps ≤ stepFuel → runUntilPcUnified trapPc stepFuel st0 = .ok stFinal) ∧
      stFinal.pc = trapPc ∧
      CodeLoaded stFinal.mem basePc codeBytes ∧
      MemEqOutside2 stFinal.mem st0.mem
        (st0.sp.toNat - stackBudget) st0.sp.toNat
        memBase.toNat (memBase.toNat + m.memSize) ∧
      readWordLE stFinal.mem trapPc = some 0x14000000 ∧
      decodeA64Word 0x14000000 = some (.b 0) ∧
      stepUnified stFinal = .ok { stFinal with steps := stFinal.steps + 1 } := by
  unfold validateAArch64V2 at hVal
  split at hVal; · cases hVal
  rename_i hvm
  have hValMod : validateModuleV2 m = true := by cases h' : validateModuleV2 m <;> simp [h'] at hvm ⊢
  split at hVal; · cases hVal
  rename_i hfl
  have hFuncLen : plan.funcs.length = m.functions.length := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Classical.not_not, Nat.not_le] at hfl
    exact hfl.1
  have hFuncsLt : m.functions.length < noSym := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Classical.not_not, Nat.not_le] at hfl
    exact hfl.2
  split at hVal; · cases hVal
  rename_i hcl
  cases hdec : decodeA64Bytes codeBytes with
  | none => simp [hdec] at hVal
  | some prog =>
      simp only [hdec] at hVal
      let ctx : ProgCtx64 := ⟨m, plan, codeBytes, prog, basePc, memBase, hValMod, hFuncLen, hFuncsLt,
        Nat.le_of_not_lt hcl, hdec, hVal, hBaseAlign, hBaseBound, hMemAlign, hMemBound, hCodeMem⟩
      unfold evalModuleV2 at hEval
      simp only [hValMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hf] at hEval
      split at hEval; · cases hEval
      split at hEval; · cases hEval
      rename_i hMemNe
      have hMemLen : initMem.length = m.memSize := by
        cases h' : (initMem.length == m.memSize)
        · exfalso; exact hMemNe (by simp [bne, h'])
        · exact beq_iff_eq.mp h'
      unfold evalFuncV2 at hEval; simp only [hf, hb0] at hEval
      cases hbp : bindParams f.valueTypes.length f.valueTypes b0.params args with
      | error er =>
          have := bindParams_error_eq _ _ _ _ _ hbp; subst this
          cases fuel <;> simp [hbp] at hEval
      | ok env0 =>
          simp only [hbp] at hEval
          cases fuel with
          | zero => simp at hEval
          | succ fuel' =>
              cases hc : evalV2Core m fuel' initMem (.block fi 0 env0) with
              | ok _ => simp [hc] at hEval
              | error er =>
                  have heq : er = EvalErrorV2.trapped := by
                    simp only [hc, Except.error.injEq] at hEval; exact hEval
                  subst heq
                  unfold evalFuncV2Peak at hBudgetPeak; simp only [hf, hb0, hbp] at hBudgetPeak
                  have hArgsLen : args.length = b0.params.length := by
                    unfold bindParams at hbp; split at hbp; · cases hbp
                    rename_i hp; cases h : (b0.params.length != args.length) <;> simp [h] at hp
                    exact (beq_iff_eq.mp (by simpa [bne] using h)).symm
                  obtain ⟨steps, trapPc, stEnd, hTAl, hTLo, hTHi, hRun, hInv, hTPc, hCodeE, _, hEndWord, _, _⟩ :=
                    execFunc_sound_trap ctx (fuel' + 1) (Nat.lt_succ_self fuel') hf hfp hb0 hbp hArgsMask hMemLen
                      hc hBudgetLe hBudgetPeak hSpAlign hLrAlign hCodeStack hMemStack hCode hLin hPc0 hX0 hArgs hArgsLen
                  have hInv0 : CodeLoaded st0.mem basePc codeBytes ∧
                      MemEqOutside2 st0.mem st0.mem (st0.sp.toNat - stackBudget) st0.sp.toNat
                        memBase.toNat (memBase.toNat + m.memSize) := ⟨hCode, memEqOutside2_refl _ _ _ _ _⟩
                  obtain ⟨k, stF, hk, hRunU, hPcF, hCodeF, hEqF⟩ :=
                    runStepsUnified_exists_runUntilPc_inv trapPc
                      (fun s => CodeLoaded s.mem basePc codeBytes ∧
                        MemEqOutside2 s.mem st0.mem (st0.sp.toNat - stackBudget) st0.sp.toNat
                          memBase.toNat (memBase.toNat + m.memSize))
                      hRun hTPc hInv0 (fun j hj s1 s2 hr1 hs1 => hInv (j + 1) (by omega) s2 (by rw [runStepsUnified_add j 1 st0 s1 hr1]; simp [runStepsUnified, hs1]))
                  have hreadF : readWordLE stF.mem trapPc = some 0x14000000 := by
                    have hbyte : ∀ j < 4, stF.mem (trapPc + UInt64.ofNat j) = stEnd.mem (trapPc + UInt64.ofNat j) := by
                      intro j hj
                      have hi : (trapPc.toNat - basePc.toNat) + j < codeBytes.length := by
                        change basePc.toNat ≤ trapPc.toNat at hTLo
                        change trapPc.toNat + 4 ≤ basePc.toNat + codeBytes.length at hTHi
                        omega
                      have haddrEq : trapPc + UInt64.ofNat j = basePc + UInt64.ofNat ((trapPc.toNat - basePc.toNat) + j) :=
                        AArch64V2Lowering.u64_eq_of_toNat_eq (by
                          change basePc.toNat ≤ trapPc.toNat at hTLo
                          change trapPc.toNat + 4 ≤ basePc.toNat + codeBytes.length at hTHi
                          rw [u64_add_ofNat_toNat (by omega), u64_add_ofNat_toNat (by omega)]; omega)
                      rw [haddrEq, hCodeF _ hi, hCodeE _ hi]
                    have h0 := hbyte 0 (by omega)
                    have h1 := hbyte 1 (by omega)
                    have h2 := hbyte 2 (by omega)
                    have h3 := hbyte 3 (by omega)
                    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h0
                    rw [show UInt64.ofNat 1 = 1 from rfl] at h1
                    rw [show UInt64.ofNat 2 = 2 from rfl] at h2
                    rw [show UInt64.ofNat 3 = 3 from rfl] at h3
                    rw [← hEndWord]; unfold readWordLE; simp only [hTAl, beq_self_eq_true, ↓reduceIte, h0, h1, h2, h3]
                  have hstepF : stepUnified stF = .ok { stF with steps := stF.steps + 1 } := by
                    unfold stepUnified; rw [hPcF, hreadF]; dsimp only
                    have hb0Dec : decodeA64Word 0x14000000 = some (.b 0) := by decide
                    rw [hb0Dec]; unfold stepInstr
                    simp [hPcF, hTAl, sext26]
                  exact ⟨k, trapPc, stF, hTAl, hTLo, hTHi, hRunU, hPcF, hCodeF, hEqF, hreadF, by decide, hstepF⟩

end Magnetite.Proofs.AArch64V2Validator
