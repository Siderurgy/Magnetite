import Magnetite.MiniIRv2.Spec
import Magnetite.WasmV2.Syntax
import Magnetite.WasmV2.Binary
import Magnetite.WasmV2.Validate
import Magnetite.WasmV2.Semantics
import Magnetite.WasmV2.ValidatorSpec

/-!
# Soundness of the WebAssembly Core 1.0 v2 Gate 2 Translation Validator

Proves on the raw `.wasm` byte vector endpoint (`decodeWasmV2Module wasmBytes = some wasmMod`):
1. `validateWasmV2_valid_module`: any accepted `.wasm` binary decodes cleanly and passes
   `WasmV2.Validate.validateModule`.
2. `validateWasmV2_sound`: any returning execution
   `evalModuleV2 opt opt.entryFunc args initMem irFuel = .ok (retVal, finalMem)` is matched by
   instantiating `wasmMod` in `emptyEnv` and invoking `"main"` with `effects = []`, matching
   the return value and linear memory bytes byte-for-byte.
3. `validateWasmV2_sound_trapped`: any trapping execution
   `evalModuleV2 opt opt.entryFunc args initMem irFuel = .error .trapped` is matched by
   invoking `"main"` yielding `.trap .unreachable`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero custom axioms.
-/

namespace Magnetite.Proofs.WasmV2Validator

open Magnetite.MiniIRv2
open Magnetite.WasmV2
open Magnetite.WasmV2.Binary
open Magnetite.WasmV2.Validate
open Magnetite.WasmV2.Semantics
open Magnetite.WasmV2.ValidatorSpec

/-! ## Public Helper Definitions -/

/-- Pad `MiniIR v2` linear memory with zero bytes to the exact Wasm 64 KiB page boundary.
    Returns `[]` when `memSize = 0` (no memory section). -/
def padMem (memSize : Nat) (mem : List UInt8) : List UInt8 :=
  if memSize == 0 then []
  else mem ++ List.replicate (wasmMemPages memSize * wasmPageSize - memSize) 0

/-- Encode a `MiniIR v2` scalar value into its WebAssembly Core 1.0 carrier value. -/
def encodeWasmVal (ty : IntTy) (v : UInt64) : WasmVal :=
  if ty.is64 then .i64 v else .i32 v.toUInt32

/-- Encode `MiniIR v2` entry function arguments into typed WebAssembly values. -/
def encodeWasmArgs (f : FunctionV2) (args : List UInt64) : List WasmVal :=
  match f.blocks[0]? with
  | none => []
  | some b0 =>
      (b0.params.zip args).map (fun (pid, v) =>
        match f.valueTypes[pid]? with
        | some ty => encodeWasmVal ty v
        | none => .i32 v.toUInt32)

/-! ## Section 1: Pure Bit-Vector, Integer, Cast, and Linear Memory Lemmas -/

private theorem u32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u32_ext_lsb {a b : UInt32}
    (h : ∀ i, i < 32 → a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq h)

private theorem u64_ext_lsb {a b : UInt64}
    (h : ∀ i, i < 64 → a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq h)

private theorem wasmMemPages_bounds {memSize : Nat} (hpos : 0 < memSize)
    (hmem : memSize ≤ 4294967296) :
    memSize ≤ wasmMemPages memSize * wasmPageSize ∧ wasmMemPages memSize ≤ maxWasmPages := by
  unfold wasmMemPages wasmPageSize maxWasmPages
  have hne : (memSize == 0) = false := by simp [beq_eq_false_iff_ne]; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  constructor <;> omega

private theorem wasmVal_ty_encodeWasmVal (ty : IntTy) (v : UInt64) :
    (encodeWasmVal ty v).ty = wasmValType ty := by
  unfold encodeWasmVal wasmValType WasmVal.ty
  cases ty.is64 <;> rfl

private theorem maskVal_idemp (ty : IntTy) (v : UInt64) :
    maskVal ty (maskVal ty v) = maskVal ty v := by
  unfold maskVal
  cases ty <;> apply u64_ext_lsb <;> intro i _ <;>
    simp [UInt64.toBitVec_and, BitVec.getLsbD_and]

private theorem maskVal_and_eq (ty : IntTy) (a b : UInt64) :
    maskVal ty (maskVal ty a &&& maskVal ty b) = maskVal ty a &&& maskVal ty b := by
  apply u64_ext_lsb; intro i hi
  simp only [maskVal, UInt64.toBitVec_and, BitVec.getLsbD_and]
  cases ty.mask.toBitVec.getLsbD i <;> simp

private theorem maskVal_or_eq (ty : IntTy) (a b : UInt64) :
    maskVal ty (maskVal ty a ||| maskVal ty b) = maskVal ty a ||| maskVal ty b := by
  apply u64_ext_lsb; intro i hi
  simp only [maskVal, UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases ty.mask.toBitVec.getLsbD i <;> simp

private theorem maskVal_xor_eq (ty : IntTy) (a b : UInt64) :
    maskVal ty (maskVal ty a ^^^ maskVal ty b) = maskVal ty a ^^^ maskVal ty b := by
  apply u64_ext_lsb; intro i hi
  simp only [maskVal, UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases ty.mask.toBitVec.getLsbD i <;> simp

private theorem evalBinOpV2_masked (op : BinOpV2) (opTy : IntTy) (a b : UInt64) :
    maskVal (op.resultTy opTy) (evalBinOpV2 op opTy a b) = evalBinOpV2 op opTy a b := by
  cases op
  · simp [BinOpV2.resultTy, BinOpV2.isComparison, evalBinOpV2, maskVal_idemp]
  · simp [BinOpV2.resultTy, BinOpV2.isComparison, evalBinOpV2, maskVal_idemp]
  · simp [BinOpV2.resultTy, BinOpV2.isComparison, evalBinOpV2, maskVal_and_eq]
  · simp [BinOpV2.resultTy, BinOpV2.isComparison, evalBinOpV2, maskVal_or_eq]
  · simp [BinOpV2.resultTy, BinOpV2.isComparison, evalBinOpV2, maskVal_xor_eq]
  · simp [BinOpV2.resultTy, BinOpV2.isComparison, evalBinOpV2, maskVal_idemp]
  · simp [BinOpV2.resultTy, BinOpV2.isComparison, evalBinOpV2, maskVal_idemp]
  · simp only [BinOpV2.resultTy, BinOpV2.isComparison, Bool.false_eq_true, ↓reduceIte, evalBinOpV2,
      shrSVal]
    split
    · exact maskVal_idemp opTy _
    · split <;> exact maskVal_idemp opTy _
  all_goals
    simp only [BinOpV2.resultTy, BinOpV2.isComparison, ↓reduceIte, evalBinOpV2]
    split <;> rfl

private theorem evalCastV2_masked (op : CastOp) (srcTy dstTy : IntTy) (v : UInt64) :
    maskVal dstTy (evalCastV2 op srcTy dstTy v) = evalCastV2 op srcTy dstTy v := by
  cases op <;> unfold evalCastV2 <;> exact maskVal_idemp dstTy _

private theorem load_masked (width : MemWidth) (signed : Bool) (dstTy : IntTy) (raw : UInt64) :
    maskVal dstTy (if signed then maskVal dstTy (sextToU64 width.asIntTy raw) else maskVal dstTy raw) =
      (if signed then maskVal dstTy (sextToU64 width.asIntTy raw) else maskVal dstTy raw) := by
  cases signed <;> simp [maskVal_idemp]

private theorem u64_allOnes_mask_bit (n : Nat) (i : Nat) (hi : i < 64) :
    ((BitVec.allOnes n).setWidth 64).getLsbD i = decide (i < n) := by
  rw [BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_allOnes]

private theorem maskVal_bit_lt (ty : IntTy) (v : UInt64) (i : Nat) (hi : i < 64) :
    (maskVal ty v).toBitVec.getLsbD i = (v.toBitVec.getLsbD i && decide (i < ty.bitWidth)) := by
  unfold maskVal
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
  congr 1
  cases ty
  · change ((BitVec.allOnes 8).setWidth 64).getLsbD i = decide (i < 8)
    exact u64_allOnes_mask_bit 8 i hi
  · change ((BitVec.allOnes 8).setWidth 64).getLsbD i = decide (i < 8)
    exact u64_allOnes_mask_bit 8 i hi
  · change ((BitVec.allOnes 16).setWidth 64).getLsbD i = decide (i < 16)
    exact u64_allOnes_mask_bit 16 i hi
  · change ((BitVec.allOnes 16).setWidth 64).getLsbD i = decide (i < 16)
    exact u64_allOnes_mask_bit 16 i hi
  · change ((BitVec.allOnes 32).setWidth 64).getLsbD i = decide (i < 32)
    exact u64_allOnes_mask_bit 32 i hi
  · change ((BitVec.allOnes 32).setWidth 64).getLsbD i = decide (i < 32)
    exact u64_allOnes_mask_bit 32 i hi
  · change ((BitVec.allOnes 64).setWidth 64).getLsbD i = decide (i < 64)
    exact u64_allOnes_mask_bit 64 i hi
  · change ((BitVec.allOnes 64).setWidth 64).getLsbD i = decide (i < 64)
    exact u64_allOnes_mask_bit 64 i hi

private theorem maskVal_toNat_lt {ty : IntTy} (v : UInt64) :
    (maskVal ty v).toNat < 2 ^ ty.bitWidth := by
  cases ty <;> simp only [maskVal, IntTy.mask, IntTy.bitWidth, UInt64.toNat_and]
  · change v.toNat &&& (2 ^ 8 - 1) < 2 ^ 8
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  · change v.toNat &&& (2 ^ 8 - 1) < 2 ^ 8
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  · change v.toNat &&& (2 ^ 16 - 1) < 2 ^ 16
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  · change v.toNat &&& (2 ^ 16 - 1) < 2 ^ 16
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  · change v.toNat &&& (2 ^ 32 - 1) < 2 ^ 32
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  · change v.toNat &&& (2 ^ 32 - 1) < 2 ^ 32
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  · change v.toNat &&& (2 ^ 64 - 1) < 2 ^ 64
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  · change v.toNat &&& (2 ^ 64 - 1) < 2 ^ 64
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)

private theorem toUInt32_toUInt64_of_masked32 {ty : IntTy} (h32 : ty.is64 = false) {v : UInt64}
    (hv : maskVal ty v = v) : v.toUInt32.toUInt64 = v := by
  have hlt : v.toNat < 2 ^ ty.bitWidth := hv ▸ maskVal_toNat_lt v
  have hw : ty.bitWidth ≤ 32 := by cases ty <;> simp [IntTy.is64] at h32 <;> decide
  have hlt32 : v.toNat < 4294967296 :=
    Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hw)
  apply u64_eq_of_toNat
  simp only [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
  exact Nat.mod_eq_of_lt hlt32

private theorem toUInt32_mask_eq {ty : IntTy} (_h32 : ty.is64 = false) (v : UInt64) :
    v.toUInt32 &&& ty.mask.toUInt32 = (maskVal ty v).toUInt32 := by
  apply u32_ext_lsb; intro i hi
  simp only [maskVal, UInt32.toBitVec_and, UInt64.toBitVec_toUInt32, UInt64.toBitVec_and,
    BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]

private theorem toUInt64_and_mask_eq {ty : IntTy} (h32 : ty.is64 = false) (x : UInt32) :
    (x &&& ty.mask.toUInt32).toUInt64 = maskVal ty x.toUInt64 := by
  apply u64_ext_lsb; intro i hi
  rw [UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth, maskVal_bit_lt ty x.toUInt64 i hi,
    UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  rw [decide_eq_true hi, Bool.true_and, Bool.true_and]
  by_cases h32i : i < 32
  · rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
    congr 1
    have h32m : ∀ n, ((BitVec.allOnes n).setWidth 32).getLsbD i = decide (i < n) := by
      intro n; rw [BitVec.getLsbD_setWidth, decide_eq_true h32i, Bool.true_and, BitVec.getLsbD_allOnes]
    cases ty <;> simp [IntTy.is64] at h32
    · exact h32m 8
    · exact h32m 8
    · exact h32m 16
    · exact h32m 16
    · exact h32m 32
    · exact h32m 32
  · rw [BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ i),
      BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ i), Bool.false_and]

private theorem u64_pow2_getLsbD (k i : Nat) (hk : k < 64) :
    (BitVec.twoPow 64 k).getLsbD i = decide (i = k) := by
  rw [BitVec.getLsbD_twoPow, decide_eq_true hk, Bool.true_and]
  apply Bool.eq_iff_iff.mpr; simp [eq_comm]

private theorem u64_signBit_getLsbD (ty : IntTy) (i : Nat) (_hi : i < 64) :
    ty.signBit.toBitVec.getLsbD i = decide (i = ty.bitWidth - 1) := by
  cases ty
  · change (BitVec.twoPow 64 7).getLsbD i = decide (i = 7); exact u64_pow2_getLsbD 7 i (by decide)
  · change (BitVec.twoPow 64 7).getLsbD i = decide (i = 7); exact u64_pow2_getLsbD 7 i (by decide)
  · change (BitVec.twoPow 64 15).getLsbD i = decide (i = 15); exact u64_pow2_getLsbD 15 i (by decide)
  · change (BitVec.twoPow 64 15).getLsbD i = decide (i = 15); exact u64_pow2_getLsbD 15 i (by decide)
  · change (BitVec.twoPow 64 31).getLsbD i = decide (i = 31); exact u64_pow2_getLsbD 31 i (by decide)
  · change (BitVec.twoPow 64 31).getLsbD i = decide (i = 31); exact u64_pow2_getLsbD 31 i (by decide)
  · change (BitVec.twoPow 64 63).getLsbD i = decide (i = 63); exact u64_pow2_getLsbD 63 i (by decide)
  · change (BitVec.twoPow 64 63).getLsbD i = decide (i = 63); exact u64_pow2_getLsbD 63 i (by decide)

private theorem u64_and_signBit_bne_zero (ty : IntTy) (v : UInt64) :
    ((v &&& ty.mask) &&& ty.signBit != 0) = v.toBitVec.getLsbD (ty.bitWidth - 1) := by
  have hwpos : 0 < ty.bitWidth := by cases ty <;> decide
  have hw64 : ty.bitWidth - 1 < 64 := by cases ty <;> decide
  have h1 : (((v &&& ty.mask) &&& ty.signBit) == 0) = !v.toBitVec.getLsbD (ty.bitWidth - 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      have hb := congrArg (fun x => x.toBitVec.getLsbD (ty.bitWidth - 1)) h
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, u64_signBit_getLsbD ty _ hw64,
        decide_true, Bool.and_true, UInt64.toBitVec_zero, BitVec.getLsbD_zero] at hb
      have hm := maskVal_bit_lt ty v (ty.bitWidth - 1) hw64
      unfold maskVal at hm; rw [UInt64.toBitVec_and, BitVec.getLsbD_and] at hm
      rw [hm, decide_eq_true (by omega), Bool.and_true] at hb
      simp [hb]
    · intro h
      apply u64_ext_lsb; intro i hi
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, u64_signBit_getLsbD ty i hi,
        UInt64.toBitVec_zero, BitVec.getLsbD_zero]
      by_cases heq : i = ty.bitWidth - 1
      · subst heq
        have hv : v.toBitVec.getLsbD (ty.bitWidth - 1) = false := by simpa using h
        simp [hv]
      · simp [heq]
  simp [bne, h1]

private theorem sextToU64_bit (ty : IntTy) (v : UInt64) (i : Nat) (hi : i < 64) :
    (sextToU64 ty v).toBitVec.getLsbD i =
      if i < ty.bitWidth then v.toBitVec.getLsbD i else v.toBitVec.getLsbD (ty.bitWidth - 1) := by
  unfold sextToU64
  dsimp only
  rw [u64_and_signBit_bne_zero]
  have hm : ∀ k, k < 64 → (v &&& ty.mask).toBitVec.getLsbD k =
      (v.toBitVec.getLsbD k && decide (k < ty.bitWidth)) := fun k hk => maskVal_bit_lt ty v k hk
  have hnotm : (~~~ty.mask).toBitVec.getLsbD i = !decide (i < ty.bitWidth) := by
    rw [UInt64.toBitVec_not, BitVec.getLsbD_not]
    simp only [hi, decide_true, Bool.true_and]
    have h1 := maskVal_bit_lt ty 0xFFFFFFFFFFFFFFFF i hi
    unfold maskVal at h1
    have hones : (0xFFFFFFFFFFFFFFFF : UInt64) &&& ty.mask = ty.mask := by
      apply u64_ext_lsb; intro k hk
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
      have hall : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k = true := by
        change (BitVec.allOnes 64).getLsbD k = true; rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hk
      rw [hall, Bool.true_and]
    rw [hones] at h1
    have h2 : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD i = true := by
      change (BitVec.allOnes 64).getLsbD i = true; rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hi
    rw [h2, Bool.true_and] at h1
    rw [h1]
  by_cases hs : v.toBitVec.getLsbD (ty.bitWidth - 1) = true
  · simp only [hs, ↓reduceIte, UInt64.toBitVec_or, BitVec.getLsbD_or, hm i hi, hnotm]
    by_cases hlt : i < ty.bitWidth <;> simp [hlt]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, hm i hi]
    by_cases hlt : i < ty.bitWidth <;> simp [hlt]

private theorem u32_and_signBit_bne_zero (v : UInt32) :
    (v &&& 0x80000000 != 0) = v.toBitVec.getLsbD 31 := by
  have hpow : ∀ i, (0x80000000 : UInt32).toBitVec.getLsbD i = decide (i = 31) := by
    intro i
    change (BitVec.twoPow 32 31).getLsbD i = decide (i = 31)
    rw [BitVec.getLsbD_twoPow, decide_eq_true (by decide : 31 < 32), Bool.true_and]
    apply Bool.eq_iff_iff.mpr; simp [eq_comm]
  have h1 : ((v &&& 0x80000000) == 0) = !v.toBitVec.getLsbD 31 := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    constructor
    · intro h
      have hb : (v &&& 0x80000000).toBitVec.getLsbD 31 = (0 : UInt32).toBitVec.getLsbD 31 :=
        congrArg (fun x : UInt32 => x.toBitVec.getLsbD 31) h
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, hpow 31, decide_eq_true rfl, Bool.and_true,
        UInt32.toBitVec_zero, BitVec.getLsbD_zero] at hb
      rw [hb]; rfl
    · intro h
      apply u32_ext_lsb; intro i _
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, hpow i,
        UInt32.toBitVec_zero, BitVec.getLsbD_zero]
      by_cases h31 : i = 31
      · subst h31
        have hv : v.toBitVec.getLsbD 31 = false := by cases hb : v.toBitVec.getLsbD 31 <;> simp_all
        rw [hv, Bool.false_and]
      · rw [decide_eq_false h31, Bool.and_false]
  simp [bne, h1]

private theorem u32_shl_getLsbD (a b : UInt32) (i : Nat) (hi : i < 32) :
    (a <<< b).toBitVec.getLsbD i =
      (decide (b.toNat % 32 ≤ i) && a.toBitVec.getLsbD (i - b.toNat % 32)) := by
  have hsh : (a <<< b).toBitVec = a.toBitVec <<< (b.toNat % 32) := by
    rw [UInt32.toBitVec_shiftLeft]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_umod]
  rw [hsh, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
  by_cases hlt : i < b.toNat % 32
  · simp [hlt, show ¬(b.toNat % 32 ≤ i) by omega]
  · simp [hlt, show b.toNat % 32 ≤ i by omega]

private theorem u32_shr_getLsbD (a b : UInt32) (i : Nat) :
    (a >>> b).toBitVec.getLsbD i = a.toBitVec.getLsbD (b.toNat % 32 + i) := by
  have hsh : (a >>> b).toBitVec = a.toBitVec >>> (b.toNat % 32) := by
    rw [UInt32.toBitVec_shiftRight]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_umod]
  rw [hsh, BitVec.getLsbD_ushiftRight]

private theorem u64_shl_getLsbD (a b : UInt64) (i : Nat) (hi : i < 64) :
    (a <<< b).toBitVec.getLsbD i =
      (decide (b.toNat % 64 ≤ i) && a.toBitVec.getLsbD (i - b.toNat % 64)) := by
  have hsh : (a <<< b).toBitVec = a.toBitVec <<< (b.toNat % 64) := by
    rw [UInt64.toBitVec_shiftLeft]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_umod]
  rw [hsh, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
  by_cases hlt : i < b.toNat % 64
  · simp [hlt, show ¬(b.toNat % 64 ≤ i) by omega]
  · simp [hlt, show b.toNat % 64 ≤ i by omega]

private theorem u64_shr_getLsbD (a b : UInt64) (i : Nat) :
    (a >>> b).toBitVec.getLsbD i = a.toBitVec.getLsbD (b.toNat % 64 + i) := by
  have hsh : (a >>> b).toBitVec = a.toBitVec >>> (b.toNat % 64) := by
    rw [UInt64.toBitVec_shiftRight]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_umod]
  rw [hsh, BitVec.getLsbD_ushiftRight]

private theorem i32ShrSVal_bit (a b : UInt32) (i : Nat) (hi : i < 32) :
    (i32ShrSVal a b).toBitVec.getLsbD i =
      let sh := (b &&& 31).toNat
      if i + sh < 32 then a.toBitVec.getLsbD (i + sh) else a.toBitVec.getLsbD 31 := by
  unfold i32ShrSVal
  dsimp only
  have hshlt : (b &&& 31).toNat < 32 := by
    rw [UInt32.toNat_and]; change b.toNat &&& (2 ^ 5 - 1) < 2 ^ 5
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  by_cases h0 : (b &&& 31 == 0) = true
  · have hsh0 : (b &&& 31).toNat = 0 := congrArg UInt32.toNat (beq_iff_eq.mp h0)
    simp [h0, hsh0, hi]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, u32_and_signBit_bne_zero]
    have hshift_mod : (b &&& 31).toNat % 32 = (b &&& 31).toNat := Nat.mod_eq_of_lt hshlt
    have hfill_sub : (32 - (b &&& 31)).toNat = 32 - (b &&& 31).toNat :=
      UInt32.toNat_sub_of_le 32 (b &&& 31) (Nat.le_of_lt hshlt)
    have hfill_mod : (32 - (b &&& 31)).toNat % 32 = 32 - (b &&& 31).toNat := by
      have hpos : 0 < (b &&& 31).toNat := Nat.pos_of_ne_zero (fun h => h0 (beq_iff_eq.mpr (u32_eq_of_toNat h)))
      rw [hfill_sub, Nat.mod_eq_of_lt (by omega)]
    by_cases hs : a.toBitVec.getLsbD 31 = true
    · simp only [hs, ↓reduceIte, UInt32.toBitVec_or, BitVec.getLsbD_or,
        u32_shr_getLsbD, u32_shl_getLsbD _ _ i hi, hshift_mod, hfill_mod]
      have hones : ∀ k, k < 32 → (0xFFFFFFFF : UInt32).toBitVec.getLsbD k = true := by
        intro k hk; change (BitVec.allOnes 32).getLsbD k = true; rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hk
      by_cases hlt : i + (b &&& 31).toNat < 32
      · simp only [hlt, ↓reduceIte, show (b &&& 31).toNat + i = i + (b &&& 31).toNat by omega,
          show ¬(32 - (b &&& 31).toNat ≤ i) by omega, decide_false, Bool.false_and, Bool.or_false]
      · simp only [hlt, ↓reduceIte, show 32 - (b &&& 31).toNat ≤ i by omega, decide_true,
          Bool.true_and, hones (i - (32 - (b &&& 31).toNat)) (by omega), Bool.or_true]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, u32_shr_getLsbD, hshift_mod]
      by_cases hlt : i + (b &&& 31).toNat < 32
      · simp only [hlt, ↓reduceIte, show (b &&& 31).toNat + i = i + (b &&& 31).toNat by omega]
      · simp only [hlt, ↓reduceIte]
        exact BitVec.getLsbD_of_ge _ _ (by omega)

private theorem i64ShrSVal_bit (a b : UInt64) (i : Nat) (hi : i < 64) :
    (i64ShrSVal a b).toBitVec.getLsbD i =
      let sh := (b &&& 63).toNat
      if i + sh < 64 then a.toBitVec.getLsbD (i + sh) else a.toBitVec.getLsbD 63 := by
  unfold i64ShrSVal
  dsimp only
  have hshlt : (b &&& 63).toNat < 64 := by
    rw [UInt64.toNat_and]; change b.toNat &&& (2 ^ 6 - 1) < 2 ^ 6
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hmsb : (a &&& 0x8000000000000000 != 0) = a.toBitVec.getLsbD 63 := by
    have := u64_and_signBit_bne_zero .u64 a
    unfold IntTy.mask IntTy.signBit IntTy.bitWidth at this
    have hm : a &&& 0xFFFFFFFFFFFFFFFF = a := by
      apply u64_ext_lsb; intro k hk
      rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
      have hall : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k = true := by
        change (BitVec.allOnes 64).getLsbD k = true; rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hk
      rw [hall, Bool.and_true]
    rw [hm] at this; exact this
  by_cases h0 : (b &&& 63 == 0) = true
  · have hsh0 : (b &&& 63).toNat = 0 := congrArg UInt64.toNat (beq_iff_eq.mp h0)
    simp [h0, hsh0, hi]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, hmsb]
    have hshift_mod : (b &&& 63).toNat % 64 = (b &&& 63).toNat := Nat.mod_eq_of_lt hshlt
    have hfill_mod : (64 - (b &&& 63)).toNat % 64 = 64 - (b &&& 63).toNat := by
      have hpos : 0 < (b &&& 63).toNat := Nat.pos_of_ne_zero (fun h => h0 (beq_iff_eq.mpr (u64_eq_of_toNat h)))
      have : (64 - (b &&& 63)).toNat = 64 - (b &&& 63).toNat :=
        UInt64.toNat_sub_of_le 64 (b &&& 63) (Nat.le_of_lt hshlt)
      rw [this, Nat.mod_eq_of_lt (by omega)]
    by_cases hs : a.toBitVec.getLsbD 63 = true
    · simp only [hs, ↓reduceIte, UInt64.toBitVec_or, BitVec.getLsbD_or,
        u64_shr_getLsbD, u64_shl_getLsbD _ _ i hi, hshift_mod, hfill_mod]
      have hones : ∀ k, k < 64 → (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k = true := by
        intro k hk; change (BitVec.allOnes 64).getLsbD k = true; rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hk
      by_cases hlt : i + (b &&& 63).toNat < 64
      · simp only [hlt, ↓reduceIte, show (b &&& 63).toNat + i = i + (b &&& 63).toNat by omega,
          show ¬(64 - (b &&& 63).toNat ≤ i) by omega, decide_false, Bool.false_and, Bool.or_false]
      · simp only [hlt, ↓reduceIte, show 64 - (b &&& 63).toNat ≤ i by omega, decide_true,
          Bool.true_and, hones (i - (64 - (b &&& 63).toNat)) (by omega), Bool.or_true]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, u64_shr_getLsbD, hshift_mod]
      by_cases hlt : i + (b &&& 63).toNat < 64
      · simp only [hlt, ↓reduceIte, show (b &&& 63).toNat + i = i + (b &&& 63).toNat by omega]
      · simp only [hlt, ↓reduceIte]
        exact BitVec.getLsbD_of_ge _ _ (by omega)

private theorem shrSVal_bit (ty : IntTy) (a b : UInt64) (i : Nat) (hi : i < 64) :
    (shrSVal ty a b).toBitVec.getLsbD i =
      let sh := (b.toUInt32 &&& ty.shiftMask).toNat
      if i < ty.bitWidth then
        if i + sh < ty.bitWidth then a.toBitVec.getLsbD (i + sh)
        else a.toBitVec.getLsbD (ty.bitWidth - 1)
      else false := by
  unfold shrSVal
  dsimp only
  have hshlt : (b.toUInt32 &&& ty.shiftMask).toNat < ty.bitWidth := by
    cases ty
    · rw [UInt32.toNat_and]; change _ &&& (2 ^ 3 - 1) < 2 ^ 3; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    · rw [UInt32.toNat_and]; change _ &&& (2 ^ 3 - 1) < 2 ^ 3; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    · rw [UInt32.toNat_and]; change _ &&& (2 ^ 4 - 1) < 2 ^ 4; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    · rw [UInt32.toNat_and]; change _ &&& (2 ^ 4 - 1) < 2 ^ 4; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    · rw [UInt32.toNat_and]; change _ &&& (2 ^ 5 - 1) < 2 ^ 5; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    · rw [UInt32.toNat_and]; change _ &&& (2 ^ 5 - 1) < 2 ^ 5; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    · rw [UInt32.toNat_and]; change _ &&& (2 ^ 6 - 1) < 2 ^ 6; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    · rw [UInt32.toNat_and]; change _ &&& (2 ^ 6 - 1) < 2 ^ 6; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hw64 : ty.bitWidth ≤ 64 := by cases ty <;> decide
  have hsh64 : (b.toUInt32 &&& ty.shiftMask).toUInt64.toNat = (b.toUInt32 &&& ty.shiftMask).toNat :=
    UInt32.toNat_toUInt64 _
  have hshmod : (b.toUInt32 &&& ty.shiftMask).toNat % 64 = (b.toUInt32 &&& ty.shiftMask).toNat :=
    Nat.mod_eq_of_lt (by omega)
  have hmsb : (sextToU64 ty a &&& 0x8000000000000000 != 0) = a.toBitVec.getLsbD (ty.bitWidth - 1) := by
    have h0 := u64_and_signBit_bne_zero .u64 (sextToU64 ty a)
    have hm : sextToU64 ty a &&& IntTy.u64.mask = sextToU64 ty a := by
      apply u64_ext_lsb; intro k hk
      rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
      have hall : IntTy.u64.mask.toBitVec.getLsbD k = true := by
        change (BitVec.allOnes 64).getLsbD k = true; rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hk
      rw [hall, Bool.and_true]
    rw [hm] at h0
    change (sextToU64 ty a &&& 0x8000000000000000 != 0) = (sextToU64 ty a).toBitVec.getLsbD 63 at h0
    rw [h0, sextToU64_bit ty a 63 (by decide)]
    have hnot : ¬(63 < ty.bitWidth) ∨ ty.bitWidth = 64 := by cases ty <;> decide
    rcases hnot with h1 | h2
    · simp [h1]
    · simp [h2]
  by_cases h0 : ((b.toUInt32 &&& ty.shiftMask).toUInt64 == 0) = true
  · have hsh0 : (b.toUInt32 &&& ty.shiftMask).toNat = 0 := by
      have := congrArg UInt64.toNat (beq_iff_eq.mp h0); rwa [hsh64] at this
    simp only [h0, ↓reduceIte, hsh0, Nat.add_zero]
    have hm := maskVal_bit_lt ty (sextToU64 ty a) i hi
    unfold maskVal at hm; rw [hm, sextToU64_bit ty a i hi]
    by_cases hlt : i < ty.bitWidth <;> simp [hlt]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, hmsb]
    have hfill_mod : (64 - (b.toUInt32 &&& ty.shiftMask).toUInt64).toNat % 64 =
        64 - (b.toUInt32 &&& ty.shiftMask).toNat := by
      have hpos : 0 < (b.toUInt32 &&& ty.shiftMask).toNat :=
        Nat.pos_of_ne_zero (fun hz => h0 (beq_iff_eq.mpr (u64_eq_of_toNat (by rw [hsh64, hz]; rfl))))
      have : (64 - (b.toUInt32 &&& ty.shiftMask).toUInt64).toNat =
          64 - (b.toUInt32 &&& ty.shiftMask).toNat := by
        rw [UInt64.toNat_sub_of_le]
        · rw [hsh64]; rfl
        · show (b.toUInt32 &&& ty.shiftMask).toUInt64.toNat ≤ 64; omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [show (if a.toBitVec.getLsbD (ty.bitWidth - 1) = true then
            (sextToU64 ty a >>> (b.toUInt32 &&& ty.shiftMask).toUInt64 |||
              (0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - (b.toUInt32 &&& ty.shiftMask).toUInt64)) &&& ty.mask
          else (sextToU64 ty a >>> (b.toUInt32 &&& ty.shiftMask).toUInt64) &&& ty.mask) =
        maskVal ty (if a.toBitVec.getLsbD (ty.bitWidth - 1) = true then
            sextToU64 ty a >>> (b.toUInt32 &&& ty.shiftMask).toUInt64 |||
              (0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - (b.toUInt32 &&& ty.shiftMask).toUInt64)
          else sextToU64 ty a >>> (b.toUInt32 &&& ty.shiftMask).toUInt64) by
      cases a.toBitVec.getLsbD (ty.bitWidth - 1) <;> rfl]
    rw [maskVal_bit_lt ty _ i hi]
    by_cases hlt : i < ty.bitWidth
    · simp only [hlt, decide_true, Bool.and_true, ↓reduceIte]
      by_cases hs : a.toBitVec.getLsbD (ty.bitWidth - 1) = true
      · simp only [hs, ↓reduceIte, UInt64.toBitVec_or, BitVec.getLsbD_or,
          u64_shr_getLsbD, u64_shl_getLsbD _ _ i hi, hsh64, hshmod, hfill_mod]
        by_cases hadd : i + (b.toUInt32 &&& ty.shiftMask).toNat < ty.bitWidth
        · simp only [hadd, ↓reduceIte, show ¬(64 - (b.toUInt32 &&& ty.shiftMask).toNat ≤ i) by omega,
            decide_false, Bool.false_and, Bool.or_false,
            show (b.toUInt32 &&& ty.shiftMask).toNat + i = i + (b.toUInt32 &&& ty.shiftMask).toNat by omega]
          rw [sextToU64_bit ty a (i + (b.toUInt32 &&& ty.shiftMask).toNat) (by omega)]
          simp only [hadd, ↓reduceIte]
        · simp only [hadd, ↓reduceIte]
          by_cases hadd64 : i + (b.toUInt32 &&& ty.shiftMask).toNat < 64
          · simp only [show ¬(64 - (b.toUInt32 &&& ty.shiftMask).toNat ≤ i) by omega,
              decide_false, Bool.false_and, Bool.or_false,
              show (b.toUInt32 &&& ty.shiftMask).toNat + i = i + (b.toUInt32 &&& ty.shiftMask).toNat by omega]
            rw [sextToU64_bit ty a (i + (b.toUInt32 &&& ty.shiftMask).toNat) (by omega)]
            simp only [hadd, ↓reduceIte, hs]
          · simp only [show 64 - (b.toUInt32 &&& ty.shiftMask).toNat ≤ i by omega,
              decide_true, Bool.true_and]
            have h1 : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD
                (i - (64 - (b.toUInt32 &&& ty.shiftMask).toNat)) = true := by
              change (BitVec.allOnes 64).getLsbD _ = true; rw [BitVec.getLsbD_allOnes]; exact decide_eq_true (by omega)
            rw [h1, Bool.or_true]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, u64_shr_getLsbD, hsh64, hshmod]
        have hsf : a.toBitVec.getLsbD (ty.bitWidth - 1) = false := by
          cases hb : a.toBitVec.getLsbD (ty.bitWidth - 1) <;> simp_all
        by_cases hadd : i + (b.toUInt32 &&& ty.shiftMask).toNat < ty.bitWidth
        · simp only [hadd, ↓reduceIte,
            show (b.toUInt32 &&& ty.shiftMask).toNat + i = i + (b.toUInt32 &&& ty.shiftMask).toNat by omega]
          rw [sextToU64_bit ty a (i + (b.toUInt32 &&& ty.shiftMask).toNat) (by omega)]
          simp only [hadd, ↓reduceIte]
        · simp only [hadd, ↓reduceIte,
            show (b.toUInt32 &&& ty.shiftMask).toNat + i = i + (b.toUInt32 &&& ty.shiftMask).toNat by omega]
          by_cases hadd64 : i + (b.toUInt32 &&& ty.shiftMask).toNat < 64
          · rw [sextToU64_bit ty a (i + (b.toUInt32 &&& ty.shiftMask).toNat) (by omega)]
            simp only [hadd, ↓reduceIte, hsf]
          · exact BitVec.getLsbD_of_ge _ _ (by omega)
    · simp [hlt]

private theorem i32ShrS_shl_eq_sextToU64 {ty : IntTy} (h32 : ty.is64 = false)
    (v : UInt64) (hv : maskVal ty v = v) :
    (if ty.bitWidth == 32 then v.toUInt32
     else if ty.bitWidth == 16 then i32ShrSVal (v.toUInt32 <<< 16) 16
     else i32ShrSVal (v.toUInt32 <<< 24) 24) = (sextToU64 ty v).toUInt32 := by
  have hbit_eq : ∀ i, i < 32 →
      ((if ty.bitWidth == 32 then v.toUInt32
        else if ty.bitWidth == 16 then i32ShrSVal (v.toUInt32 <<< 16) 16
        else i32ShrSVal (v.toUInt32 <<< 24) 24).toBitVec.getLsbD i) =
      (sextToU64 ty v).toUInt32.toBitVec.getLsbD i := by
    intro i hi
    rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth]
    simp only [hi, decide_true, Bool.true_and, sextToU64_bit ty v i (by omega)]
    cases ty <;> simp [IntTy.is64] at h32
    all_goals simp only [IntTy.bitWidth]
    · simp only [show ((8 : Nat) == 32) = false by decide, show ((8 : Nat) == 16) = false by decide,
        Bool.false_eq_true, ↓reduceIte, i32ShrSVal_bit _ _ i hi,
        show ((24 : UInt32) &&& 31).toNat = 24 by decide,
        UInt32.toBitVec_shiftLeft, UInt64.toBitVec_toUInt32]
      by_cases h8 : i < 8 <;> simp [h8, show i + 24 < 32 ↔ i < 8 by omega,
        show (24 : Nat) ≤ i + 24 by omega]
    · simp only [show ((8 : Nat) == 32) = false by decide, show ((8 : Nat) == 16) = false by decide,
        Bool.false_eq_true, ↓reduceIte, i32ShrSVal_bit _ _ i hi,
        show ((24 : UInt32) &&& 31).toNat = 24 by decide,
        UInt32.toBitVec_shiftLeft, UInt64.toBitVec_toUInt32]
      by_cases h8 : i < 8 <;> simp [h8, show i + 24 < 32 ↔ i < 8 by omega,
        show (24 : Nat) ≤ i + 24 by omega]
    · simp only [show ((16 : Nat) == 32) = false by decide, show ((16 : Nat) == 16) = true by decide,
        Bool.false_eq_true, ↓reduceIte, i32ShrSVal_bit _ _ i hi,
        show ((16 : UInt32) &&& 31).toNat = 16 by decide,
        UInt32.toBitVec_shiftLeft, UInt64.toBitVec_toUInt32]
      by_cases h16 : i < 16 <;> simp [h16, show i + 16 < 32 ↔ i < 16 by omega,
        show (16 : Nat) ≤ i + 16 by omega]
    · simp only [show ((16 : Nat) == 32) = false by decide, show ((16 : Nat) == 16) = true by decide,
        Bool.false_eq_true, ↓reduceIte, i32ShrSVal_bit _ _ i hi,
        show ((16 : UInt32) &&& 31).toNat = 16 by decide,
        UInt32.toBitVec_shiftLeft, UInt64.toBitVec_toUInt32]
      by_cases h16 : i < 16 <;> simp [h16, show i + 16 < 32 ↔ i < 16 by omega,
        show (16 : Nat) ≤ i + 16 by omega]
    · simp [hi, UInt64.toBitVec_toUInt32]
    · simp [hi, UInt64.toBitVec_toUInt32]
  exact u32_ext_lsb hbit_eq

private theorem nat_and_div2 (a b : Nat) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two]

private theorem nat_and_mod2 (a b : Nat) : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
  have h := Nat.testBit_zero (a &&& b)
  rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h
  have h1 : (a &&& b) % 2 = 0 ∨ (a &&& b) % 2 = 1 := by omega
  have h2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have h3 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    simp [h1, h2, h3] at h ⊢

private theorem nat_or_div2 (a b : Nat) : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or, Nat.testBit_div_two, Nat.testBit_div_two]

private theorem nat_or_mod2 (a b : Nat) : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
  have h := Nat.testBit_zero (a ||| b)
  rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero] at h
  have h1 : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
  have h2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have h3 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    simp [h1, h2, h3] at h ⊢

private theorem nat_or_eq_add_of_and_zero {a b : Nat} (h : a &&& b = 0) :
    a ||| b = a + b := by
  induction hn : a + b using Nat.strongRecOn generalizing a b with
  | _ n ih =>
    by_cases hz : a = 0
    · subst hz; simp [← hn]
    · by_cases hzb : b = 0
      · subst hzb; simp [← hn]
      · have hdiv_and : (a / 2) &&& (b / 2) = 0 := by rw [← nat_and_div2, h]
        have hmod_and : (a % 2) &&& (b % 2) = 0 := by rw [← nat_and_mod2, h]
        have hrec := ih (a / 2 + b / 2) (by omega) hdiv_and rfl
        have hmod : (a % 2) ||| (b % 2) = a % 2 + b % 2 := by
          have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at hmod_and ⊢
        have hd := nat_or_div2 a b
        have hm := nat_or_mod2 a b
        omega

private theorem nat_xor_eq_add_of_and_zero {a b : Nat} (h : a &&& b = 0) :
    a ^^^ b = a + b := by
  rw [← nat_or_eq_add_of_and_zero h]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_or]
  have hi : (a &&& b).testBit i = false := by rw [h]; exact Nat.zero_testBit i
  rw [Nat.testBit_and] at hi
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

private theorem nat_testBit_two_pow_sub_two_pow {m n k : Nat} (hnm : n ≤ m) :
    (2 ^ m - 2 ^ n).testBit k = (decide (n ≤ k) && decide (k < m)) := by
  induction m with
  | zero =>
      have : n = 0 := by omega
      subst this; simp [Nat.zero_testBit]
  | succ m ih =>
      by_cases heq : n = m + 1
      · subst heq; simp [Nat.zero_testBit]
      · have hnm' : n ≤ m := by omega
        have hpow_pos : 0 < 2 ^ n := Nat.pow_pos (by decide)
        have hlt : 2 ^ m - 2 ^ n < 2 ^ m := by
          have : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hnm'
          omega
        have hdisj : (2 ^ m - 2 ^ n) &&& 2 ^ m = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
          by_cases hi : i = m
          · subst hi; simp [Nat.testBit_lt_two_pow hlt]
          · simp [show m ≠ i by omega]
        have hadd : 2 ^ (m + 1) - 2 ^ n = (2 ^ m - 2 ^ n) + 2 ^ m := by
          have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
          have : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hnm'
          omega
        rw [hadd, ← nat_or_eq_add_of_and_zero hdisj, Nat.testBit_or, ih hnm', Nat.testBit_two_pow]
        by_cases hkm : k = m
        · subst hkm; simp [hnm']
        · by_cases hltm : k < m
          · simp [hltm, show k < m + 1 by omega, show m ≠ k by omega]
          · simp [hltm, show ¬(k < m + 1) by omega, show m ≠ k by omega]

private theorem u64_xor_pow2_nat {x : UInt64} {k p : Nat}
    (hp : p = 2 ^ k) (hk : k < 63) (hx : x.toNat < 2 * p) :
    (x ^^^ UInt64.ofNat p).toNat =
      if x.toNat < p then x.toNat + p else x.toNat - p := by
  have hpow : (UInt64.ofNat p).toNat = p := by
    change p % 2 ^ 64 = p
    rw [hp]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega : k < 64))
  rw [UInt64.toNat_xor, hpow, hp]
  by_cases hs : x.toNat < 2 ^ k
  · simp only [hs, ↓reduceIte]
    apply nat_xor_eq_add_of_and_zero
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
    by_cases hi : i = k
    · subst hi; simp [Nat.testBit_lt_two_pow hs]
    · simp [show k ≠ i by omega]
  · simp only [hs, ↓reduceIte]
    have hsplit : x.toNat = (x.toNat - 2 ^ k) + 2 ^ k := by omega
    have hlt_sub : x.toNat - 2 ^ k < 2 ^ k := by omega
    have hdisj : (x.toNat - 2 ^ k) &&& 2 ^ k = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
      by_cases hi : i = k
      · subst hi; simp [Nat.testBit_lt_two_pow hlt_sub]
      · simp [show k ≠ i by omega]
    calc x.toNat ^^^ 2 ^ k
        = ((x.toNat - 2 ^ k) + 2 ^ k) ^^^ 2 ^ k := by rw [← hsplit]
      _ = ((x.toNat - 2 ^ k) ^^^ 2 ^ k) ^^^ 2 ^ k := by rw [nat_xor_eq_add_of_and_zero hdisj]
      _ = x.toNat - 2 ^ k := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem nat_and_mul_two_pow_eq_zero {z k w : Nat} (hz : z < 2 ^ w) :
    z &&& (k * 2 ^ w) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < w
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : k * 2 ^ w / 2 ^ i = k * 2 ^ (w - i) := by
      have : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
      rw [this, ← Nat.mul_assoc, Nat.mul_comm k (2 ^ i), Nat.mul_assoc,
        Nat.mul_div_right _ (Nat.pow_pos (by decide))]
    have hmod : (k * 2 ^ (w - i)) % 2 = 0 := by
      have : 2 ^ (w - i) = 2 * 2 ^ (w - i - 1) := by
        cases hsub : w - i with
        | zero => omega
        | succ d => simp [Nat.pow_succ, Nat.mul_comm]
      rw [this, ← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc, Nat.mul_mod_right]
    rw [hdiv, hmod]; simp
  · simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) (by omega : w ≤ i)))]

private theorem sext_xor_u8_formula (z : UInt64) (hz : z.toNat < 256) :
    ((sextToU64 .u8 z).toUInt32 ^^^ 0x80000000).toNat =
      if z.toNat < 128 then z.toNat + 2147483648 else z.toNat + 2147483392 := by
  have hm : z &&& 0xFF = z := by
    apply u64_eq_of_toNat; rw [UInt64.toNat_and]
    change z.toNat &&& (2 ^ 8 - 1) = z.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hz
  have hdisj8 : z.toNat &&& 2147483648 = 0 :=
    nat_and_mul_two_pow_eq_zero (k := 8388608) (w := 8) hz
  have hdisj_hi : z.toNat &&& 2147483392 = 0 :=
    nat_and_mul_two_pow_eq_zero (k := 8388607) (w := 8) hz
  have hdisj_ff : z.toNat &&& 4294967040 = 0 :=
    nat_and_mul_two_pow_eq_zero (k := 16777215) (w := 8) hz
  have hsb : (z &&& 0x80 != 0) = decide (128 ≤ z.toNat) := by
    have := u64_and_signBit_bne_zero .u8 z
    unfold IntTy.mask IntTy.signBit IntTy.bitWidth at this
    rw [hm] at this
    rw [this]; change z.toNat.testBit 7 = decide (128 ≤ z.toNat)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  unfold sextToU64
  simp only [IntTy.mask, IntTy.signBit, hm, hsb]
  by_cases hs : z.toNat < 128
  · simp only [show ¬(128 ≤ z.toNat) by omega, decide_false, Bool.false_eq_true, ↓reduceIte, hs]
    rw [UInt32.toNat_xor, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega : z.toNat < 4294967296)]
    exact nat_xor_eq_add_of_and_zero hdisj8
  · simp only [show 128 ≤ z.toNat by omega, decide_true, ↓reduceIte, hs]
    have hnot255 : (~~~(255 : UInt64)) = 0xFFFFFFFFFFFFFF00 := by decide
    have hlow : ((z ||| 0xFFFFFFFFFFFFFF00).toUInt32 ^^^ 0x80000000).toNat =
        (z.toNat ||| 4294967040) ^^^ 2147483648 := by
      rw [UInt32.toNat_xor, UInt64.toNat_toUInt32, UInt64.toNat_or]
      have hmod : (z.toNat ||| (0xFFFFFFFFFFFFFF00 : UInt64).toNat) % 4294967296 =
          z.toNat ||| 4294967040 := by
        rw [show (4294967296 : Nat) = 2 ^ 32 by decide, ← Nat.and_two_pow_sub_one_eq_mod]
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one]
        have hlt : z.toNat < 2 ^ 32 := by omega
        by_cases hi : i < 32
        · have hff : (0xFFFFFFFFFFFFFF00 : UInt64).toNat.testBit i = (4294967040 : Nat).testBit i := by
            rw [show (4294967040 : Nat) = (0xFFFFFFFFFFFFFF00 : UInt64).toNat &&& (2 ^ 32 - 1) by decide,
              Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
          simp only [hi, decide_true, Bool.and_true]
          exact congrArg (z.toNat.testBit i || ·) hff
        · have hz0 : z.toNat.testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega : 32 ≤ i)))
          have hf0 : (4294967040 : Nat).testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 4294967040 < 2 ^ 32)
              (Nat.pow_le_pow_right (by decide) (by omega : 32 ≤ i)))
          simp [hi, hz0, hf0]
      rw [hmod]; rfl
    rw [hnot255, hlow]
    have hxor : (z.toNat ||| 4294967040) ^^^ 2147483648 = z.toNat ||| 2147483392 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or]
      have hz8 : (z.toNat &&& 2147483648).testBit i = false := by rw [hdisj8]; exact Nat.zero_testBit i
      have hff : (4294967040 ^^^ 2147483648 : Nat) = 2147483392 := by decide
      rw [← hff, Nat.testBit_xor]
      rw [Nat.testBit_and] at hz8
      cases hzi : z.toNat.testBit i <;> cases hb : (2147483648 : Nat).testBit i <;> simp_all
    rw [hxor]
    exact nat_or_eq_add_of_and_zero hdisj_hi

private theorem decide_lt_eq_of_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · simp [hp]; exact fun hq => hp (h.mpr hq)

private theorem signedLt_u8_eq_i32LtS {a b : UInt64}
    (ha : maskVal .u8 a = a) (hb : maskVal .u8 b = b) :
    signedLt .u8 a b = i32LtSVal (sextToU64 .u8 a).toUInt32 (sextToU64 .u8 b).toUInt32 := by
  have hax : a.toNat < 256 := ha ▸ maskVal_toNat_lt a
  have hbx : b.toNat < 256 := hb ▸ maskVal_toNat_lt b
  have hl : (a ^^^ 128).toNat = if a.toNat < 128 then a.toNat + 128 else a.toNat - 128 :=
    u64_xor_pow2_nat (k := 7) (p := 128) rfl (by omega) (by omega)
  have hr : (b ^^^ 128).toNat = if b.toNat < 128 then b.toNat + 128 else b.toNat - 128 :=
    u64_xor_pow2_nat (k := 7) (p := 128) rfl (by omega) (by omega)
  have h1 := sext_xor_u8_formula a hax
  have h2 := sext_xor_u8_formula b hbx
  have hlt1 : (a ^^^ 128 < b ^^^ 128) ↔ (a ^^^ 128).toNat < (b ^^^ 128).toNat :=
    UInt64.lt_iff_toNat_lt
  have hlt2 : ((sextToU64 .u8 a).toUInt32 ^^^ 0x80000000 < (sextToU64 .u8 b).toUInt32 ^^^ 0x80000000) ↔
      ((sextToU64 .u8 a).toUInt32 ^^^ 0x80000000).toNat <
      ((sextToU64 .u8 b).toUInt32 ^^^ 0x80000000).toNat :=
    UInt32.lt_iff_toNat_lt
  have hiff : (a ^^^ 128 < b ^^^ 128) ↔
      ((sextToU64 .u8 a).toUInt32 ^^^ 0x80000000 < (sextToU64 .u8 b).toUInt32 ^^^ 0x80000000) := by
    rw [hlt1, hlt2, hl, hr, h1, h2]
    split <;> split <;> omega
  unfold signedLt i32LtSVal
  dsimp only
  have hm : ((a &&& IntTy.u8.mask) ^^^ IntTy.u8.signBit) = a ^^^ 128 := by
    change (maskVal .u8 a) ^^^ 128 = a ^^^ 128; rw [ha]
  have hn : ((b &&& IntTy.u8.mask) ^^^ IntTy.u8.signBit) = b ^^^ 128 := by
    change (maskVal .u8 b) ^^^ 128 = b ^^^ 128; rw [hb]
  rw [hm, hn]
  exact decide_lt_eq_of_iff hiff

private theorem sext_xor_u16_formula (z : UInt64) (hz : z.toNat < 65536) :
    ((sextToU64 .u16 z).toUInt32 ^^^ 0x80000000).toNat =
      if z.toNat < 32768 then z.toNat + 2147483648 else z.toNat + 2147418112 := by
  have hm : z &&& 0xFFFF = z := by
    apply u64_eq_of_toNat; rw [UInt64.toNat_and]
    change z.toNat &&& (2 ^ 16 - 1) = z.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hz
  have hdisj16 : z.toNat &&& 2147483648 = 0 :=
    nat_and_mul_two_pow_eq_zero (k := 32768) (w := 16) hz
  have hdisj_hi : z.toNat &&& 2147418112 = 0 :=
    nat_and_mul_two_pow_eq_zero (k := 32767) (w := 16) hz
  have hsb : (z &&& 0x8000 != 0) = decide (32768 ≤ z.toNat) := by
    have := u64_and_signBit_bne_zero .u16 z
    unfold IntTy.mask IntTy.signBit IntTy.bitWidth at this
    rw [hm] at this
    rw [this]; change z.toNat.testBit 15 = decide (32768 ≤ z.toNat)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  unfold sextToU64
  simp only [IntTy.mask, IntTy.signBit, hm, hsb]
  by_cases hs : z.toNat < 32768
  · simp only [show ¬(32768 ≤ z.toNat) by omega, decide_false, Bool.false_eq_true, ↓reduceIte, hs]
    rw [UInt32.toNat_xor, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega : z.toNat < 4294967296)]
    exact nat_xor_eq_add_of_and_zero hdisj16
  · simp only [show 32768 ≤ z.toNat by omega, decide_true, ↓reduceIte, hs]
    have hnot65535 : (~~~(65535 : UInt64)) = 0xFFFFFFFFFFFF0000 := by decide
    have hlow : ((z ||| 0xFFFFFFFFFFFF0000).toUInt32 ^^^ 0x80000000).toNat =
        (z.toNat ||| 4294901760) ^^^ 2147483648 := by
      rw [UInt32.toNat_xor, UInt64.toNat_toUInt32, UInt64.toNat_or]
      have hmod : (z.toNat ||| (0xFFFFFFFFFFFF0000 : UInt64).toNat) % 4294967296 =
          z.toNat ||| 4294901760 := by
        rw [show (4294967296 : Nat) = 2 ^ 32 by decide, ← Nat.and_two_pow_sub_one_eq_mod]
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one]
        have hlt : z.toNat < 2 ^ 32 := by omega
        by_cases hi : i < 32
        · have hff : (0xFFFFFFFFFFFF0000 : UInt64).toNat.testBit i = (4294901760 : Nat).testBit i := by
            rw [show (4294901760 : Nat) = (0xFFFFFFFFFFFF0000 : UInt64).toNat &&& (2 ^ 32 - 1) by decide,
              Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
          simp only [hi, decide_true, Bool.and_true]
          exact congrArg (z.toNat.testBit i || ·) hff
        · have hz0 : z.toNat.testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega : 32 ≤ i)))
          have hf0 : (4294901760 : Nat).testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 4294901760 < 2 ^ 32)
              (Nat.pow_le_pow_right (by decide) (by omega : 32 ≤ i)))
          simp [hi, hz0, hf0]
      rw [hmod]; rfl
    rw [hnot65535, hlow]
    have hxor : (z.toNat ||| 4294901760) ^^^ 2147483648 = z.toNat ||| 2147418112 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or]
      have hz16 : (z.toNat &&& 2147483648).testBit i = false := by rw [hdisj16]; exact Nat.zero_testBit i
      have hff : (4294901760 ^^^ 2147483648 : Nat) = 2147418112 := by decide
      rw [← hff, Nat.testBit_xor]
      rw [Nat.testBit_and] at hz16
      cases hzi : z.toNat.testBit i <;> cases hb : (2147483648 : Nat).testBit i <;> simp_all
    rw [hxor]
    exact nat_or_eq_add_of_and_zero hdisj_hi

private theorem signedLt_u16_eq_i32LtS {a b : UInt64}
    (ha : maskVal .u16 a = a) (hb : maskVal .u16 b = b) :
    signedLt .u16 a b = i32LtSVal (sextToU64 .u16 a).toUInt32 (sextToU64 .u16 b).toUInt32 := by
  have hax : a.toNat < 65536 := ha ▸ maskVal_toNat_lt a
  have hbx : b.toNat < 65536 := hb ▸ maskVal_toNat_lt b
  have hl : (a ^^^ 32768).toNat = if a.toNat < 32768 then a.toNat + 32768 else a.toNat - 32768 :=
    u64_xor_pow2_nat (k := 15) (p := 32768) rfl (by omega) (by omega)
  have hr : (b ^^^ 32768).toNat = if b.toNat < 32768 then b.toNat + 32768 else b.toNat - 32768 :=
    u64_xor_pow2_nat (k := 15) (p := 32768) rfl (by omega) (by omega)
  have h1 := sext_xor_u16_formula a hax
  have h2 := sext_xor_u16_formula b hbx
  have hlt1 : (a ^^^ 32768 < b ^^^ 32768) ↔ (a ^^^ 32768).toNat < (b ^^^ 32768).toNat :=
    UInt64.lt_iff_toNat_lt
  have hlt2 : ((sextToU64 .u16 a).toUInt32 ^^^ 0x80000000 < (sextToU64 .u16 b).toUInt32 ^^^ 0x80000000) ↔
      ((sextToU64 .u16 a).toUInt32 ^^^ 0x80000000).toNat <
      ((sextToU64 .u16 b).toUInt32 ^^^ 0x80000000).toNat :=
    UInt32.lt_iff_toNat_lt
  have hiff : (a ^^^ 32768 < b ^^^ 32768) ↔
      ((sextToU64 .u16 a).toUInt32 ^^^ 0x80000000 < (sextToU64 .u16 b).toUInt32 ^^^ 0x80000000) := by
    rw [hlt1, hlt2, hl, hr, h1, h2]
    split <;> split <;> omega
  unfold signedLt i32LtSVal
  dsimp only
  have hm : ((a &&& IntTy.u16.mask) ^^^ IntTy.u16.signBit) = a ^^^ 32768 := by
    change (maskVal .u16 a) ^^^ 32768 = a ^^^ 32768; rw [ha]
  have hn : ((b &&& IntTy.u16.mask) ^^^ IntTy.u16.signBit) = b ^^^ 32768 := by
    change (maskVal .u16 b) ^^^ 32768 = b ^^^ 32768; rw [hb]
  rw [hm, hn]
  exact decide_lt_eq_of_iff hiff

private theorem signedLt_eq_i32LtS {ty : IntTy} (h32 : ty.is64 = false)
    {a b : UInt64} (ha : maskVal ty a = a) (hb : maskVal ty b = b) :
    signedLt ty a b = i32LtSVal (sextToU64 ty a).toUInt32 (sextToU64 ty b).toUInt32 := by
  have hu32 : ∀ x y : UInt64, maskVal .u32 x = x → maskVal .u32 y = y →
      signedLt .u32 x y = i32LtSVal (sextToU64 .u32 x).toUInt32 (sextToU64 .u32 y).toUInt32 := by
    intro x y hx hy
    have hxlt : x.toNat < 4294967296 := hx ▸ maskVal_toNat_lt x
    have hylt : y.toNat < 4294967296 := hy ▸ maskVal_toNat_lt y
    have heqx : (sextToU64 .u32 x).toUInt32 = x.toUInt32 := by
      apply u32_ext_lsb; intro i hi
      rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, sextToU64_bit .u32 x i (by omega)]
      simp [hi, IntTy.bitWidth, UInt64.toBitVec_toUInt32]
    have heqy : (sextToU64 .u32 y).toUInt32 = y.toUInt32 := by
      apply u32_ext_lsb; intro i hi
      rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, sextToU64_bit .u32 y i (by omega)]
      simp [hi, IntTy.bitWidth, UInt64.toBitVec_toUInt32]
    unfold signedLt i32LtSVal
    rw [heqx, heqy]
    change decide ((maskVal .u32 x ^^^ 2147483648).toNat < (maskVal .u32 y ^^^ 2147483648).toNat) =
      decide ((x.toUInt32 ^^^ 2147483648).toNat < (y.toUInt32 ^^^ 2147483648).toNat)
    rw [hx, hy]
    have hx32 : (x.toUInt32 ^^^ 2147483648).toNat = (x ^^^ 2147483648).toNat := by
      simp [UInt32.toNat_xor, UInt64.toNat_xor, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hxlt]
    have hy32 : (y.toUInt32 ^^^ 2147483648).toNat = (y ^^^ 2147483648).toNat := by
      simp [UInt32.toNat_xor, UInt64.toNat_xor, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hylt]
    rw [hx32, hy32]
  cases ty <;> simp [IntTy.is64] at h32
  · exact signedLt_u8_eq_i32LtS ha hb
  · exact signedLt_u8_eq_i32LtS ha hb
  · exact signedLt_u16_eq_i32LtS ha hb
  · exact signedLt_u16_eq_i32LtS ha hb
  · exact hu32 a b ha hb
  · exact hu32 a b ha hb

private theorem signedLt_eq_i64LtS {ty : IntTy} (h64 : ty.is64 = true)
    (a b : UInt64) :
    signedLt ty a b = i64LtSVal a b := by
  have hm : ∀ x : UInt64, x &&& 0xFFFFFFFFFFFFFFFF = x := fun x => by
    apply u64_ext_lsb; intro i hi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
    have hall : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD i = true := by
      change (BitVec.allOnes 64).getLsbD i = true; rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hi
    rw [hall, Bool.and_true]
  unfold signedLt i64LtSVal
  cases ty <;> simp [IntTy.is64] at h64
  · simp only [IntTy.mask, IntTy.signBit, hm a, hm b]
  · simp only [IntTy.mask, IntTy.signBit, hm a, hm b]

/-! ### Linear Memory Equivalence -/

private theorem padMem_length {memSize : Nat} {mem : List UInt8}
    (hlen : mem.length = memSize) (hmem : memSize ≤ 4294967296) :
    (padMem memSize mem).length = wasmMemPages memSize * wasmPageSize := by
  unfold padMem
  by_cases hz : memSize = 0
  · subst hz; simp [wasmMemPages]
  · have hne : (memSize == 0) = false := by simp [beq_eq_false_iff_ne, hz]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_replicate, hlen]
    have ⟨hle, _⟩ := wasmMemPages_bounds (by omega) hmem
    omega

private theorem getD_padMem_lt {memSize : Nat} {mem : List UInt8} {i : Nat}
    (hlen : mem.length = memSize) (hi : i < memSize) :
    (padMem memSize mem).getD i 0 = mem.getD i 0 := by
  unfold padMem
  have hne : (memSize == 0) = false := by simp [beq_eq_false_iff_ne]; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hlt : i < mem.length := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private theorem readBytesLE_go_padMem {memSize width addr i : Nat} {mem : List UInt8}
    {acc : UInt64} (hlen : mem.length = memSize) (hbnd : addr + width ≤ memSize) :
    readBytesLE.go (padMem memSize mem) addr width i acc =
      readBytesLE.go mem addr width i acc := by
  unfold readBytesLE.go
  by_cases hi : i < width
  · simp only [hi, ↓reduceIte]
    rw [getD_padMem_lt hlen (by omega)]
    exact readBytesLE_go_padMem hlen hbnd
  · simp [hi]
termination_by width - i

private theorem memLoadLE_go_eq_readBytesLE_go {mem : List UInt8} {addr : UInt32}
    {width : MemWidth} {i : Nat} {acc : UInt64} :
    memLoadLE.go mem width.bytes addr.toNat i acc =
      readBytesLE.go mem addr.toNat width.bytes i acc := by
  unfold memLoadLE.go readBytesLE.go
  by_cases hi : i < width.bytes
  · simp only [hi, ↓reduceIte]
    exact memLoadLE_go_eq_readBytesLE_go
  · simp [hi]
termination_by width.bytes - i

private theorem memLoadLE_ok_readBytesLE_padMem {memSize : Nat} {mem : List UInt8}
    {addr : UInt32} {width : MemWidth} {raw : UInt64}
    (hlen : mem.length = memSize) (hmem : memSize ≤ 4294967296)
    (hok : memLoadLE mem addr width = .ok raw) :
    0 < memSize ∧ readBytesLE (padMem memSize mem) addr.toNat width.bytes = some raw := by
  unfold memLoadLE at hok
  dsimp only at hok
  split at hok; · cases hok
  split at hok; · cases hok
  rename_i hbounds
  have hb : ¬ (width.bytes > mem.length) ∧ ¬ (addr.toNat > mem.length - width.bytes) := by
    simpa [Bool.or_eq_true, decide_eq_true_eq] using hbounds
  have hwpos : 0 < width.bytes := by cases width <;> decide
  have hpos : 0 < memSize := by omega
  have hbnd : addr.toNat + width.bytes ≤ memSize := by omega
  have hplen := padMem_length hlen hmem
  have ⟨hle, _⟩ := wasmMemPages_bounds hpos hmem
  have hpb : ¬ (width.bytes > (padMem memSize mem).length ∨
      addr.toNat > (padMem memSize mem).length - width.bytes) := by omega
  cases hok
  refine ⟨hpos, ?_⟩
  unfold readBytesLE
  simp only [Bool.or_eq_true, decide_eq_true_eq, hpb, ↓reduceIte]
  rw [readBytesLE_go_padMem hlen hbnd, ← memLoadLE_go_eq_readBytesLE_go]

private theorem set_padMem_lt {memSize : Nat} {mem : List UInt8} {i : Nat} {b : UInt8}
    (hlen : mem.length = memSize) (hi : i < memSize) :
    (padMem memSize mem).set i b = padMem memSize (mem.set i b) := by
  unfold padMem
  have hne : (memSize == 0) = false := by simp [beq_eq_false_iff_ne]; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact List.set_append_left _ _ (by omega)

private theorem writeBytesLE_go_padMem_aux {memSize width addr i : Nat} {cur : List UInt8}
    {val : UInt64} (hlen : cur.length = memSize) (hbnd : addr + width ≤ memSize) :
    writeBytesLE.go addr width val i (padMem memSize cur) =
      padMem memSize (writeBytesLE.go addr width val i cur) := by
  unfold writeBytesLE.go
  by_cases hi : i < width
  · simp only [hi, ↓reduceIte]
    rw [set_padMem_lt hlen (by omega)]
    exact writeBytesLE_go_padMem_aux (by simp [hlen]) hbnd
  · simp [hi]
termination_by width - i

private theorem memStoreLE_go_len {width : MemWidth} {addr i : Nat} {val : UInt64}
    {cur : List UInt8} :
    (memStoreLE.go val width.bytes addr i cur).length = cur.length := by
  unfold memStoreLE.go
  by_cases hi : i < width.bytes
  · simp only [hi, ↓reduceIte]
    rw [memStoreLE_go_len, List.length_set]
  · simp [hi]
termination_by width.bytes - i

private theorem memStoreLE_go_eq_writeBytesLE_go {width : MemWidth}
    {addr i : Nat} {val : UInt64} {cur : List UInt8} :
    memStoreLE.go val width.bytes addr i cur =
      writeBytesLE.go addr width.bytes val i cur := by
  unfold memStoreLE.go writeBytesLE.go
  by_cases hi : i < width.bytes
  · simp only [hi, ↓reduceIte]
    exact memStoreLE_go_eq_writeBytesLE_go
  · simp [hi]
termination_by width.bytes - i

private theorem memStoreLE_ok_writeBytesLE_padMem {memSize : Nat} {mem mem' : List UInt8}
    {addr : UInt32} {width : MemWidth} {val : UInt64}
    (hlen : mem.length = memSize) (hmem : memSize ≤ 4294967296)
    (hok : memStoreLE mem addr width val = .ok mem') :
    0 < memSize ∧ mem'.length = memSize ∧
      writeBytesLE (padMem memSize mem) addr.toNat width.bytes val = some (padMem memSize mem') := by
  unfold memStoreLE at hok
  dsimp only at hok
  split at hok; · cases hok
  split at hok; · cases hok
  rename_i hbounds
  have hb : ¬ (width.bytes > mem.length) ∧ ¬ (addr.toNat > mem.length - width.bytes) := by
    simpa [Bool.or_eq_true, decide_eq_true_eq] using hbounds
  have hwpos : 0 < width.bytes := by cases width <;> decide
  have hpos : 0 < memSize := by omega
  have hbnd : addr.toNat + width.bytes ≤ memSize := by omega
  have hplen := padMem_length hlen hmem
  have ⟨hle, _⟩ := wasmMemPages_bounds hpos hmem
  have hpb : ¬ (width.bytes > (padMem memSize mem).length ∨
      addr.toNat > (padMem memSize mem).length - width.bytes) := by omega
  cases hok
  refine ⟨hpos, by rw [memStoreLE_go_len, hlen], ?_⟩
  unfold writeBytesLE
  simp only [Bool.or_eq_true, decide_eq_true_eq, hpb, ↓reduceIte]
  rw [writeBytesLE_go_padMem_aux hlen hbnd, ← memStoreLE_go_eq_writeBytesLE_go]

/-! ## Section 2: `MatchesAt` Slice Lemmas & `expect*` Extractors -/

/-- `body.drop pos = seg ++ body.drop pos'` with `pos ≤ pos' ≤ body.length`. -/
def MatchesAt (body : List Instr) (pos pos' : Nat) (seg : List Instr) : Prop :=
  pos ≤ pos' ∧ pos' ≤ body.length ∧ body.drop pos = seg ++ body.drop pos'

private theorem MatchesAt.refl (body : List Instr) (pos : Nat) (h : pos ≤ body.length) :
    MatchesAt body pos pos [] :=
  ⟨Nat.le_refl _, h, by simp⟩

private theorem MatchesAt.trans {body : List Instr} {p1 p2 p3 : Nat} {s1 s2 : List Instr}
    (h1 : MatchesAt body p1 p2 s1) (h2 : MatchesAt body p2 p3 s2) :
    MatchesAt body p1 p3 (s1 ++ s2) :=
  ⟨Nat.le_trans h1.1 h2.1, h2.2.1, by rw [h1.2.2, h2.2.2, List.append_assoc]⟩

private theorem MatchesAt_of_expectInstr {body : List Instr} {pos np : Nat} {ins : Instr}
    (h : expectInstr body pos = some (ins, np)) :
    MatchesAt body pos np [ins] := by
  unfold expectInstr at h
  cases hget : body[pos]? with
  | none => simp [hget] at h
  | some x =>
      simp only [hget] at h; cases h
      have ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.mp hget
      refine ⟨by omega, by omega, ?_⟩
      rw [List.drop_eq_getElem_cons hlt, hx]; rfl

private theorem MatchesAt_of_expectLocalGet {body : List Instr} {pos np : Nat} {loc : UInt32}
    (h : expectLocalGet body pos loc = some np) :
    MatchesAt body pos np [.localGet loc] := by
  unfold expectLocalGet at h
  cases hx : expectInstr body pos with
  | none => simp [hx] at h
  | some p =>
      rcases p with ⟨ins, p1⟩; simp only [hx] at h
      cases ins <;> simp at h
      rcases h with ⟨rfl, rfl⟩
      exact MatchesAt_of_expectInstr hx

private theorem MatchesAt_of_expectLocalSet {body : List Instr} {pos np : Nat} {loc : UInt32}
    (h : expectLocalSet body pos loc = some np) :
    MatchesAt body pos np [.localSet loc] := by
  unfold expectLocalSet at h
  cases hx : expectInstr body pos with
  | none => simp [hx] at h
  | some p =>
      rcases p with ⟨ins, p1⟩; simp only [hx] at h
      cases ins <;> simp at h
      rcases h with ⟨rfl, rfl⟩
      exact MatchesAt_of_expectInstr hx

private theorem MatchesAt_of_expectI32Const {body : List Instr} {pos np : Nat} {v : UInt32}
    (h : expectI32Const body pos v = some np) :
    MatchesAt body pos np [.i32Const v] := by
  unfold expectI32Const at h
  cases hx : expectInstr body pos with
  | none => simp [hx] at h
  | some p =>
      rcases p with ⟨ins, p1⟩; simp only [hx] at h
      cases ins <;> simp at h
      rcases h with ⟨rfl, rfl⟩
      exact MatchesAt_of_expectInstr hx

private theorem MatchesAt_of_expectI64Const {body : List Instr} {pos np : Nat} {v : UInt64}
    (h : expectI64Const body pos v = some np) :
    MatchesAt body pos np [.i64Const v] := by
  unfold expectI64Const at h
  cases hx : expectInstr body pos with
  | none => simp [hx] at h
  | some p =>
      rcases p with ⟨ins, p1⟩; simp only [hx] at h
      cases ins <;> simp at h
      rcases h with ⟨rfl, rfl⟩
      exact MatchesAt_of_expectInstr hx

private theorem MatchesAt_of_expectI32Mask {body : List Instr} {pos np : Nat} {mask : UInt32}
    (h : expectI32Mask body pos mask = some np) :
    MatchesAt body pos np [.i32Const mask, .i32And] := by
  unfold expectI32Mask at h
  cases h1 : expectI32Const body pos mask with
  | none => simp [h1] at h
  | some p1 =>
      simp only [h1] at h
      cases h2 : expectInstr body p1 with
      | none => simp [h2] at h
      | some p =>
          rcases p with ⟨ins, p2⟩; simp only [h2] at h
          cases ins <;> simp at h
          subst h
          exact (MatchesAt_of_expectI32Const h1).trans (MatchesAt_of_expectInstr h2)

/-- Plainness predicate for `structureLoop_plain_append`. -/
private def IsPlain (i : Instr) : Prop :=
  match i with
  | .block _ | .loop _ | .if_ _ | .else_ | .end => False
  | _ => True

private theorem IsPlain_append {xs ys : List Instr}
    (hx : ∀ i ∈ xs, IsPlain i) (hy : ∀ i ∈ ys, IsPlain i) :
    ∀ i ∈ xs ++ ys, IsPlain i := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact hx i h
  · exact hy i h

private theorem IsPlain_of_matchesI32BinOp {ins : Instr} {op : BinOpV2}
    (h : matchesI32BinOp ins op = true) : IsPlain ins := by
  cases op <;> cases ins <;> simp [matchesI32BinOp, IsPlain] at h ⊢

private theorem IsPlain_of_matchesI64BinOp {ins : Instr} {op : BinOpV2}
    (h : matchesI64BinOp ins op = true) : IsPlain ins := by
  cases op <;> cases ins <;> simp [matchesI64BinOp, IsPlain] at h ⊢

private theorem IsPlain_of_matchesLoadInstr {ins : Instr} {w : MemWidth} {s d : Bool}
    (h : matchesLoadInstr ins w s d = true) : IsPlain ins := by
  cases d <;> cases w <;> cases s <;> cases ins <;> simp [matchesLoadInstr, IsPlain] at h ⊢

private theorem IsPlain_of_matchesStoreInstr {ins : Instr} {w : MemWidth} {v : Bool}
    (h : matchesStoreInstr ins w v = true) : IsPlain ins := by
  cases v <;> cases w <;> cases ins <;> simp [matchesStoreInstr, IsPlain] at h ⊢

/-! ## Section 3: Pure Helper Lemmas on `ValidatorSpec` -/

private theorem checkBrTableLabelsAt_eq {labels : List UInt32} {li : Nat}
    (h : checkBrTableLabelsAt labels li = true) :
    ∀ i, li ≤ i → i < labels.length → (labels[i]?.map UInt32.toNat) = some i := by
  intro i hle hlt
  rw [checkBrTableLabelsAt_unfold] at h
  split at h
  · rename_i hget
    have := List.getElem?_eq_none_iff.mp hget
    omega
  · rename_i lbl hget
    by_cases hne : (lbl.toNat != li) = true
    · simp [hne] at h
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      have hlbl : lbl.toNat = li := by simpa [bne_eq_false_iff_eq] using hne
      by_cases heq : i = li
      · subst heq; simp [hget, hlbl]
      · exact checkBrTableLabelsAt_eq h i (by omega) hlt
termination_by labels.length - li
decreasing_by
  have := (List.getElem?_eq_some_iff.mp (by assumption)).1
  omega

private theorem valLoc_eq {fp : WasmV2FuncPlan} {id : Nat} {loc : UInt32}
    (h : valLoc fp id = some loc) : fp.valLocals[id]? = some loc := h

private theorem checkHolding_spec {holding : List UInt32} {fp : WasmV2FuncPlan}
    {ssaId : Nat} {loc : UInt32}
    (h : checkHolding holding fp ssaId = some loc) :
    fp.valLocals[ssaId]? = some loc ∧
      ∃ hval, holding[loc.toNat]? = some hval ∧ hval.toNat = ssaId := by
  unfold checkHolding at h
  cases hv : valLoc fp ssaId with
  | none => simp [hv] at h
  | some l =>
      simp only [hv] at h
      cases hh : holding[l.toNat]? with
      | none => simp [hh] at h
      | some hv0 =>
          simp only [hh] at h
          by_cases heq : (hv0.toNat == ssaId) = true
          · simp only [heq, ↓reduceIte] at h; cases h
            exact ⟨hv, hv0, hh, beq_iff_eq.mp heq⟩
          · simp [heq] at h

private theorem setHolding_spec {holding holding' : List UInt32} {loc ssaId : UInt32}
    (h : setHolding holding loc ssaId = some holding') :
    loc.toNat < holding.length ∧ holding' = holding.set loc.toNat ssaId := by
  unfold setHolding at h
  by_cases hge : loc.toNat ≥ holding.length
  · simp [hge] at h
  · simp only [hge, ↓reduceIte] at h; cases h
    exact ⟨by omega, rfl⟩

private theorem locNotInRest_step_some {fp : WasmV2FuncPlan} {params : List Nat}
    {li : UInt32} {j p : Nat} (h : params[j]? = some p) :
    locNotInRest fp params li j =
      match valLoc fp p with
      | some lj => if li != lj then locNotInRest fp params li (j + 1) else false
      | none => false := by
  rw [locNotInRest_unfold]; split <;> simp_all; cases valLoc fp p <;> simp

private theorem locNotInRest_spec {fp : WasmV2FuncPlan} {params : List Nat}
    {li : UInt32} {j : Nat} (h : locNotInRest fp params li j = true) :
    ∀ k, j ≤ k → ∀ pk lk, params[k]? = some pk → valLoc fp pk = some lk → li ≠ lk := by
  intro k hle pk lk hpk hlk
  cases hpj : params[j]? with
  | none =>
      have := List.getElem?_eq_none_iff.mp hpj
      have := (List.getElem?_eq_some_iff.mp hpk).1
      omega
  | some pj =>
      rw [locNotInRest_step_some hpj] at h
      cases hlj : valLoc fp pj with
      | none => simp [hlj] at h
      | some lj =>
          simp only [hlj] at h
          by_cases hne : (li != lj) = true
          · simp only [hne, ↓reduceIte] at h
            by_cases heq : k = j
            · subst heq; rw [hpj] at hpk; cases hpk; rw [hlj] at hlk; cases hlk
              exact bne_iff_ne.mp hne
            · exact locNotInRest_spec h k (by omega) pk lk hpk hlk
          · simp [hne] at h
termination_by params.length - j
decreasing_by
  have := (List.getElem?_eq_some_iff.mp hpj).1
  omega

private theorem blockParamsDistinctLocalsAt_step_some {fp : WasmV2FuncPlan} {params : List Nat}
    {i p : Nat} (h : params[i]? = some p) :
    blockParamsDistinctLocalsAt fp params i =
      match valLoc fp p with
      | some li => locNotInRest fp params li (i + 1) && blockParamsDistinctLocalsAt fp params (i + 1)
      | none => false := by
  rw [blockParamsDistinctLocalsAt_unfold]; split <;> simp_all; cases valLoc fp p <;> simp

private theorem blockParamsDistinctLocals_spec {fp : WasmV2FuncPlan} {params : List Nat} {i : Nat}
    (h : blockParamsDistinctLocalsAt fp params i = true) :
    ∀ a b, i ≤ a → a < b → ∀ pa pb la lb,
      params[a]? = some pa → params[b]? = some pb →
      valLoc fp pa = some la → valLoc fp pb = some lb → la ≠ lb := by
  intro a b hia hab pa pb la lb hpa hpb hla hlb
  cases hpi : params[i]? with
  | none =>
      have := List.getElem?_eq_none_iff.mp hpi
      have := (List.getElem?_eq_some_iff.mp hpa).1
      omega
  | some pi =>
      rw [blockParamsDistinctLocalsAt_step_some hpi] at h
      cases hli : valLoc fp pi with
      | none => simp [hli] at h
      | some li =>
          simp only [hli, Bool.and_eq_true] at h
          by_cases heq : a = i
          · subst heq; rw [hpi] at hpa; cases hpa; rw [hli] at hla; cases hla
            exact locNotInRest_spec h.1 b (by omega) pb lb hpb hlb
          · exact blockParamsDistinctLocals_spec h.2 a b (by omega) hab pa pb la lb hpa hpb hla hlb
termination_by params.length - i
decreasing_by
  have := (List.getElem?_eq_some_iff.mp hpi).1
  omega

private theorem initBlockHoldingAt_step_none {fp : WasmV2FuncPlan} {params : List Nat}
    {pi : Nat} {h0 : List UInt32} (h : params[pi]? = none) :
    initBlockHoldingAt fp params pi h0 = some h0 := by
  rw [initBlockHoldingAt_unfold]; split <;> simp_all

private theorem initBlockHoldingAt_step_some {fp : WasmV2FuncPlan} {params : List Nat}
    {pi p : Nat} {h0 : List UInt32} (h : params[pi]? = some p) :
    initBlockHoldingAt fp params pi h0 =
      match valLoc fp p with
      | none => none
      | some loc =>
          match h0[loc.toNat]? with
          | some cur =>
              if cur != noVal then none
              else initBlockHoldingAt fp params (pi + 1) (h0.set loc.toNat (UInt32.ofNat p))
          | none => none := by
  rw [initBlockHoldingAt_unfold]; split <;> simp_all
  cases valLoc fp p with
  | none => rfl
  | some loc => cases h0[loc.toNat]? <;> first | rfl | (split <;> rfl); split <;> simp

private theorem initBlockHoldingAt_len {fp : WasmV2FuncPlan} {params : List Nat} {pi : Nat}
    {h0 h1 : List UInt32} (h : initBlockHoldingAt fp params pi h0 = some h1) :
    h1.length = h0.length := by
  cases hp : params[pi]? with
  | none => rw [initBlockHoldingAt_step_none hp] at h; cases h; rfl
  | some p =>
      rw [initBlockHoldingAt_step_some hp] at h
      cases hl : valLoc fp p with
      | none => simp [hl] at h
      | some loc =>
          simp only [hl] at h
          cases hc : h0[loc.toNat]? with
          | none => simp [hc] at h
          | some cur =>
              simp only [hc] at h
              by_cases hne : (cur != noVal) = true
              · simp [hne] at h
              · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
                rw [initBlockHoldingAt_len h, List.length_set]
termination_by params.length - pi
decreasing_by
  have := (List.getElem?_eq_some_iff.mp hp).1
  omega

private theorem initBlockHoldingAt_spec {fp : WasmV2FuncPlan} {params : List Nat} {pi : Nat}
    {h0 h1 : List UInt32} (h : initBlockHoldingAt fp params pi h0 = some h1)
    (hnv : ∀ i, i < h0.length → h0[i]? ≠ some noVal →
      ∃ k, k < pi ∧ ∃ pk lk, params[k]? = some pk ∧ valLoc fp pk = some lk ∧
        lk.toNat = i ∧ h0[i]? = some (UInt32.ofNat pk)) :
    ∀ loc hv, h1[loc]? = some hv → hv ≠ noVal →
      ∃ k pk lk, k < params.length ∧ params[k]? = some pk ∧ valLoc fp pk = some lk ∧
        lk.toNat = loc ∧ hv = UInt32.ofNat pk := by
  cases hp : params[pi]? with
  | none =>
      rw [initBlockHoldingAt_step_none hp] at h; cases h
      intro loc hv hget hne
      have hlt := (List.getElem?_eq_some_iff.mp hget).1
      have hne' : h0[loc]? ≠ some noVal := by rw [hget]; intro hc; cases hc; exact hne rfl
      obtain ⟨k, _, pk, lk, hpk, hlk, hloc, heq⟩ := hnv loc hlt hne'
      have hklen := (List.getElem?_eq_some_iff.mp hpk).1
      rw [hget] at heq; cases heq
      exact ⟨k, pk, lk, hklen, hpk, hlk, hloc, rfl⟩
  | some p =>
      rw [initBlockHoldingAt_step_some hp] at h
      cases hl : valLoc fp p with
      | none => simp [hl] at h
      | some loc0 =>
          simp only [hl] at h
          cases hc : h0[loc0.toNat]? with
          | none => simp [hc] at h
          | some cur =>
              simp only [hc] at h
              by_cases hne0 : (cur != noVal) = true
              · simp [hne0] at h
              · simp only [hne0, Bool.false_eq_true, ↓reduceIte] at h
                have hloc0lt := (List.getElem?_eq_some_iff.mp hc).1
                apply initBlockHoldingAt_spec h
                intro i hi hne'
                rw [List.length_set] at hi
                by_cases heqi : i = loc0.toNat
                · subst heqi
                  refine ⟨pi, by omega, p, loc0, hp, hl, rfl, ?_⟩
                  rw [List.getElem?_set_self hloc0lt]
                · rw [List.getElem?_set_ne (Ne.symm heqi)] at hne' ⊢
                  obtain ⟨k, hklt, pk, lk, hpk, hlk, hloc, heq⟩ := hnv i hi hne'
                  exact ⟨k, by omega, pk, lk, hpk, hlk, hloc, heq⟩
termination_by params.length - pi
decreasing_by
  have := (List.getElem?_eq_some_iff.mp hp).1
  omega

private theorem initBlockHolding_entry_spec {fp : WasmV2FuncPlan} {params : List Nat}
    {holding : List UInt32}
    (h : initBlockHoldingAt fp params 0 (List.replicate fp.pcLocal.toNat noVal) = some holding) :
    holding.length = fp.pcLocal.toNat ∧
    ∀ loc hv, holding[loc]? = some hv → hv ≠ noVal →
      ∃ k pk lk, k < params.length ∧ params[k]? = some pk ∧ valLoc fp pk = some lk ∧
        lk.toNat = loc ∧ hv = UInt32.ofNat pk := by
  refine ⟨by rw [initBlockHoldingAt_len h, List.length_replicate], ?_⟩
  apply initBlockHoldingAt_spec h
  intro i hi hne
  rw [List.length_replicate] at hi
  rw [List.getElem?_replicate] at hne
  simp [hi] at hne

/-! ## Section 4: `ValidatorSpec` Well-Formedness Extraction -/

private theorem checkValLocalsAt_spec {f : FunctionV2} {fp : WasmV2FuncPlan}
    {extra : List ValType} {v : Nat}
    (h : checkValLocalsAt f fp extra v = true) :
    ∀ id ty, v ≤ id → f.valueTypes[id]? = some ty →
      ∃ loc, fp.valLocals[id]? = some loc ∧ loc < fp.pcLocal ∧
        localHasType f extra loc (wasmValType ty) = true := by
  intro id ty hle hty
  rw [checkValLocalsAt_unfold] at h
  by_cases hge : v ≥ f.valueTypes.length
  · have := (List.getElem?_eq_some_iff.mp hty).1; omega
  · simp only [hge, ↓reduceIte] at h
    cases hl : fp.valLocals[v]? with
    | none => simp [hl] at h
    | some loc =>
        simp only [hl] at h
        cases ht : f.valueTypes[v]? with
        | none => simp [ht] at h
        | some ty0 =>
            simp only [ht] at h
            by_cases hloc : loc ≥ fp.pcLocal
            · simp [hloc] at h
            · simp only [hloc, ↓reduceIte] at h
              by_cases hlt : (!localHasType f extra loc (wasmValType ty0)) = true
              · simp [hlt] at h
              · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h
                by_cases heq : id = v
                · subst heq; rw [ht] at hty; cases hty
                  have hlocLt : loc < fp.pcLocal := UInt32.lt_iff_toNat_lt.mpr (by
                    have : ¬(loc.toNat ≥ fp.pcLocal.toNat) := hloc; omega)
                  exact ⟨loc, hl, hlocLt, by simpa using hlt⟩
                · exact checkValLocalsAt_spec h id ty (by omega) hty
termination_by f.valueTypes.length - v

private theorem checkEntryParamLocsAt_spec {f : FunctionV2} {fp : WasmV2FuncPlan}
    {pi pc : Nat} (h : checkEntryParamLocsAt f fp pi pc = true) :
    ∀ k, pi ≤ k → k < pc →
      ∃ b0 pid loc, f.blocks[0]? = some b0 ∧ b0.params[k]? = some pid ∧
        fp.valLocals[pid]? = some loc ∧ loc.toNat = k := by
  intro k hle hlt
  rw [checkEntryParamLocsAt_unfold] at h
  by_cases hge : pi ≥ pc
  · omega
  · simp only [hge, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i b0 hb0
      split at h
      · cases h
      · rename_i pid hp
        split at h
        · rename_i loc hl
          by_cases hne : (loc.toNat != pi) = true
          · simp [hne] at h
          · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
            by_cases heq : k = pi
            · subst heq; exact ⟨b0, pid, loc, hb0, hp, hl, by simpa [bne_eq_false_iff_eq] using hne⟩
            · exact checkEntryParamLocsAt_spec h k (by omega) hlt
        · cases h
termination_by pc - pi

private theorem checkFuncTypeParamsAt_spec {f : FunctionV2} {ft : FuncType}
    {i pc : Nat} (h : checkFuncTypeParamsAt f ft i pc = true) :
    ∀ k, i ≤ k → k < pc →
      ∃ b0 pid fpt ty, f.blocks[0]? = some b0 ∧ b0.params[k]? = some pid ∧
        ft.params[k]? = some fpt ∧ f.valueTypes[pid]? = some ty ∧ fpt = wasmValType ty := by
  intro k hle hlt
  rw [checkFuncTypeParamsAt_unfold] at h
  by_cases hge : i ≥ pc
  · omega
  · simp only [hge, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i b0 hb0
      split at h
      · rename_i pid fpt hp hfpt
        split at h
        · rename_i ty hty
          simp only [Bool.and_eq_true] at h
          by_cases heq : k = i
          · subst heq; exact ⟨b0, pid, fpt, ty, hb0, hp, hfpt, hty, beq_iff_eq.mp h.1⟩
          · exact checkFuncTypeParamsAt_spec h.2 k (by omega) hlt
        · cases h
      · cases h
termination_by pc - i

private theorem funcLocalType_eq_allLocals {f : FunctionV2} {ft : FuncType}
    {extra : List ValType} {loc : UInt32} {vt : ValType}
    (hft : checkFuncType f ft = true)
    (h : funcLocalType f extra loc = some vt) :
    (ft.params ++ extra)[loc.toNat]? = some vt := by
  unfold checkFuncType at hft
  cases hb0 : f.blocks[0]? with
  | none => simp [hb0] at hft
  | some b0 =>
      simp only [hb0] at hft
      by_cases hlen : (b0.params.length != f.paramCount || ft.params.length != f.paramCount) = true
      · simp [hlen] at hft
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hft
        have hftLen : ft.params.length = f.paramCount := by
          have : ¬(b0.params.length != f.paramCount || ft.params.length != f.paramCount) = true := hlen
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
          exact this.2
        unfold funcLocalType at h
        by_cases hlt : loc.toNat < f.paramCount
        · simp only [hlt, ↓reduceIte, hb0] at h
          cases hp : b0.params[loc.toNat]? with
          | none => simp [hp] at h
          | some pid =>
              simp only [hp] at h
              obtain ⟨b0', pid', fpt, ty, hb0', hp', hfpt, hty, hfptEq⟩ :=
                checkFuncTypeParamsAt_spec hft.1 loc.toNat (Nat.zero_le _) hlt
              rw [hb0] at hb0'; cases hb0'; rw [hp] at hp'; cases hp'
              rw [hty] at h
              simp only [Option.map_some] at h
              cases h
              rw [List.getElem?_append_left (by omega), hfpt, hfptEq]
        · simp only [hlt, ↓reduceIte] at h
          rw [List.getElem?_append_right (by omega), hftLen]
          exact h

private theorem checkFuncSigsAt_spec {opt : ModuleV2} {wm : Module} {i n : Nat}
    (h : checkFuncSigsAt opt wm i n = true) :
    ∀ k, i ≤ k → k < n →
      ∃ f ft, k < 2 ^ 32 ∧ wm.funcs[k]? = some (UInt32.ofNat k) ∧
        opt.functions[k]? = some f ∧ wm.types[k]? = some ft ∧ checkFuncType f ft = true := by
  intro k hle hlt
  rw [checkFuncSigsAt_unfold] at h
  by_cases hge : i ≥ n
  · omega
  · simp only [hge, ↓reduceIte] at h
    cases hfidx : wm.funcs[i]? with
    | none => simp [hfidx] at h
    | some fidx =>
        cases hf : opt.functions[i]? with
        | none => simp [hfidx, hf] at h
        | some f =>
            cases hft : wm.types[i]? with
            | none => simp [hfidx, hf, hft] at h
            | some ft =>
                simp only [hfidx, hf, hft] at h
                by_cases hbad : (fidx.toNat != i || !checkFuncType f ft) = true
                · simp [hbad] at h
                · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases heq : k = i
                  · subst heq
                    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq,
                      Bool.not_eq_false'] at hbad
                    have hk32 : k < 2 ^ 32 := by rw [← hbad.1]; exact fidx.toBitVec.isLt
                    have hfidxEq : fidx = UInt32.ofNat k := by
                      apply u32_eq_of_toNat
                      rw [hbad.1]; change k = k % 2 ^ 32
                      symm; exact Nat.mod_eq_of_lt hk32
                    exact ⟨f, ft, hk32, by rw [hfidx, hfidxEq], hf, hft, hbad.2⟩
                  · exact checkFuncSigsAt_spec h k (by omega) hlt
termination_by n - i

private theorem checkFunctionsAt_spec {opt : ModuleV2} {plan : WasmV2Plan} {wm : Module}
    {fi n : Nat} (h : checkFunctionsAt opt plan wm fi n = true) :
    ∀ k, fi ≤ k → k < n →
      ∃ f fp cb, opt.functions[k]? = some f ∧ plan.funcs[k]? = some fp ∧
        wm.codes[k]? = some cb ∧ checkFunctionBool opt f fp cb = true := by
  intro k hle hlt
  rw [checkFunctionsAt_unfold] at h
  by_cases hge : fi ≥ n
  · omega
  · simp only [hge, ↓reduceIte] at h
    cases hf : opt.functions[fi]? with
    | none => simp [hf] at h
    | some f =>
        cases hfp : plan.funcs[fi]? with
        | none => simp [hf, hfp] at h
        | some fp =>
            cases hcb : wm.codes[fi]? with
            | none => simp [hf, hfp, hcb] at h
            | some cb =>
                simp only [hf, hfp, hcb] at h
                split at h
                · by_cases heq : k = fi
                  · subst heq; exact ⟨f, fp, cb, hf, hfp, hcb, ‹_›⟩
                  · exact checkFunctionsAt_spec h k (by omega) hlt
                · cases h
termination_by n - fi

/-! ## Section 5: `structureBody` & `validateSInstrs` Helper Lemmas -/

private theorem execPlainOp_pushVal_next (st : ExecState) (ins : Instr) (v : WasmVal)
    (h : execPlainOp st ins = .next (pushVal st v)) :
    execPlainOp st ins = .next (pushVal st v) := h

private theorem execSInstrs_plain_ok {funcs : List FuncInstance} {st st' : ExecState}
    {i : Instr} {rest : List SInstr} {f : Nat}
    (hnoCall : match i with | .call _ => False | _ => True)
    (hp : execPlainOp st i = .next st') :
    execSInstrs funcs (f + 1) st (.plain i :: rest) = execSInstrs funcs f st' rest := by
  cases i <;> simp [execSInstrs] at hnoCall ⊢
  all_goals simp [hp]

private theorem execSInstrs_plain_term {funcs : List FuncInstance} {st : ExecState}
    {i : Instr} {rest : List SInstr} {r : CtrlResult} {f : Nat}
    (hnoCall : match i with | .call _ => False | _ => True)
    (hp : execPlainOp st i = r)
    (hr : ∀ s, r ≠ .next s) :
    execSInstrs funcs (f + 1) st (.plain i :: rest) = r := by
  cases i <;> simp [execSInstrs] at hnoCall ⊢
  all_goals (rw [hp]; cases r <;> simp_all)

private theorem popExpect_some_of_unreach_false {st : ValidState} {t : ValType}
    (hu : st.unreachable = false) :
    popExpect { stack := t :: st.stack, unreachable := false } t = some st := by
  cases st; simp_all [popExpect]

private theorem popExpect_some_head {s : List ValType} {t : ValType} :
    popExpect { stack := t :: s, unreachable := false } t = some { stack := s, unreachable := false } := by
  simp [popExpect]

private theorem popExpectList_append {s : List ValType} {xs ys : List ValType} :
    popExpectList { stack := ys.reverse ++ xs.reverse ++ s, unreachable := false } (xs ++ ys) =
      some { stack := s, unreachable := false } := by
  unfold popExpectList
  rw [List.reverse_append]
  have hrev : ∀ (zs : List ValType) (t : List ValType),
      popExpectListRev { stack := zs ++ t, unreachable := false } zs =
        some { stack := t, unreachable := false } := by
    intro zs
    induction zs with
    | nil => intro t; rfl
    | cons z zs ih =>
        intro t
        simp [popExpectListRev, popExpect, ih t]
  have h := hrev (ys.reverse ++ xs.reverse) s
  simpa [List.append_assoc] using h

private theorem popExpectList_exact {s : List ValType} {xs : List ValType} :
    popExpectList { stack := xs.reverse ++ s, unreachable := false } xs =
      some { stack := s, unreachable := false } := by
  have := popExpectList_append (s := s) (xs := xs) (ys := [])
  simpa using this

private theorem validateSInstrs_append {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {st st1 st2 : ValidState} {s1 s2 : List SInstr}
    (h1 : validateSInstrs m locals labels retTys st s1 = some st1)
    (h2 : validateSInstrs m locals labels retTys st1 s2 = some st2) :
    validateSInstrs m locals labels retTys st (s1 ++ s2) = some st2 := by
  induction s1 generalizing st with
  | nil => simp [validateSInstrs] at h1; subst h1; exact h2
  | cons x xs ih =>
      simp only [List.cons_append, validateSInstrs] at h1 ⊢
      cases hx : validateSInstr m locals labels retTys st x with
      | none => simp [hx] at h1
      | some st' => simp only [hx] at h1 ⊢; exact ih h1

private theorem validate_load_instr {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {ins : Instr} {w : MemWidth} {s d : Bool}
    (hmem : !m.memories.isEmpty = true)
    (hm : matchesLoadInstr ins w s d = true) :
    validatePlain m locals labels retTys { stack := [.i32], unreachable := false } ins =
      some { stack := [if d then .i64 else .i32], unreachable := false } := by
  have hmemf : m.memories.isEmpty = false := by simpa using hmem
  cases d <;> cases w <;> cases s <;> cases ins <;>
    simp [matchesLoadInstr, memargMatches, memWidthAlignLog2] at hm
  all_goals
    simp [validatePlain, memOpMaxAlignLog2, hmemf, hm, popExpect, pushList]

private theorem validate_store_instr {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {ins : Instr} {w : MemWidth} {v : Bool}
    (hmem : !m.memories.isEmpty = true)
    (hm : matchesStoreInstr ins w v = true) :
    validatePlain m locals labels retTys
      { stack := [if v then .i64 else .i32, .i32], unreachable := false } ins =
      some { stack := [], unreachable := false } := by
  have hmemf : m.memories.isEmpty = false := by simpa using hmem
  cases v <;> cases w <;> cases ins <;>
    simp [matchesStoreInstr, memargMatches, memWidthAlignLog2] at hm
  all_goals
    simp [validatePlain, memOpMaxAlignLog2, hmemf, hm, popExpectList, popExpectListRev, popExpect]

private theorem validate_i32_binop {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {ins : Instr} {op : BinOpV2} (hm : matchesI32BinOp ins op = true) :
    validatePlain m locals labels retTys { stack := [.i32, .i32], unreachable := false } ins =
      some { stack := [.i32], unreachable := false } := by
  cases op <;> cases ins <;> simp [matchesI32BinOp] at hm
  all_goals simp [validatePlain, popExpectList, popExpectListRev, popExpect, pushList]

private theorem validate_i64_binop {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {ins : Instr} {op : BinOpV2} (hm : matchesI64BinOp ins op = true) :
    validatePlain m locals labels retTys { stack := [.i64, .i64], unreachable := false } ins =
      some { stack := [if op.isComparison then .i32 else .i64], unreachable := false } := by
  cases op <;> cases ins <;> simp [matchesI64BinOp] at hm
  all_goals simp [validatePlain, BinOpV2.isComparison, popExpectList, popExpectListRev, popExpect, pushList]


/-! ## Section 6: Canonical Dispatcher Structure & `validateWasmV2_valid_module` -/

private theorem popExpect_frame {s t rest : List ValType} {x : ValType}
    (h : popExpect { stack := s, unreachable := false } x = some { stack := t, unreachable := false }) :
    popExpect { stack := s ++ rest, unreachable := false } x =
      some { stack := t ++ rest, unreachable := false } := by
  cases s with
  | nil => simp [popExpect] at h
  | cons a as =>
      simp only [popExpect, Bool.false_eq_true, ↓reduceIte, List.cons_append] at h ⊢
      by_cases heq : (a == x) = true
      · simp only [heq, ↓reduceIte] at h ⊢; cases h; rfl
      · simp [heq] at h

private theorem popExpectListRev_frame {s t rest : List ValType} {xs : List ValType}
    (h : popExpectListRev { stack := s, unreachable := false } xs =
      some { stack := t, unreachable := false }) :
    popExpectListRev { stack := s ++ rest, unreachable := false } xs =
      some { stack := t ++ rest, unreachable := false } := by
  induction xs generalizing s with
  | nil => simp [popExpectListRev] at h; subst h; rfl
  | cons x xs ih =>
      simp only [popExpectListRev] at h ⊢
      cases hx : popExpect { stack := s, unreachable := false } x with
      | none => simp [hx] at h
      | some st1 =>
          simp only [hx] at h
          have hu : st1.unreachable = false := by
            cases s <;> simp [popExpect] at hx
            rcases hx with ⟨_, rfl⟩; rfl
          cases st1 with
          | mk s1 u1 =>
              dsimp only at hu; subst hu
              rw [popExpect_frame hx]
              exact ih h

private theorem popExpectList_frame {s t rest : List ValType} {xs : List ValType}
    (h : popExpectList { stack := s, unreachable := false } xs =
      some { stack := t, unreachable := false }) :
    popExpectList { stack := s ++ rest, unreachable := false } xs =
      some { stack := t ++ rest, unreachable := false } :=
  popExpectListRev_frame h

private theorem validate_load_instr_s {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {ins : Instr} {w : MemWidth} {s d : Bool} {rest : List ValType}
    (hmem : !m.memories.isEmpty = true)
    (hm : matchesLoadInstr ins w s d = true) :
    validatePlain m locals labels retTys { stack := .i32 :: rest, unreachable := false } ins =
      some { stack := (if d then .i64 else .i32) :: rest, unreachable := false } := by
  have hmemf : m.memories.isEmpty = false := by simpa using hmem
  cases d <;> cases w <;> cases s <;> cases ins <;>
    simp [matchesLoadInstr, memargMatches, memWidthAlignLog2] at hm
  all_goals
    simp [validatePlain, memOpMaxAlignLog2, hmemf, hm, popExpect, pushList]

private theorem validate_store_instr_s {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {ins : Instr} {w : MemWidth} {v : Bool} {rest : List ValType}
    (hmem : !m.memories.isEmpty = true)
    (hm : matchesStoreInstr ins w v = true) :
    validatePlain m locals labels retTys
      { stack := (if v then .i64 else .i32) :: .i32 :: rest, unreachable := false } ins =
      some { stack := rest, unreachable := false } := by
  have hmemf : m.memories.isEmpty = false := by simpa using hmem
  cases v <;> cases w <;> cases ins <;>
    simp [matchesStoreInstr, memargMatches, memWidthAlignLog2] at hm
  all_goals
    simp [validatePlain, memOpMaxAlignLog2, hmemf, hm, popExpectList, popExpectListRev, popExpect]

private theorem validate_i32_binop_s {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {ins : Instr} {op : BinOpV2} {rest : List ValType} (hm : matchesI32BinOp ins op = true) :
    validatePlain m locals labels retTys { stack := .i32 :: .i32 :: rest, unreachable := false } ins =
      some { stack := .i32 :: rest, unreachable := false } := by
  cases op <;> cases ins <;> simp [matchesI32BinOp] at hm
  all_goals simp [validatePlain, popExpectList, popExpectListRev, popExpect, pushList]

private theorem validate_i64_binop_s {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {ins : Instr} {op : BinOpV2} {rest : List ValType} (hm : matchesI64BinOp ins op = true) :
    validatePlain m locals labels retTys { stack := .i64 :: .i64 :: rest, unreachable := false } ins =
      some { stack := (if op.isComparison then .i32 else .i64) :: rest, unreachable := false } := by
  cases op <;> cases ins <;> simp [matchesI64BinOp] at hm
  all_goals simp [validatePlain, BinOpV2.isComparison, popExpectList, popExpectListRev, popExpect, pushList]

private theorem validateSInstrs_plain_cons {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {st st1 : ValidState} {i : Instr} {rest : List SInstr}
    (hi : validatePlain m locals labels retTys st i = some st1) :
    validateSInstrs m locals labels retTys st (.plain i :: rest) =
      validateSInstrs m locals labels retTys st1 rest := by
  simp [validateSInstrs, validateSInstr, hi]

private theorem validateSInstrs_map_append {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {st st1 st2 : ValidState} {xs ys : List Instr}
    (h1 : validateSInstrs m locals labels retTys st (xs.map .plain) = some st1)
    (h2 : validateSInstrs m locals labels retTys st1 (ys.map .plain) = some st2) :
    validateSInstrs m locals labels retTys st ((xs ++ ys).map .plain) = some st2 := by
  rw [List.map_append]; exact validateSInstrs_append h1 h2

private theorem validatePlain_localGet {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {loc : UInt32} {vt : ValType} {s : List ValType}
    (hloc : locals[loc.toNat]? = some vt) :
    validatePlain m locals labels retTys { stack := s, unreachable := false } (.localGet loc) =
      some { stack := vt :: s, unreachable := false } := by
  simp [validatePlain, hloc, pushList]

private theorem validatePlain_localSet {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {loc : UInt32} {vt : ValType} {s : List ValType}
    (hloc : locals[loc.toNat]? = some vt) :
    validatePlain m locals labels retTys { stack := vt :: s, unreachable := false } (.localSet loc) =
      some { stack := s, unreachable := false } := by
  simp [validatePlain, hloc, popExpect]

private theorem validateSInstrs_i32Mask {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {mask : UInt32} {s : List ValType} :
    validateSInstrs m locals labels retTys { stack := .i32 :: s, unreachable := false }
      ([.i32Const mask, .i32And].map SInstr.plain) =
      some { stack := .i32 :: s, unreachable := false } := by
  simp [validateSInstrs, validateSInstr, validatePlain, popExpectList, popExpectListRev,
    popExpect, pushList]

private theorem expectI32SextFromBits_spec {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {body : List Instr} {p1 p2 : Nat} {w : Nat} {s : List ValType}
    (hp1 : p1 ≤ body.length)
    (h : expectI32SextFromBits body p1 w = some p2) :
    ∃ seg, MatchesAt body p1 p2 seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      validateSInstrs m locals labels retTys { stack := .i32 :: s, unreachable := false }
        (seg.map SInstr.plain) = some { stack := .i32 :: s, unreachable := false } := by
  unfold expectI32SextFromBits at h
  by_cases hw32 : (w == 32) = true
  · simp only [hw32, ↓reduceIte] at h; cases h
    exact ⟨[], MatchesAt.refl body p1 hp1, by simp, by simp [validateSInstrs]⟩
  · simp only [hw32, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hw : (w == 16 || w == 8) = true
    · simp only [hw, ↓reduceIte] at h
      simp only [beq_iff_eq] at h
      cases hq1 : expectI32Const body p1 (if w = 16 then 16 else 24) with
      | none => simp [hq1] at h
      | some q1 =>
          simp only [hq1] at h
          cases hq2 : expectInstr body q1 with
          | none => simp [hq2] at h
          | some pr2 =>
              rcases pr2 with ⟨ins2, q2⟩; simp only [hq2] at h
              cases ins2 <;> simp at h
              cases hq3 : expectI32Const body q2 (if w = 16 then 16 else 24) with
              | none => simp [hq3] at h
              | some q3 =>
                  simp only [hq3] at h
                  cases hq4 : expectInstr body q3 with
                  | none => simp [hq4] at h
                  | some pr4 =>
                      rcases pr4 with ⟨ins4, q4⟩; simp only [hq4] at h
                      cases ins4 <;> simp at h
                      subst h
                      have hm := (((MatchesAt_of_expectI32Const hq1).trans
                        (MatchesAt_of_expectInstr hq2)).trans
                        (MatchesAt_of_expectI32Const hq3)).trans
                        (MatchesAt_of_expectInstr hq4)
                      refine ⟨_, hm, ?_, ?_⟩
                      · intro i hi; simp at hi
                        rcases hi with rfl | rfl | rfl | rfl <;> simp [IsPlain]
                      · simp [validateSInstrs, validateSInstr, validatePlain, popExpectList,
                          popExpectListRev, popExpect, pushList]
    · simp [hw] at h

private theorem checkNarrowBinaryOps_spec {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {body : List Instr} {pos np : Nat} {lLoc rLoc : UInt32}
    {op : BinOpV2} {opTy : IntTy} {s : List ValType}
    (hl : locals[lLoc.toNat]? = some .i32)
    (hr : locals[rLoc.toNat]? = some .i32)
    (h : checkNarrowBinaryOps body pos lLoc rLoc op opTy = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      validateSInstrs m locals labels retTys { stack := s, unreachable := false }
        (seg.map SInstr.plain) = some { stack := .i32 :: s, unreachable := false } := by
  unfold checkNarrowBinaryOps at h
  cases op with
  | add | sub =>
      dsimp only at h
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectLocalGet body p1 rLoc with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectInstr body p2 with
              | none => simp [h3] at h
              | some pr3 =>
                  rcases pr3 with ⟨ins, p3⟩; simp only [h3] at h
                  split at h
                  · rename_i hmop
                    have hm4 := MatchesAt_of_expectI32Mask h
                    have hm := (((MatchesAt_of_expectLocalGet h1).trans
                      (MatchesAt_of_expectLocalGet h2)).trans
                      (MatchesAt_of_expectInstr h3)).trans hm4
                    refine ⟨_, hm, ?_, ?_⟩
                    · apply IsPlain_append (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl; exact trivial; exact trivial; exact IsPlain_of_matchesI32BinOp hmop)
                      intro i hi; simp at hi; rcases hi with rfl | rfl <;> trivial
                    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
                      rw [validateSInstrs_plain_cons (validatePlain_localGet hl),
                          validateSInstrs_plain_cons (validatePlain_localGet hr),
                          validateSInstrs_plain_cons (validate_i32_binop_s hmop)]
                      exact validateSInstrs_i32Mask
                  · cases h
  | and | or | xor | eq | ne | ltU | leU | gtU | geU =>
      dsimp only at h
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectLocalGet body p1 rLoc with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectInstr body p2 with
              | none => simp [h3] at h
              | some pr3 =>
                  rcases pr3 with ⟨ins, p3⟩; simp only [h3] at h
                  split at h
                  · rename_i hmop; cases h
                    have hm := ((MatchesAt_of_expectLocalGet h1).trans
                      (MatchesAt_of_expectLocalGet h2)).trans (MatchesAt_of_expectInstr h3)
                    refine ⟨_, hm, ?_, ?_⟩
                    · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl
                      · trivial
                      · trivial
                      · exact IsPlain_of_matchesI32BinOp hmop
                    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
                      rw [validateSInstrs_plain_cons (validatePlain_localGet hl),
                          validateSInstrs_plain_cons (validatePlain_localGet hr),
                          validateSInstrs_plain_cons (validate_i32_binop_s hmop)]; rfl
                  · cases h
  | shl =>
      dsimp only at h
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectLocalGet body p1 rLoc with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectI32Mask body p2 opTy.shiftMask with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  cases h4 : expectInstr body p3 with
                  | none => simp [h4] at h
                  | some pr4 =>
                      rcases pr4 with ⟨ins, p4⟩; simp only [h4] at h
                      cases ins <;> simp at h
                      have hm1 := MatchesAt_of_expectLocalGet h1
                      have hm2 := MatchesAt_of_expectLocalGet h2
                      have hm3 := MatchesAt_of_expectI32Mask h3
                      have hm4 := MatchesAt_of_expectInstr h4
                      have hm5 := MatchesAt_of_expectI32Mask h
                      refine ⟨_, (((hm1.trans hm2).trans hm3).trans hm4).trans hm5, ?_, ?_⟩
                      · intro i hi; simp at hi
                        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
                      · simp [validateSInstrs, validateSInstr, validatePlain, hl, hr,
                          pushList, popExpectList, popExpectListRev, popExpect]
  | shrU =>
      dsimp only at h
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectLocalGet body p1 rLoc with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectI32Mask body p2 opTy.shiftMask with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  cases h4 : expectInstr body p3 with
                  | none => simp [h4] at h
                  | some pr4 =>
                      rcases pr4 with ⟨ins, p4⟩; simp only [h4] at h
                      cases ins <;> simp at h
                      subst h
                      have hm1 := MatchesAt_of_expectLocalGet h1
                      have hm2 := MatchesAt_of_expectLocalGet h2
                      have hm3 := MatchesAt_of_expectI32Mask h3
                      have hm4 := MatchesAt_of_expectInstr h4
                      refine ⟨_, ((hm1.trans hm2).trans hm3).trans hm4, ?_, ?_⟩
                      · intro i hi; simp at hi
                        rcases hi with rfl | rfl | rfl | rfl | rfl <;> trivial
                      · simp [validateSInstrs, validateSInstr, validatePlain, hl, hr,
                          pushList, popExpectList, popExpectListRev, popExpect]
  | shrS =>
      dsimp only at h
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          have hm1 := MatchesAt_of_expectLocalGet h1
          cases h2 : expectI32SextFromBits body p1 opTy.bitWidth with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              obtain ⟨s2, hm2, hp2, hv2⟩ := expectI32SextFromBits_spec (m := m) (locals := locals)
                (labels := labels) (retTys := retTys) (s := s) hm1.2.1 h2
              cases h3 : expectLocalGet body p2 rLoc with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  cases h4 : expectI32Mask body p3 opTy.shiftMask with
                  | none => simp [h4] at h
                  | some p4 =>
                      simp only [h4] at h
                      cases h5 : expectInstr body p4 with
                      | none => simp [h5] at h
                      | some pr5 =>
                          rcases pr5 with ⟨ins, p5⟩; simp only [h5] at h
                          cases ins <;> simp at h
                          have hm3 := MatchesAt_of_expectLocalGet h3
                          have hm4 := MatchesAt_of_expectI32Mask h4
                          have hm5 := MatchesAt_of_expectInstr h5
                          have hm6 := MatchesAt_of_expectI32Mask h
                          refine ⟨_, ((((hm1.trans hm2).trans hm3).trans hm4).trans hm5).trans hm6, ?_, ?_⟩
                          · apply IsPlain_append
                            · apply IsPlain_append
                              · apply IsPlain_append
                                · apply IsPlain_append
                                  · apply IsPlain_append
                                    · intro i hi; simp at hi; subst hi; trivial
                                    · exact hp2
                                  · intro i hi; simp at hi; subst hi; trivial
                                · intro i hi; simp at hi; rcases hi with rfl | rfl <;> trivial
                              · intro i hi; simp at hi; subst hi; trivial
                            · intro i hi; simp at hi; rcases hi with rfl | rfl <;> trivial
                          · have hv1 : validateSInstrs m locals labels retTys
                                { stack := s, unreachable := false } ([.localGet lLoc].map .plain) =
                                some { stack := .i32 :: s, unreachable := false } := by
                              simp [validateSInstrs, validateSInstr, validatePlain, hl, pushList]
                            have hv3 : validateSInstrs m locals labels retTys
                                { stack := .i32 :: s, unreachable := false } ([.localGet rLoc].map .plain) =
                                some { stack := .i32 :: .i32 :: s, unreachable := false } := by
                              simp [validateSInstrs, validateSInstr, validatePlain, hr, pushList]
                            have hv456 : validateSInstrs m locals labels retTys
                                { stack := .i32 :: .i32 :: s, unreachable := false }
                                (([Instr.i32Const opTy.shiftMask, Instr.i32And, Instr.i32ShrS,
                                   Instr.i32Const opTy.mask.toUInt32, Instr.i32And]).map SInstr.plain) =
                                some { stack := .i32 :: s, unreachable := false } := by
                              simp [validateSInstrs, validateSInstr, validatePlain,
                                pushList, popExpectList, popExpectListRev, popExpect]
                            have h := validateSInstrs_map_append (validateSInstrs_map_append (validateSInstrs_map_append hv1 hv2) hv3) hv456
                            simpa [List.append_assoc] using h
  | ltS | leS | gtS | geS =>
      dsimp only at h
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          have hm1 := MatchesAt_of_expectLocalGet h1
          cases h2 : expectI32SextFromBits body p1 opTy.bitWidth with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              obtain ⟨s2, hm2, hp2, hv2⟩ := expectI32SextFromBits_spec (m := m) (locals := locals)
                (labels := labels) (retTys := retTys) (s := s) hm1.2.1 h2
              cases h3 : expectLocalGet body p2 rLoc with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  have hm3 := MatchesAt_of_expectLocalGet h3
                  cases h4 : expectI32SextFromBits body p3 opTy.bitWidth with
                  | none => simp [h4] at h
                  | some p4 =>
                      simp only [h4] at h
                      obtain ⟨s4, hm4, hp4, hv4⟩ := expectI32SextFromBits_spec (m := m) (locals := locals)
                        (labels := labels) (retTys := retTys) (s := .i32 :: s) hm3.2.1 h4
                      cases h5 : expectInstr body p4 with
                      | none => simp [h5] at h
                      | some pr5 =>
                          rcases pr5 with ⟨ins, p5⟩; simp only [h5] at h
                          split at h
                          · rename_i hmop; cases h
                            have hm5 := MatchesAt_of_expectInstr h5
                            refine ⟨_, (((hm1.trans hm2).trans hm3).trans hm4).trans hm5, ?_, ?_⟩
                            · apply IsPlain_append
                              · apply IsPlain_append
                                · apply IsPlain_append
                                  · apply IsPlain_append
                                    · intro i hi; simp at hi; subst hi; trivial
                                    · exact hp2
                                  · intro i hi; simp at hi; subst hi; trivial
                                · exact hp4
                              · intro i hi; simp at hi; subst hi; exact IsPlain_of_matchesI32BinOp hmop
                            · have hv1 : validateSInstrs m locals labels retTys
                                  { stack := s, unreachable := false } ([.localGet lLoc].map .plain) =
                                  some { stack := .i32 :: s, unreachable := false } := by
                                simp [validateSInstrs, validateSInstr, validatePlain, hl, pushList]
                              have hv3 : validateSInstrs m locals labels retTys
                                  { stack := .i32 :: s, unreachable := false } ([.localGet rLoc].map .plain) =
                                  some { stack := .i32 :: .i32 :: s, unreachable := false } := by
                                simp [validateSInstrs, validateSInstr, validatePlain, hr, pushList]
                              have hv5 : validateSInstrs m locals labels retTys
                                  { stack := .i32 :: .i32 :: s, unreachable := false } ([ins].map .plain) =
                                  some { stack := .i32 :: s, unreachable := false } := by
                                simp [validateSInstrs, validateSInstr, validate_i32_binop_s hmop]
                              exact validateSInstrs_map_append
                                (validateSInstrs_map_append
                                  (validateSInstrs_map_append (validateSInstrs_map_append hv1 hv2) hv3) hv4) hv5
                          · cases h

private theorem checkBinaryOps_spec {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {body : List Instr} {pos np : Nat} {lLoc rLoc : UInt32}
    {op : BinOpV2} {opTy : IntTy} {s : List ValType}
    (hl : locals[lLoc.toNat]? = some (wasmValType opTy))
    (hr : locals[rLoc.toNat]? = some (wasmValType opTy))
    (h : checkBinaryOps body pos lLoc rLoc op opTy = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      validateSInstrs m locals labels retTys { stack := s, unreachable := false }
        (seg.map SInstr.plain) =
        some { stack := wasmValType (op.resultTy opTy) :: s, unreachable := false } := by
  unfold checkBinaryOps at h
  by_cases h64 : opTy.is64 = true
  · simp only [h64, ↓reduceIte] at h
    have hl64 : locals[lLoc.toNat]? = some .i64 := by simpa [wasmValType, h64] using hl
    have hr64 : locals[rLoc.toNat]? = some .i64 := by simpa [wasmValType, h64] using hr
    have hres : wasmValType (op.resultTy opTy) = if op.isComparison then .i32 else .i64 := by
      cases op <;> simp only [wasmValType, BinOpV2.resultTy, BinOpV2.isComparison, h64, ↓reduceIte, Bool.false_eq_true] <;> rfl
    cases h1 : expectLocalGet body pos lLoc with
    | none => simp [h1] at h
    | some p1 =>
        simp only [h1] at h
        cases h2 : expectLocalGet body p1 rLoc with
        | none => simp [h2] at h
        | some p2 =>
            simp only [h2] at h
            cases h3 : expectInstr body p2 with
            | none => simp [h3] at h
            | some pr3 =>
                rcases pr3 with ⟨ins, p3⟩; simp only [h3] at h
                split at h
                · rename_i hmop; cases h
                  have hm := ((MatchesAt_of_expectLocalGet h1).trans
                    (MatchesAt_of_expectLocalGet h2)).trans (MatchesAt_of_expectInstr h3)
                  refine ⟨_, hm, ?_, ?_⟩
                  · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl
                    · trivial
                    · trivial
                    · exact IsPlain_of_matchesI64BinOp hmop
                  · rw [hres]
                    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
                    rw [validateSInstrs_plain_cons (validatePlain_localGet hl64),
                        validateSInstrs_plain_cons (validatePlain_localGet hr64),
                        validateSInstrs_plain_cons (validate_i64_binop_s hmop)]; rfl
                · cases h
  · simp only [h64, Bool.false_eq_true, ↓reduceIte] at h
    have hl32 : locals[lLoc.toNat]? = some .i32 := by
      simpa [wasmValType, show opTy.is64 = false by cases hb : opTy.is64 <;> simp_all] using hl
    have hr32 : locals[rLoc.toNat]? = some .i32 := by
      simpa [wasmValType, show opTy.is64 = false by cases hb : opTy.is64 <;> simp_all] using hr
    have hres : wasmValType (op.resultTy opTy) = .i32 := by
      have hf : opTy.is64 = false := by cases hb : opTy.is64 <;> simp_all
      cases op <;> simp only [wasmValType, BinOpV2.resultTy, BinOpV2.isComparison, hf, ↓reduceIte, Bool.false_eq_true] <;> rfl
    rw [hres]
    by_cases hw32 : (opTy.bitWidth == 32) = true
    · simp only [hw32, ↓reduceIte] at h
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectLocalGet body p1 rLoc with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectInstr body p2 with
              | none => simp [h3] at h
              | some pr3 =>
                  rcases pr3 with ⟨ins, p3⟩; simp only [h3] at h
                  split at h
                  · rename_i hmop; cases h
                    have hm := ((MatchesAt_of_expectLocalGet h1).trans
                      (MatchesAt_of_expectLocalGet h2)).trans (MatchesAt_of_expectInstr h3)
                    refine ⟨_, hm, ?_, ?_⟩
                    · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl
                      · trivial
                      · trivial
                      · exact IsPlain_of_matchesI32BinOp hmop
                    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
                      rw [validateSInstrs_plain_cons (validatePlain_localGet hl32),
                          validateSInstrs_plain_cons (validatePlain_localGet hr32),
                          validateSInstrs_plain_cons (validate_i32_binop_s hmop)]; rfl
                  · cases h
    · simp only [hw32, Bool.false_eq_true, ↓reduceIte] at h
      exact checkNarrowBinaryOps_spec hl32 hr32 h

private theorem checkCastOps_spec {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {body : List Instr} {pos np : Nat} {sLoc : UInt32}
    {op : CastOp} {srcTy dstTy : IntTy} {s : List ValType}
    (hs : locals[sLoc.toNat]? = some (wasmValType srcTy))
    (h : checkCastOps body pos sLoc op srcTy dstTy = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      validateSInstrs m locals labels retTys { stack := s, unreachable := false }
        (seg.map SInstr.plain) =
        some { stack := wasmValType dstTy :: s, unreachable := false } := by
  unfold checkCastOps at h
  cases h1 : expectLocalGet body pos sLoc with
  | none => simp [h1] at h
  | some p1 =>
      simp only [h1] at h
      have hm1 := MatchesAt_of_expectLocalGet h1
      have hv1 : validateSInstrs m locals labels retTys { stack := s, unreachable := false }
          ([.localGet sLoc].map SInstr.plain) =
          some { stack := wasmValType srcTy :: s, unreachable := false } := by
        simp [validateSInstrs, validateSInstr, validatePlain, hs, pushList]
      cases op with
      | bitcast =>
          dsimp only at h
          split at h; · cases h
          rename_i hsw; cases h
          have heq : wasmValType srcTy = wasmValType dstTy := by
            have : srcTy.bitWidth = dstTy.bitWidth := by simpa [bne_eq_false_iff_eq] using hsw
            unfold wasmValType; cases srcTy <;> cases dstTy <;> simp [IntTy.bitWidth, IntTy.is64] at this ⊢
          rw [← heq]; exact ⟨[.localGet sLoc], hm1, by simp [IsPlain], hv1⟩
      | trunc =>
          dsimp only at h
          split at h; · cases h
          rename_i hswgt
          have hd32 : dstTy.is64 = false := by
            have h64 : dstTy.bitWidth ≤ 64 := by cases dstTy <;> decide
            have hs64 : srcTy.bitWidth ≤ 64 := by cases srcTy <;> decide
            cases dstTy <;> cases srcTy <;> simp [IntTy.bitWidth, IntTy.is64] at hswgt ⊢
          have hdvt : wasmValType dstTy = .i32 := by simp [wasmValType, hd32]
          rw [hdvt]
          by_cases hs64 : (srcTy.bitWidth == 64) = true
          · have hst64 : wasmValType srcTy = .i64 := by
              cases srcTy <;> simp [IntTy.bitWidth, wasmValType, IntTy.is64] at hs64 ⊢
            simp only [hs64, ↓reduceIte] at h
            cases h2 : expectInstr body p1 with
            | none => simp [h2] at h
            | some pr2 =>
                rcases pr2 with ⟨ins2, p2⟩; simp only [h2] at h
                cases ins2 <;> simp at h
                have hm2 := MatchesAt_of_expectInstr h2
                have hv12 : validateSInstrs m locals labels retTys { stack := s, unreachable := false }
                    (([Instr.localGet sLoc, Instr.i32WrapI64]).map SInstr.plain) =
                    some { stack := .i32 :: s, unreachable := false } := by
                  rw [hst64] at hv1
                  exact validateSInstrs_map_append hv1
                    (by simp [validateSInstrs, validateSInstr, validatePlain, popExpect, pushList])
                by_cases hdw32 : dstTy.bitWidth < 32
                · simp only [hdw32, ↓reduceIte] at h
                  have hm3 := MatchesAt_of_expectI32Mask h
                  refine ⟨_, (hm1.trans hm2).trans hm3, ?_, ?_⟩
                  · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> trivial
                  · exact validateSInstrs_map_append hv12 validateSInstrs_i32Mask
                · simp only [hdw32, ↓reduceIte] at h; cases h
                  refine ⟨_, hm1.trans hm2, ?_, hv12⟩
                  · intro i hi; simp at hi; rcases hi with rfl | rfl <;> trivial
          · have hst32 : wasmValType srcTy = .i32 := by
              cases srcTy <;> simp [IntTy.bitWidth, wasmValType, IntTy.is64] at hs64 ⊢
            simp only [hs64, Bool.false_eq_true, ↓reduceIte] at h
            rw [hst32] at hv1
            by_cases hdw32 : dstTy.bitWidth < 32
            · simp only [hdw32, ↓reduceIte] at h
              have hm3 := MatchesAt_of_expectI32Mask h
              refine ⟨_, hm1.trans hm3, ?_, ?_⟩
              · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> trivial
              · exact validateSInstrs_map_append hv1 validateSInstrs_i32Mask
            · simp only [hdw32, ↓reduceIte] at h; cases h
              exact ⟨[.localGet sLoc], hm1, by simp [IsPlain], hv1⟩
      | zext =>
          dsimp only at h
          split at h; · cases h
          rename_i hswlt
          have hs32 : wasmValType srcTy = .i32 := by
            cases srcTy <;> cases dstTy <;> simp [IntTy.bitWidth, wasmValType, IntTy.is64] at hswlt ⊢
          rw [hs32] at hv1
          by_cases hd64 : (dstTy.bitWidth == 64) = true
          · have hdvt : wasmValType dstTy = .i64 := by
              cases dstTy <;> simp [IntTy.bitWidth, wasmValType, IntTy.is64] at hd64 ⊢
            simp only [hd64, ↓reduceIte] at h; rw [hdvt]
            cases h2 : expectInstr body p1 with
            | none => simp [h2] at h
            | some pr2 =>
                rcases pr2 with ⟨ins2, p2⟩; simp only [h2] at h
                cases ins2 <;> simp at h; subst h
                refine ⟨_, hm1.trans (MatchesAt_of_expectInstr h2), ?_, ?_⟩
                · intro i hi; simp at hi; rcases hi with rfl | rfl <;> trivial
                · exact validateSInstrs_map_append hv1
                    (by simp [validateSInstrs, validateSInstr, validatePlain, popExpect, pushList])
          · have hdvt : wasmValType dstTy = .i32 := by
              cases dstTy <;> simp [IntTy.bitWidth, wasmValType, IntTy.is64] at hd64 ⊢
            simp only [hd64, Bool.false_eq_true, ↓reduceIte] at h; cases h; rw [hdvt]
            exact ⟨[.localGet sLoc], hm1, by simp [IsPlain], hv1⟩
      | sext =>
          dsimp only at h
          split at h; · cases h
          rename_i hswlt
          have hs32 : wasmValType srcTy = .i32 := by
            cases srcTy <;> cases dstTy <;> simp [IntTy.bitWidth, wasmValType, IntTy.is64] at hswlt ⊢
          rw [hs32] at hv1
          have hstage : ∃ s2 p2, MatchesAt body p1 p2 s2 ∧ (∀ i ∈ s2, IsPlain i) ∧
              validateSInstrs m locals labels retTys { stack := .i32 :: s, unreachable := false }
                (s2.map SInstr.plain) = some { stack := .i32 :: s, unreachable := false } ∧
              (if dstTy.bitWidth == 64 then
                match expectInstr body p2 with
                | some (.i64ExtendI32S, np') => some np'
                | _ => none
               else if dstTy.bitWidth < 32 then expectI32Mask body p2 dstTy.mask.toUInt32
               else some p2) = some np := by
            by_cases hsw32 : srcTy.bitWidth < 32
            · simp only [hsw32, ↓reduceIte] at h
              cases h2 : expectI32SextFromBits body p1 srcTy.bitWidth with
              | none => simp [h2] at h
              | some p2 =>
                  simp only [h2] at h
                  obtain ⟨s2, hm2, hp2, hv2⟩ := expectI32SextFromBits_spec (m := m) (locals := locals)
                    (labels := labels) (retTys := retTys) (s := s) hm1.2.1 h2
                  exact ⟨s2, p2, hm2, hp2, hv2, h⟩
            · simp only [hsw32, ↓reduceIte] at h
              exact ⟨[], p1, MatchesAt.refl body p1 hm1.2.1, by simp, by simp [validateSInstrs], h⟩
          obtain ⟨s2, p2, hm2, hp2, hv2, hrest⟩ := hstage
          have hm12 := hm1.trans hm2
          have hv12 := validateSInstrs_map_append hv1 hv2
          have hp12 : ∀ i ∈ [.localGet sLoc] ++ s2, IsPlain i :=
            IsPlain_append (by intro i hi; simp at hi; subst hi; trivial) hp2
          by_cases hd64 : (dstTy.bitWidth == 64) = true
          · have hdvt : wasmValType dstTy = .i64 := by
              cases dstTy <;> simp [IntTy.bitWidth, wasmValType, IntTy.is64] at hd64 ⊢
            simp only [hd64, ↓reduceIte] at hrest; rw [hdvt]
            cases h3 : expectInstr body p2 with
            | none => simp [h3] at hrest
            | some pr3 =>
                rcases pr3 with ⟨ins3, p3⟩; simp only [h3] at hrest
                cases ins3 <;> simp at hrest; subst hrest
                refine ⟨_, hm12.trans (MatchesAt_of_expectInstr h3), ?_, ?_⟩
                · exact IsPlain_append hp12 (by intro i hi; simp at hi; subst hi; trivial)
                · exact validateSInstrs_map_append hv12
                    (by simp [validateSInstrs, validateSInstr, validatePlain, popExpect, pushList])
          · have hdvt : wasmValType dstTy = .i32 := by
              cases dstTy <;> simp [IntTy.bitWidth, wasmValType, IntTy.is64] at hd64 ⊢
            simp only [hd64, Bool.false_eq_true, ↓reduceIte] at hrest; rw [hdvt]
            by_cases hdw32 : dstTy.bitWidth < 32
            · simp only [hdw32, ↓reduceIte] at hrest
              have hm3 := MatchesAt_of_expectI32Mask hrest
              refine ⟨_, hm12.trans hm3, ?_, ?_⟩
              · exact IsPlain_append hp12 (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> trivial)
              · exact validateSInstrs_map_append hv12 validateSInstrs_i32Mask
            · simp only [hdw32, ↓reduceIte] at hrest; cases hrest
              exact ⟨_, hm12, hp12, hv12⟩

private theorem checkCallArgsGet_step_none {body : List Instr} {pos : Nat}
    {fp : WasmV2FuncPlan} {hold : List UInt32} {args : List Nat} {ai : Nat}
    (h : args[ai]? = none) :
    checkCallArgsGet body pos fp hold args ai = some pos := by
  rw [checkCallArgsGet_unfold]; split <;> simp_all

private theorem checkCallArgsGet_step_some {body : List Instr} {pos : Nat}
    {fp : WasmV2FuncPlan} {hold : List UInt32} {args : List Nat} {ai a : Nat}
    (h : args[ai]? = some a) :
    checkCallArgsGet body pos fp hold args ai =
      match checkHolding hold fp a with
      | none => none
      | some aLoc =>
          match expectLocalGet body pos aLoc with
          | none => none
          | some nextPos => checkCallArgsGet body nextPos fp hold args (ai + 1) := by
  rw [checkCallArgsGet_unfold]; split <;> simp_all
  cases checkHolding hold fp a with
  | none => rfl
  | some aLoc => cases expectLocalGet body pos aLoc <;> rfl

private theorem checkCallArgsGet_le {body : List Instr} {pos np : Nat}
    {fp : WasmV2FuncPlan} {hold : List UInt32} {args : List Nat} {ai : Nat}
    (h : checkCallArgsGet body pos fp hold args ai = some np) :
    pos ≤ np := by
  cases ha' : args[ai]? with
  | none => rw [checkCallArgsGet_step_none ha'] at h; cases h; exact Nat.le_refl _
  | some a' =>
      rw [checkCallArgsGet_step_some ha'] at h
      cases hch : checkHolding hold fp a' with
      | none => simp [hch] at h
      | some aLoc =>
          simp only [hch] at h
          cases hg' : expectLocalGet body pos aLoc with
          | none => simp [hg'] at h
          | some p' =>
              simp only [hg'] at h
              exact Nat.le_trans (MatchesAt_of_expectLocalGet hg').1 (checkCallArgsGet_le h)
termination_by args.length - ai
decreasing_by
  have := (List.getElem?_eq_some_iff.mp ha').1
  omega

private theorem checkCallArgsGet_spec {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {body : List Instr} {pos np : Nat} {f : FunctionV2} {fp : WasmV2FuncPlan}
    {hold : List UInt32} {args : List Nat} {ai : Nat}
    {argTys : List ValType} {s : List ValType}
    (hpos : pos ≤ body.length)
    (hvalLocs : ∀ (id : Nat) (ty : IntTy), f.valueTypes[id]? = some ty →
      ∃ loc, fp.valLocals[id]? = some loc ∧ locals[loc.toNat]? = some (wasmValType ty))
    (hargTys : (args.drop ai).length = argTys.length ∧
      ∀ k a vt, args[ai + k]? = some a → argTys[k]? = some vt →
        ∃ ty, f.valueTypes[a]? = some ty ∧ wasmValType ty = vt)
    (h : checkCallArgsGet body pos fp hold args ai = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      validateSInstrs m locals labels retTys { stack := s, unreachable := false }
        (seg.map SInstr.plain) =
        some { stack := argTys.reverse ++ s, unreachable := false } := by
  cases ha : args[ai]? with
  | none =>
      rw [checkCallArgsGet_step_none ha] at h; cases h
      have hdrop : args.drop ai = [] := List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp ha)
      have hnil : argTys = [] := by
        have := hargTys.1; rw [hdrop] at this; exact List.eq_nil_of_length_eq_zero this.symm
      subst hnil
      exact ⟨[], MatchesAt.refl body pos hpos, by simp, by simp [validateSInstrs]⟩
  | some a =>
      rw [checkCallArgsGet_step_some ha] at h
      cases hch : checkHolding hold fp a with
      | none => simp [hch] at h
      | some aLoc =>
          simp only [hch] at h
          cases hget : expectLocalGet body pos aLoc with
          | none => simp [hget] at h
          | some p1 =>
              simp only [hget] at h
              have hm1 := MatchesAt_of_expectLocalGet hget
              obtain ⟨hvl, _, _, _⟩ := checkHolding_spec hch
              have hdropCons : args.drop ai = a :: args.drop (ai + 1) := by
                have ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp ha
                rw [List.drop_eq_getElem_cons hlt, heq]
              cases argTys with
              | nil =>
                  have := hargTys.1; rw [hdropCons] at this; simp at this
              | cons vt vts =>
                  have hsub : (args.drop (ai + 1)).length = vts.length ∧
                      ∀ k a' vt', args[ai + 1 + k]? = some a' → vts[k]? = some vt' →
                        ∃ ty, f.valueTypes[a']? = some ty ∧ wasmValType ty = vt' := by
                    constructor
                    · have := hargTys.1; rw [hdropCons] at this; simp only [List.length_cons] at this; omega
                    · intro k a' vt' ha' hvt'
                      exact hargTys.2 (k + 1) a' vt' (by rwa [show ai + (k + 1) = ai + 1 + k by omega]) (by simpa using hvt')
                  obtain ⟨ty, hty, hvtEq⟩ := hargTys.2 0 a vt (by simpa using ha) (by simp)
                  obtain ⟨loc', hvl', hloc'⟩ := hvalLocs a ty hty
                  rw [hvl] at hvl'; cases hvl'
                  rw [hvtEq] at hloc'
                  obtain ⟨s2, hm2, hp2, hv2⟩ := checkCallArgsGet_spec (m := m) (locals := locals)
                    (labels := labels) (retTys := retTys) (s := vt :: s) hm1.2.1 hvalLocs hsub h
                  refine ⟨[.localGet aLoc] ++ s2, hm1.trans hm2,
                    IsPlain_append (by intro i hi; simp at hi; subst hi; trivial) hp2, ?_⟩
                  have hv1 : validateSInstrs m locals labels retTys { stack := s, unreachable := false }
                      ([.localGet aLoc].map SInstr.plain) =
                      some { stack := vt :: s, unreachable := false } := by
                    simp [validateSInstrs, validateSInstr, validatePlain, hloc', pushList]
                  simpa [List.reverse_cons, List.append_assoc] using validateSInstrs_map_append hv1 hv2
termination_by args.length - ai
decreasing_by
  have := (List.getElem?_eq_some_iff.mp ha).1
  omega



/-! ### Static Well-Typedness Extraction from `validateModuleV2` -/

private theorem validateBlockParams_len {n : Nat} {ps : List Nat} {g0 b0 g1 b1 : List Bool}
    (h : validateBlockParams n ps g0 b0 = some (g1, b1)) (hg : g0.length = n) (hb : b0.length = n) :
    g1.length = n ∧ b1.length = n := by
  induction ps generalizing g0 b0 with
  | nil => simp [validateBlockParams] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨hg, hb⟩
  | cons p ps ih =>
      simp only [validateBlockParams] at h
      by_cases hlen : (g0.length != n || b0.length != n) = true
      · simp [hlen] at h
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
        cases hg0 : g0[p]? with
        | none => simp [hg0] at h
        | some flag =>
            cases flag with
            | true => simp [hg0] at h
            | false => simp only [hg0] at h; exact ih h (by simp [hg]) (by simp [hb])

private theorem validateBlockInstrs_spec {m : ModuleV2} {f : FunctionV2}
    {instrs : List InstrV2} {g0 b0 g1 b1 : List Bool}
    (h : validateBlockInstrs m f instrs g0 b0 = some (g1, b1)) :
    (∀ dst ty val, .const dst ty val ∈ instrs → f.valueTypes[dst]? = some ty) ∧
    (∀ dst src, .copy dst src ∈ instrs →
      ∃ ty, f.valueTypes[dst]? = some ty ∧ f.valueTypes[src]? = some ty) ∧
    (∀ dst op opTy lhs rhs, .binary dst op opTy lhs rhs ∈ instrs →
      f.valueTypes[lhs]? = some opTy ∧ f.valueTypes[rhs]? = some opTy ∧
      f.valueTypes[dst]? = some (op.resultTy opTy)) ∧
    (∀ dst op srcTy dstTy src, .cast dst op srcTy dstTy src ∈ instrs →
      castOpValid op srcTy dstTy = true ∧ f.valueTypes[src]? = some srcTy ∧
      f.valueTypes[dst]? = some dstTy) ∧
    (∀ dst w s dstTy addr, .load dst w s dstTy addr ∈ instrs →
      m.memSize ≠ 0 ∧ f.valueTypes[addr]? = some .u32 ∧ f.valueTypes[dst]? = some dstTy) ∧
    (∀ w addr val, .store w addr val ∈ instrs →
      m.memSize ≠ 0 ∧ f.valueTypes[addr]? = some .u32 ∧ ∃ vt, f.valueTypes[val]? = some vt) ∧
    (∀ dst callee args, .call dst callee args ∈ instrs →
      ∃ cf cb0, m.functions[callee]? = some cf ∧ cf.blocks[0]? = some cb0 ∧
        args.length = cf.paramCount ∧ args.length = cb0.params.length ∧
        f.valueTypes[dst]? = some cf.retTy ∧
        ∀ (k a p : Nat), args[k]? = some a → cb0.params[k]? = some p →
          ∃ ty, f.valueTypes[a]? = some ty ∧ cf.valueTypes[p]? = some ty) := by
  induction instrs generalizing g0 b0 with
  | nil => simp
  | cons ins rest ih =>
      simp only [validateBlockInstrs] at h
      by_cases hlen : (g0.length != f.valueTypes.length || b0.length != f.valueTypes.length) = true
      · simp [hlen] at h
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
        cases ins with
        | const dst ty val =>
            dsimp only at h
            cases hg : g0[dst]? with
            | none => simp [hg] at h
            | some fg =>
                cases fg with
                | true => simp [hg] at h
                | false =>
                    cases hdt : f.valueTypes[dst]? with
                    | none => simp [hg, hdt] at h
                    | some dt =>
                        simp only [hg, hdt] at h
                        by_cases heq : (dt == ty) = true
                        · simp only [heq, ↓reduceIte] at h
                          have := ih h
                          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          · intro d t v hm; rcases List.mem_cons.mp hm with he | hm
                            · cases he; rwa [beq_iff_eq.mp heq] at hdt
                            · exact this.1 d t v hm
                          · intro d s hm; rcases List.mem_cons.mp hm with he | hm
                            · cases he
                            · exact this.2.1 d s hm
                          · intro d op ot l r hm; rcases List.mem_cons.mp hm with he | hm
                            · cases he
                            · exact this.2.2.1 d op ot l r hm
                          · intro d op st dt' s hm; rcases List.mem_cons.mp hm with he | hm
                            · cases he
                            · exact this.2.2.2.1 d op st dt' s hm
                          · intro d w s dt' a hm; rcases List.mem_cons.mp hm with he | hm
                            · cases he
                            · exact this.2.2.2.2.1 d w s dt' a hm
                          · intro w a v hm; rcases List.mem_cons.mp hm with he | hm
                            · cases he
                            · exact this.2.2.2.2.2.1 w a v hm
                          · intro d c as hm; rcases List.mem_cons.mp hm with he | hm
                            · cases he
                            · exact this.2.2.2.2.2.2 d c as hm
                        · simp [heq] at h
        | copy dst src =>
            dsimp only at h
            cases hg : g0[dst]? with
            | none => simp [hg] at h
            | some fg =>
                cases fg with
                | true => simp [hg] at h
                | false =>
                    cases hb : b0[src]? with
                    | none => simp [hg, hb] at h
                    | some fb =>
                        cases fb with
                        | false => simp [hg, hb] at h
                        | true =>
                            cases hdt : f.valueTypes[dst]? with
                            | none => simp [hg, hb, hdt] at h
                            | some dt =>
                                cases hst : f.valueTypes[src]? with
                                | none => simp [hg, hb, hdt, hst] at h
                                | some st =>
                                    simp only [hg, hb, hdt, hst] at h
                                    by_cases heq : (dt == st) = true
                                    · simp only [heq, ↓reduceIte] at h
                                      have := ih h
                                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                                      · intro d t v hm; exact this.1 d t v ((List.mem_cons.mp hm).resolve_left (by simp))
                                      · intro d s hm; rcases List.mem_cons.mp hm with he | hm
                                        · cases he; exact ⟨st, by rwa [beq_iff_eq.mp heq] at hdt, hst⟩
                                        · exact this.2.1 d s hm
                                      · intro d op ot l r hm; exact this.2.2.1 d op ot l r ((List.mem_cons.mp hm).resolve_left (by simp))
                                      · intro d op st' dt' s hm; exact this.2.2.2.1 d op st' dt' s ((List.mem_cons.mp hm).resolve_left (by simp))
                                      · intro d w s dt' a hm; exact this.2.2.2.2.1 d w s dt' a ((List.mem_cons.mp hm).resolve_left (by simp))
                                      · intro w a v hm; exact this.2.2.2.2.2.1 w a v ((List.mem_cons.mp hm).resolve_left (by simp))
                                      · intro d c as hm; exact this.2.2.2.2.2.2 d c as ((List.mem_cons.mp hm).resolve_left (by simp))
                                    · simp [heq] at h
        | binary dst op opTy lhs rhs =>
            dsimp only at h
            cases hg : g0[dst]? with
            | none => simp [hg] at h
            | some fg =>
                cases fg with
                | true => simp [hg] at h
                | false =>
                    cases hbl : b0[lhs]? with
                    | none => simp [hg, hbl] at h
                    | some fl =>
                        cases fl with
                        | false => simp [hg, hbl] at h
                        | true =>
                            cases hbr : b0[rhs]? with
                            | none => simp [hg, hbl, hbr] at h
                            | some fr =>
                                cases fr with
                                | false => simp [hg, hbl, hbr] at h
                                | true =>
                                    cases hdt : f.valueTypes[dst]? with
                                    | none => simp [hg, hbl, hbr, hdt] at h
                                    | some dt =>
                                        cases hlt : f.valueTypes[lhs]? with
                                        | none => simp [hg, hbl, hbr, hdt, hlt] at h
                                        | some lt =>
                                            cases hrt : f.valueTypes[rhs]? with
                                            | none => simp [hg, hbl, hbr, hdt, hlt, hrt] at h
                                            | some rt =>
                                                simp only [hg, hbl, hbr, hdt, hlt, hrt] at h
                                                by_cases hok : (lt == opTy && rt == opTy && dt == op.resultTy opTy) = true
                                                · simp only [hok, ↓reduceIte] at h
                                                  simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                                  have := ih h
                                                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                                                  · intro d t v hm; exact this.1 d t v ((List.mem_cons.mp hm).resolve_left (by simp))
                                                  · intro d s hm; exact this.2.1 d s ((List.mem_cons.mp hm).resolve_left (by simp))
                                                  · intro d op' ot l r hm; rcases List.mem_cons.mp hm with he | hm
                                                    · cases he; exact ⟨hok.1.1 ▸ hlt, hok.1.2 ▸ hrt, hok.2 ▸ hdt⟩
                                                    · exact this.2.2.1 d op' ot l r hm
                                                  · intro d op' st' dt' s hm; exact this.2.2.2.1 d op' st' dt' s ((List.mem_cons.mp hm).resolve_left (by simp))
                                                  · intro d w s dt' a hm; exact this.2.2.2.2.1 d w s dt' a ((List.mem_cons.mp hm).resolve_left (by simp))
                                                  · intro w a v hm; exact this.2.2.2.2.2.1 w a v ((List.mem_cons.mp hm).resolve_left (by simp))
                                                  · intro d c as hm; exact this.2.2.2.2.2.2 d c as ((List.mem_cons.mp hm).resolve_left (by simp))
                                                · simp [hok] at h
        | cast dst op srcTy dstTy src =>
            dsimp only at h
            cases hg : g0[dst]? with
            | none => simp [hg] at h
            | some fg =>
                cases fg with
                | true => simp [hg] at h
                | false =>
                    cases hb : b0[src]? with
                    | none => simp [hg, hb] at h
                    | some fb =>
                        cases fb with
                        | false => simp [hg, hb] at h
                        | true =>
                            cases hdt : f.valueTypes[dst]? with
                            | none => simp [hg, hb, hdt] at h
                            | some dt =>
                                cases hst : f.valueTypes[src]? with
                                | none => simp [hg, hb, hdt, hst] at h
                                | some st =>
                                    simp only [hg, hb, hdt, hst] at h
                                    by_cases hok : (castOpValid op srcTy dstTy && st == srcTy && dt == dstTy) = true
                                    · simp only [hok, ↓reduceIte] at h
                                      simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                      have := ih h
                                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                                      · intro d t v hm; exact this.1 d t v ((List.mem_cons.mp hm).resolve_left (by simp))
                                      · intro d s hm; exact this.2.1 d s ((List.mem_cons.mp hm).resolve_left (by simp))
                                      · intro d op' ot l r hm; exact this.2.2.1 d op' ot l r ((List.mem_cons.mp hm).resolve_left (by simp))
                                      · intro d op' st' dt' s hm; rcases List.mem_cons.mp hm with he | hm
                                        · cases he; exact ⟨hok.1.1, hok.1.2 ▸ hst, hok.2 ▸ hdt⟩
                                        · exact this.2.2.2.1 d op' st' dt' s hm
                                      · intro d w s dt' a hm; exact this.2.2.2.2.1 d w s dt' a ((List.mem_cons.mp hm).resolve_left (by simp))
                                      · intro w a v hm; exact this.2.2.2.2.2.1 w a v ((List.mem_cons.mp hm).resolve_left (by simp))
                                      · intro d c as hm; exact this.2.2.2.2.2.2 d c as ((List.mem_cons.mp hm).resolve_left (by simp))
                                    · simp [hok] at h
        | load dst w s dstTy addr =>
            dsimp only at h
            by_cases hmz : (m.memSize == 0) = true
            · simp [hmz] at h
            · simp only [hmz, Bool.false_eq_true, ↓reduceIte] at h
              cases hg : g0[dst]? with
              | none => simp [hg] at h
              | some fg =>
                  cases fg with
                  | true => simp [hg] at h
                  | false =>
                      cases hb : b0[addr]? with
                      | none => simp [hg, hb] at h
                      | some fb =>
                          cases fb with
                          | false => simp [hg, hb] at h
                          | true =>
                              cases hdt : f.valueTypes[dst]? with
                              | none => simp [hg, hb, hdt] at h
                              | some dt =>
                                  cases hat : f.valueTypes[addr]? with
                                  | none => simp [hg, hb, hdt, hat] at h
                                  | some aty =>
                                      simp only [hg, hb, hdt, hat] at h
                                      by_cases hok : (aty == .u32 && decide (w.bits ≤ dstTy.bitWidth) && dt == dstTy) = true
                                      · simp only [hok, ↓reduceIte] at h
                                        simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                        have := ih h
                                        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                                        · intro d t v hm; exact this.1 d t v ((List.mem_cons.mp hm).resolve_left (by simp))
                                        · intro d s' hm; exact this.2.1 d s' ((List.mem_cons.mp hm).resolve_left (by simp))
                                        · intro d op' ot l r hm; exact this.2.2.1 d op' ot l r ((List.mem_cons.mp hm).resolve_left (by simp))
                                        · intro d op' st' dt' s' hm; exact this.2.2.2.1 d op' st' dt' s' ((List.mem_cons.mp hm).resolve_left (by simp))
                                        · intro d w' s' dt' a hm; rcases List.mem_cons.mp hm with he | hm
                                          · cases he; exact ⟨by simpa [beq_eq_false_iff_ne] using hmz, hok.1.1 ▸ hat, hok.2 ▸ hdt⟩
                                          · exact this.2.2.2.2.1 d w' s' dt' a hm
                                        · intro w' a v hm; exact this.2.2.2.2.2.1 w' a v ((List.mem_cons.mp hm).resolve_left (by simp))
                                        · intro d c as hm; exact this.2.2.2.2.2.2 d c as ((List.mem_cons.mp hm).resolve_left (by simp))
                                      · simp [hok] at h
        | store w addr val =>
            dsimp only at h
            by_cases hmz : (m.memSize == 0) = true
            · simp [hmz] at h
            · simp only [hmz, Bool.false_eq_true, ↓reduceIte] at h
              cases ha : b0[addr]? with
              | none => simp [ha] at h
              | some fa =>
                  cases fa with
                  | false => simp [ha] at h
                  | true =>
                      cases hv : b0[val]? with
                      | none => simp [ha, hv] at h
                      | some fv =>
                          cases fv with
                          | false => simp [ha, hv] at h
                          | true =>
                              cases hat : f.valueTypes[addr]? with
                              | none => simp [ha, hv, hat] at h
                              | some aty =>
                                  cases hvt : f.valueTypes[val]? with
                                  | none => simp [ha, hv, hat, hvt] at h
                                  | some vty =>
                                      simp only [ha, hv, hat, hvt] at h
                                      by_cases hok : (aty == .u32 && decide (w.bits ≤ vty.bitWidth)) = true
                                      · simp only [hok, ↓reduceIte] at h
                                        simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                        have := ih h
                                        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                                        · intro d t v hm; exact this.1 d t v ((List.mem_cons.mp hm).resolve_left (by simp))
                                        · intro d s' hm; exact this.2.1 d s' ((List.mem_cons.mp hm).resolve_left (by simp))
                                        · intro d op' ot l r hm; exact this.2.2.1 d op' ot l r ((List.mem_cons.mp hm).resolve_left (by simp))
                                        · intro d op' st' dt' s' hm; exact this.2.2.2.1 d op' st' dt' s' ((List.mem_cons.mp hm).resolve_left (by simp))
                                        · intro d w' s' dt' a hm; exact this.2.2.2.2.1 d w' s' dt' a ((List.mem_cons.mp hm).resolve_left (by simp))
                                        · intro w' a v hm; rcases List.mem_cons.mp hm with he | hm
                                          · cases he; exact ⟨by simpa [beq_eq_false_iff_ne] using hmz, hok.1 ▸ hat, vty, hvt⟩
                                          · exact this.2.2.2.2.2.1 w' a v hm
                                        · intro d c as hm; exact this.2.2.2.2.2.2 d c as ((List.mem_cons.mp hm).resolve_left (by simp))
                                      · simp [hok] at h
        | call dst callee args =>
            dsimp only at h
            cases hg : g0[dst]? with
            | none => simp [hg] at h
            | some fg =>
                cases fg with
                | true => simp [hg] at h
                | false =>
                    simp only [hg] at h
                    by_cases hca : checkCallArgs m f b0 callee args dst = true
                    · simp only [hca, ↓reduceIte] at h
                      have := ih h
                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                      · intro d t v hm; exact this.1 d t v ((List.mem_cons.mp hm).resolve_left (by simp))
                      · intro d s' hm; exact this.2.1 d s' ((List.mem_cons.mp hm).resolve_left (by simp))
                      · intro d op' ot l r hm; exact this.2.2.1 d op' ot l r ((List.mem_cons.mp hm).resolve_left (by simp))
                      · intro d op' st' dt' s' hm; exact this.2.2.2.1 d op' st' dt' s' ((List.mem_cons.mp hm).resolve_left (by simp))
                      · intro d w' s' dt' a hm; exact this.2.2.2.2.1 d w' s' dt' a ((List.mem_cons.mp hm).resolve_left (by simp))
                      · intro w' a v hm; exact this.2.2.2.2.2.1 w' a v ((List.mem_cons.mp hm).resolve_left (by simp))
                      · intro d c as hm; rcases List.mem_cons.mp hm with he | hm
                        · cases he
                          unfold checkCallArgs at hca
                          cases hcf : m.functions[callee]? with
                          | none => simp [hcf] at hca
                          | some cf =>
                              cases hdt : f.valueTypes[dst]? with
                              | none => simp [hcf, hdt] at hca
                              | some dt =>
                                  simp only [hcf, hdt] at hca
                                  cases hcb0 : cf.blocks[0]? with
                                  | none => simp [hcb0] at hca
                                  | some cb0 =>
                                      simp only [hcb0, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hca
                                      rcases hca with ⟨⟨⟨hl1, hl2⟩, hret⟩, hall⟩
                                      refine ⟨cf, cb0, rfl, hcb0, hl1, hl2, by rw [← hret], ?_⟩
                                      intro k a p ha hp
                                      have hk1 := (List.getElem?_eq_some_iff.mp ha).1
                                      have hk2 := (List.getElem?_eq_some_iff.mp hp).1
                                      have hmem : (a, p) ∈ args.zip cb0.params := by
                                        rw [List.mem_iff_getElem]
                                        refine ⟨k, by simp; omega, ?_⟩
                                        have h1 : args[k] = a := by have := List.getElem?_eq_getElem hk1; rw [this] at ha; cases ha; rfl
                                        have h2 : cb0.params[k] = p := by have := List.getElem?_eq_getElem hk2; rw [this] at hp; cases hp; rfl
                                        simp [h1, h2]
                                      have hpair := hall (a, p) hmem
                                      cases hba : b0[a]? with
                                      | none => simp [hba] at hpair
                                      | some ba =>
                                          cases ba with
                                          | false => simp [hba] at hpair
                                          | true =>
                                              cases hta : f.valueTypes[a]? with
                                              | none => simp [hba, hta] at hpair
                                              | some ta =>
                                                  cases htp : cf.valueTypes[p]? with
                                                  | none => simp [hba, hta, htp] at hpair
                                                  | some tp =>
                                                      simp only [hba, hta, htp, beq_iff_eq] at hpair
                                                      exact ⟨ta, rfl, hpair ▸ rfl⟩
                        · exact this.2.2.2.2.2.2 d c as hm
                    · simp [hca] at h

private theorem validateFunctionV2_block_ok {m : ModuleV2} {f : FunctionV2}
    (h : validateFunctionV2 m f = true) :
    ∀ (bk : Nat) (blk : BlockV2), f.blocks[bk]? = some blk →
      ∃ defG, validateSingleBlockV2 m f blk defG = some (match validateSingleBlockV2 m f blk defG with | some g => g | none => []) ∧
        (∃ defG1 defB1 defG2 defB2,
          validateBlockParams f.valueTypes.length blk.params defG (List.replicate f.valueTypes.length false) = some (defG1, defB1) ∧
          validateBlockInstrs m f blk.instrs defG1 defB1 = some (defG2, defB2) ∧
          match blk.term with
          | .jump t args => checkEdgeArgs f defB2 t args = true
          | .brIf c tt ta et ea =>
              defB2[c]? = some true ∧ checkEdgeArgs f defB2 tt ta = true ∧ checkEdgeArgs f defB2 et ea = true
          | .ret v => defB2[v]? = some true ∧ f.valueTypes[v]? = some f.retTy
          | .trap => True) := by
  unfold validateFunctionV2 at h
  by_cases hbad : (!isValidAsciiName f.name || f.blocks.isEmpty) = true
  · simp [hbad] at h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    cases hb0 : f.blocks[0]? with
    | none => simp [hb0] at h
    | some b0 =>
        simp only [hb0] at h
        by_cases hpc : (b0.params.length != f.paramCount) = true
        · simp [hpc] at h
        · simp only [hpc, Bool.false_eq_true, ↓reduceIte] at h
          have hgo : ∀ (bs : List BlockV2) (defG : List Bool),
              validateFunctionV2.go m f bs defG = true →
              ∀ (k : Nat) (blk : BlockV2), bs[k]? = some blk →
                ∃ dG, validateSingleBlockV2 m f blk dG = some (match validateSingleBlockV2 m f blk dG with | some g => g | none => []) ∧
                  ∃ dG1 dB1 dG2 dB2,
                    validateBlockParams f.valueTypes.length blk.params dG (List.replicate f.valueTypes.length false) = some (dG1, dB1) ∧
                    validateBlockInstrs m f blk.instrs dG1 dB1 = some (dG2, dB2) ∧
                    match blk.term with
                    | .jump t args => checkEdgeArgs f dB2 t args = true
                    | .brIf c tt ta et ea =>
                        dB2[c]? = some true ∧ checkEdgeArgs f dB2 tt ta = true ∧ checkEdgeArgs f dB2 et ea = true
                    | .ret v => dB2[v]? = some true ∧ f.valueTypes[v]? = some f.retTy
                    | .trap => True := by
            intro bs
            induction bs with
            | nil => intro _ _ k _ hk; simp at hk
            | cons b bs ih =>
                intro dG hg k blk hk
                simp only [validateFunctionV2.go] at hg
                cases hs : validateSingleBlockV2 m f b dG with
                | none => simp [hs] at hg
                | some dG' =>
                    simp only [hs] at hg
                    cases k with
                    | zero =>
                        simp at hk; subst hk
                        unfold validateSingleBlockV2 at hs
                        cases hbp : validateBlockParams f.valueTypes.length b.params dG
                            (List.replicate f.valueTypes.length false) with
                        | none => simp [hbp] at hs
                        | some p1 =>
                            rcases p1 with ⟨dG1, dB1⟩; simp only [hbp] at hs
                            cases hbi : validateBlockInstrs m f b.instrs dG1 dB1 with
                            | none => simp [hbi] at hs
                            | some p2 =>
                                rcases p2 with ⟨dG2, dB2⟩; simp only [hbi] at hs
                                refine ⟨dG, by unfold validateSingleBlockV2; simp [hbp, hbi]; split at hs <;> simp_all,
                                  dG1, dB1, dG2, dB2, hbp, hbi, ?_⟩
                                cases ht : b.term <;> simp only [ht] at hs
                                · split at hs
                                  · assumption
                                  · cases hs
                                · split at hs
                                  · rename_i hok
                                    simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                    exact ⟨hok.1.1, hok.1.2, hok.2⟩
                                  · cases hs
                                · split at hs
                                  · rename_i hok
                                    simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                    exact ⟨hok.1, hok.2⟩
                                  · cases hs
                                · trivial
                    | succ k' => exact ih dG' hg k' blk (by simpa using hk)
          exact hgo f.blocks (List.replicate f.valueTypes.length false) h

private theorem checkEdgeArgs_types {f : FunctionV2} {defB : List Bool} {target : Nat}
    {args : List Nat} (h : checkEdgeArgs f defB target args = true) :
    ∃ tb, f.blocks[target]? = some tb ∧ args.length = tb.params.length ∧
      ∀ (k a p : Nat), args[k]? = some a → tb.params[k]? = some p →
        ∃ ty, f.valueTypes[a]? = some ty ∧ f.valueTypes[p]? = some ty := by
  unfold checkEdgeArgs at h
  cases htb : f.blocks[target]? with
  | none => simp [htb] at h
  | some tb =>
      simp only [htb, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      rcases h with ⟨hlen, hall⟩
      refine ⟨tb, rfl, hlen, fun k a p ha hp => ?_⟩
      have hk1 := (List.getElem?_eq_some_iff.mp ha).1
      have hk2 := (List.getElem?_eq_some_iff.mp hp).1
      have hmem : (a, p) ∈ args.zip tb.params := by
        rw [List.mem_iff_getElem]
        refine ⟨k, by simp; omega, ?_⟩
        have h1 : args[k] = a := by have := List.getElem?_eq_getElem hk1; rw [this] at ha; cases ha; rfl
        have h2 : tb.params[k] = p := by have := List.getElem?_eq_getElem hk2; rw [this] at hp; cases hp; rfl
        simp [h1, h2]
      have hpair := hall (a, p) hmem
      cases hba : defB[a]? with
      | none => simp [hba] at hpair
      | some ba =>
          cases ba with
          | false => simp [hba] at hpair
          | true =>
              cases hta : f.valueTypes[a]? with
              | none => simp [hba, hta] at hpair
              | some ta =>
                  cases htp : f.valueTypes[p]? with
                  | none => simp [hba, hta, htp] at hpair
                  | some tp =>
                      simp only [hba, hta, htp, beq_iff_eq] at hpair
                      exact ⟨ta, rfl, hpair ▸ rfl⟩

/-! ### `checkOneIrInstr`, `checkBlockInstrsAt`, `checkEdgeTransfer`, `checkBlock`, `checkBlocksAt` -/

private def IrInstrTyped (opt : ModuleV2) (f : FunctionV2) : InstrV2 → Prop
  | .const dst ty _ => f.valueTypes[dst]? = some ty
  | .copy dst src => ∃ ty, f.valueTypes[dst]? = some ty ∧ f.valueTypes[src]? = some ty
  | .binary dst op opTy lhs rhs =>
      f.valueTypes[lhs]? = some opTy ∧ f.valueTypes[rhs]? = some opTy ∧
      f.valueTypes[dst]? = some (op.resultTy opTy)
  | .cast dst op srcTy dstTy src =>
      castOpValid op srcTy dstTy = true ∧ f.valueTypes[src]? = some srcTy ∧
      f.valueTypes[dst]? = some dstTy
  | .load dst _ _ dstTy addr =>
      opt.memSize ≠ 0 ∧ f.valueTypes[addr]? = some .u32 ∧ f.valueTypes[dst]? = some dstTy
  | .store _ addr val =>
      opt.memSize ≠ 0 ∧ f.valueTypes[addr]? = some .u32 ∧ ∃ vt, f.valueTypes[val]? = some vt
  | .call dst callee args =>
      ∃ cf cb0, opt.functions[callee]? = some cf ∧ cf.blocks[0]? = some cb0 ∧
        args.length = cf.paramCount ∧ args.length = cb0.params.length ∧
        f.valueTypes[dst]? = some cf.retTy ∧
        ∀ (k a p : Nat), args[k]? = some a → cb0.params[k]? = some p →
          ∃ ty, f.valueTypes[a]? = some ty ∧ cf.valueTypes[p]? = some ty

private theorem checkOneIrInstr_spec {opt : ModuleV2} {wm : Module} {f : FunctionV2}
    {fp : WasmV2FuncPlan} {locals : List ValType} {labels : List (List ValType)}
    {retTys : List ValType} {hold hold' : List UInt32} {body : List Instr}
    {pos np : Nat} {ins : InstrV2}
    (hmemOk : opt.memSize ≠ 0 → !wm.memories.isEmpty = true)
    (hvalLocs : ∀ (id : Nat) (ty : IntTy), f.valueTypes[id]? = some ty →
      ∃ loc, fp.valLocals[id]? = some loc ∧ locals[loc.toNat]? = some (wasmValType ty))
    (hfuncSig : ∀ c cf, opt.functions[c]? = some cf →
      ∃ ft, moduleFuncType wm c = some ft ∧
        ft.results = [wasmValType cf.retTy] ∧
        ∀ cb0, cf.blocks[0]? = some cb0 →
          ft.params.length = cb0.params.length ∧
          ∀ (k p : Nat) (ty : IntTy), cb0.params[k]? = some p → cf.valueTypes[p]? = some ty →
            ft.params[k]? = some (wasmValType ty))
    (hins : IrInstrTyped opt f ins)
    (h : checkOneIrInstr opt f fp hold body pos ins = some (np, hold')) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      validateSInstrs wm locals labels retTys { stack := [], unreachable := false }
        (seg.map SInstr.plain) = some { stack := [], unreachable := false } := by
  cases ins with
  | const dst ty val =>
      unfold checkOneIrInstr at h; dsimp only at h
      cases hvl : valLoc fp dst with
      | none => simp [hvl] at h
      | some dLoc =>
          simp only [hvl] at h
          obtain ⟨dLoc', hvl', hdLoc⟩ := hvalLocs dst ty hins
          unfold valLoc at hvl; rw [hvl] at hvl'; cases hvl'
          have h1 : ∃ ci : Nat × Instr, (if ty.is64 then expectI64Const body pos (maskVal ty val)
              else expectI32Const body pos (maskVal ty val).toUInt32) =
              some (ci.1) ∧ MatchesAt body pos ci.1 [ci.2] ∧ IsPlain ci.2 ∧
              validatePlain wm locals labels retTys { stack := [], unreachable := false } ci.2 =
                some { stack := [wasmValType ty], unreachable := false } ∧
              match expectLocalSet body ci.1 dLoc with
              | none => False
              | some p2 => match setHolding hold dLoc (UInt32.ofNat dst) with
                  | none => False
                  | some h' => p2 = np ∧ h' = hold' := by
            by_cases h64 : ty.is64 = true
            · simp only [h64, ↓reduceIte] at h ⊢
              cases hp1 : expectI64Const body pos (maskVal ty val) with
              | none => simp [hp1] at h
              | some p1 =>
                  simp only [hp1] at h
                  refine ⟨(p1, .i64Const (maskVal ty val)), rfl, MatchesAt_of_expectI64Const hp1,
                    trivial, by simp [validatePlain, wasmValType, h64, pushList], ?_⟩
                  cases hp2 : expectLocalSet body p1 dLoc with
                  | none => simp [hp2] at h
                  | some p2 =>
                      simp only [hp2] at h
                      cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                      | none => simp [hsh] at h
                      | some h' => simp only [hsh] at h; cases h; exact ⟨rfl, rfl⟩
            · have hf : ty.is64 = false := by cases hb : ty.is64 <;> simp_all
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hp1 : expectI32Const body pos (maskVal ty val).toUInt32 with
              | none => simp [hp1] at h
              | some p1 =>
                  simp only [hp1] at h
                  refine ⟨(p1, .i32Const (maskVal ty val).toUInt32), rfl, MatchesAt_of_expectI32Const hp1,
                    trivial, by simp [validatePlain, wasmValType, hf, pushList], ?_⟩
                  cases hp2 : expectLocalSet body p1 dLoc with
                  | none => simp [hp2] at h
                  | some p2 =>
                      simp only [hp2] at h
                      cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                      | none => simp [hsh] at h
                      | some h' => simp only [hsh] at h; cases h; exact ⟨rfl, rfl⟩
          obtain ⟨⟨p1, ci⟩, _, hm1, hpl1, hv1, hrest⟩ := h1
          cases hp2 : expectLocalSet body p1 dLoc with
          | none => simp [hp2] at hrest
          | some p2 =>
              simp only [hp2] at hrest
              cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
              | none => simp [hsh] at hrest
              | some h' =>
                  simp only [hsh] at hrest; rcases hrest with ⟨rfl, _⟩
                  refine ⟨[ci, .localSet dLoc], hm1.trans (MatchesAt_of_expectLocalSet hp2), ?_, ?_⟩
                  · intro i hi; simp at hi; rcases hi with rfl | rfl; exact hpl1; trivial
                  · rw [List.map_cons, List.map_cons, List.map_nil,
                      validateSInstrs_plain_cons hv1,
                      validateSInstrs_plain_cons (validatePlain_localSet hdLoc)]; rfl
  | copy dst src =>
      obtain ⟨ty, hdt, hst⟩ := hins
      unfold checkOneIrInstr at h; dsimp only at h
      cases hcs : checkHolding hold fp src with
      | none => simp [hcs] at h
      | some sLoc =>
          cases hvd : valLoc fp dst with
          | none => simp [hcs, hvd] at h
          | some dLoc =>
              simp only [hcs, hvd] at h
              obtain ⟨hvs, _, _, _⟩ := checkHolding_spec hcs
              obtain ⟨sLoc', hvs', hsLoc⟩ := hvalLocs src ty hst
              rw [hvs] at hvs'; cases hvs'
              obtain ⟨dLoc', hvd', hdLoc⟩ := hvalLocs dst ty hdt
              unfold valLoc at hvd; rw [hvd] at hvd'; cases hvd'
              cases hp1 : expectLocalGet body pos sLoc with
              | none => simp [hp1] at h
              | some p1 =>
                  simp only [hp1] at h
                  cases hp2 : expectLocalSet body p1 dLoc with
                  | none => simp [hp2] at h
                  | some p2 =>
                      simp only [hp2] at h
                      cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                      | none => simp [hsh] at h
                      | some h' =>
                          simp only [hsh] at h; cases h
                          refine ⟨[.localGet sLoc, .localSet dLoc],
                            (MatchesAt_of_expectLocalGet hp1).trans (MatchesAt_of_expectLocalSet hp2),
                            by intro i hi; simp at hi; rcases hi with rfl | rfl <;> trivial, ?_⟩
                          rw [List.map_cons, List.map_cons, List.map_nil,
                            validateSInstrs_plain_cons (validatePlain_localGet hsLoc),
                            validateSInstrs_plain_cons (validatePlain_localSet hdLoc)]; rfl
  | binary dst op opTy lhs rhs =>
      obtain ⟨hlt, hrt, hdt⟩ := hins
      unfold checkOneIrInstr at h; dsimp only at h
      cases hcl : checkHolding hold fp lhs with
      | none => simp [hcl] at h
      | some lLoc =>
          cases hcr : checkHolding hold fp rhs with
          | none => simp [hcl, hcr] at h
          | some rLoc =>
              cases hvd : valLoc fp dst with
              | none => simp [hcl, hcr, hvd] at h
              | some dLoc =>
                  simp only [hcl, hcr, hvd] at h
                  obtain ⟨hvl, _, _, _⟩ := checkHolding_spec hcl
                  obtain ⟨hvr, _, _, _⟩ := checkHolding_spec hcr
                  obtain ⟨lLoc', hvl', hlLoc⟩ := hvalLocs lhs opTy hlt
                  rw [hvl] at hvl'; cases hvl'
                  obtain ⟨rLoc', hvr', hrLoc⟩ := hvalLocs rhs opTy hrt
                  rw [hvr] at hvr'; cases hvr'
                  obtain ⟨dLoc', hvd', hdLoc⟩ := hvalLocs dst (op.resultTy opTy) hdt
                  unfold valLoc at hvd; rw [hvd] at hvd'; cases hvd'
                  cases hcb : checkBinaryOps body pos lLoc rLoc op opTy with
                  | none => simp [hcb] at h
                  | some p1 =>
                      simp only [hcb] at h
                      cases hp2 : expectLocalSet body p1 dLoc with
                      | none => simp [hp2] at h
                      | some p2 =>
                          simp only [hp2] at h
                          cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                          | none => simp [hsh] at h
                          | some h' =>
                              simp only [hsh] at h; cases h
                              obtain ⟨s1, hm1, hp1, hv1⟩ := checkBinaryOps_spec (m := wm) (locals := locals)
                                (labels := labels) (retTys := retTys) (s := []) hlLoc hrLoc hcb
                              refine ⟨s1 ++ [.localSet dLoc], hm1.trans (MatchesAt_of_expectLocalSet hp2),
                                IsPlain_append hp1 (by intro i hi; simp at hi; subst hi; trivial), ?_⟩
                              exact validateSInstrs_map_append hv1
                                (by simp [validateSInstrs, validateSInstr, validatePlain_localSet hdLoc])
  | cast dst op srcTy dstTy src =>
      obtain ⟨_, hst, hdt⟩ := hins
      unfold checkOneIrInstr at h; dsimp only at h
      cases hcs : checkHolding hold fp src with
      | none => simp [hcs] at h
      | some sLoc =>
          cases hvd : valLoc fp dst with
          | none => simp [hcs, hvd] at h
          | some dLoc =>
              simp only [hcs, hvd] at h
              obtain ⟨hvs, _, _, _⟩ := checkHolding_spec hcs
              obtain ⟨sLoc', hvs', hsLoc⟩ := hvalLocs src srcTy hst
              rw [hvs] at hvs'; cases hvs'
              obtain ⟨dLoc', hvd', hdLoc⟩ := hvalLocs dst dstTy hdt
              unfold valLoc at hvd; rw [hvd] at hvd'; cases hvd'
              cases hcc : checkCastOps body pos sLoc op srcTy dstTy with
              | none => simp [hcc] at h
              | some p1 =>
                  simp only [hcc] at h
                  cases hp2 : expectLocalSet body p1 dLoc with
                  | none => simp [hp2] at h
                  | some p2 =>
                      simp only [hp2] at h
                      cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                      | none => simp [hsh] at h
                      | some h' =>
                          simp only [hsh] at h; cases h
                          obtain ⟨s1, hm1, hp1, hv1⟩ := checkCastOps_spec (m := wm) (locals := locals)
                            (labels := labels) (retTys := retTys) (s := []) hsLoc hcc
                          refine ⟨s1 ++ [.localSet dLoc], hm1.trans (MatchesAt_of_expectLocalSet hp2),
                            IsPlain_append hp1 (by intro i hi; simp at hi; subst hi; trivial), ?_⟩
                          exact validateSInstrs_map_append hv1
                            (by simp [validateSInstrs, validateSInstr, validatePlain_localSet hdLoc])
  | load dst w s dstTy addr =>
      obtain ⟨hnz, hat, hdt⟩ := hins
      unfold checkOneIrInstr at h; dsimp only at h
      have hmz : (opt.memSize == 0) = false := by simp [beq_eq_false_iff_ne, hnz]
      simp only [hmz, Bool.false_eq_true, ↓reduceIte] at h
      cases hca : checkHolding hold fp addr with
      | none => simp [hca] at h
      | some aLoc =>
          cases hvd : valLoc fp dst with
          | none => simp [hca, hvd] at h
          | some dLoc =>
              simp only [hca, hvd] at h
              obtain ⟨hva, _, _, _⟩ := checkHolding_spec hca
              obtain ⟨aLoc', hva', haLoc⟩ := hvalLocs addr .u32 hat
              rw [hva] at hva'; cases hva'
              obtain ⟨dLoc', hvd', hdLoc⟩ := hvalLocs dst dstTy hdt
              unfold valLoc at hvd; rw [hvd] at hvd'; cases hvd'
              have haLoc32 : locals[aLoc.toNat]? = some .i32 := by simpa [wasmValType, IntTy.is64] using haLoc
              cases hp1 : expectLocalGet body pos aLoc with
              | none => simp [hp1] at h
              | some p1 =>
                  simp only [hp1] at h
                  cases hp2 : expectInstr body p1 with
                  | none => simp [hp2] at h
                  | some pr2 =>
                      rcases pr2 with ⟨wIns, p2⟩; simp only [hp2] at h
                      by_cases hml : matchesLoadInstr wIns w s dstTy.is64 = true
                      · simp only [hml, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                        have hm12 := (MatchesAt_of_expectLocalGet hp1).trans (MatchesAt_of_expectInstr hp2)
                        have hv12 : validateSInstrs wm locals labels retTys { stack := [], unreachable := false }
                            ([.localGet aLoc, wIns].map SInstr.plain) =
                            some { stack := [wasmValType dstTy], unreachable := false } := by
                          rw [List.map_cons, List.map_cons, List.map_nil,
                            validateSInstrs_plain_cons (validatePlain_localGet haLoc32),
                            validateSInstrs_plain_cons (validate_load_instr_s (hmemOk hnz) hml)]
                          simp [validateSInstrs, wasmValType]
                        have hmask : ∃ sm p3, MatchesAt body p2 p3 sm ∧ (∀ i ∈ sm, IsPlain i) ∧
                            validateSInstrs wm locals labels retTys { stack := [wasmValType dstTy], unreachable := false }
                              (sm.map SInstr.plain) = some { stack := [wasmValType dstTy], unreachable := false } ∧
                            match expectLocalSet body p3 dLoc with
                            | none => False
                            | some p4 => match setHolding hold dLoc (UInt32.ofNat dst) with
                                | none => False
                                | some h' => p4 = np ∧ h' = hold' := by
                          by_cases hneed : (s && !dstTy.is64 && decide (dstTy.bitWidth < 32)) = true
                          · simp only [hneed, ↓reduceIte] at h
                            have hd32 : dstTy.is64 = false := by
                              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hneed; exact hneed.1.2
                            cases hp3 : expectI32Mask body p2 dstTy.mask.toUInt32 with
                            | none => simp [hp3] at h
                            | some p3 =>
                                simp only [hp3] at h
                                refine ⟨[.i32Const dstTy.mask.toUInt32, .i32And], p3, MatchesAt_of_expectI32Mask hp3,
                                  by intro i hi; simp at hi; rcases hi with rfl | rfl <;> trivial,
                                  by simpa [wasmValType, hd32] using (validateSInstrs_i32Mask (m := wm) (locals := locals)
                                    (labels := labels) (retTys := retTys) (mask := dstTy.mask.toUInt32) (s := [])), ?_⟩
                                cases hp4 : expectLocalSet body p3 dLoc with
                                | none => simp [hp4] at h
                                | some p4 =>
                                    simp only [hp4] at h
                                    cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                                    | none => simp [hsh] at h
                                    | some h' => simp only [hsh] at h; cases h; exact ⟨rfl, rfl⟩
                          · simp only [hneed, Bool.false_eq_true, ↓reduceIte] at h
                            refine ⟨[], p2, MatchesAt.refl body p2 hm12.2.1, by simp, by simp [validateSInstrs], ?_⟩
                            cases hp4 : expectLocalSet body p2 dLoc with
                            | none => simp [hp4] at h
                            | some p4 =>
                                simp only [hp4] at h
                                cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                                | none => simp [hsh] at h
                                | some h' => simp only [hsh] at h; cases h; exact ⟨rfl, rfl⟩
                        obtain ⟨sm, p3, hmsm, hpsm, hvsm, hrest⟩ := hmask
                        cases hp4 : expectLocalSet body p3 dLoc with
                        | none => simp [hp4] at hrest
                        | some p4 =>
                            simp only [hp4] at hrest
                            cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                            | none => simp [hsh] at hrest
                            | some h' =>
                                simp only [hsh] at hrest; rcases hrest with ⟨rfl, _⟩
                                refine ⟨[.localGet aLoc, wIns] ++ sm ++ [.localSet dLoc],
                                  (hm12.trans hmsm).trans (MatchesAt_of_expectLocalSet hp4),
                                  IsPlain_append (IsPlain_append
                                    (by intro i hi; simp at hi; rcases hi with rfl | rfl; trivial; exact IsPlain_of_matchesLoadInstr hml)
                                    hpsm) (by intro i hi; simp at hi; subst hi; trivial),
                                  validateSInstrs_map_append (validateSInstrs_map_append hv12 hvsm)
                                    (by simp [validateSInstrs, validateSInstr, validatePlain_localSet hdLoc])⟩
                      · simp [hml] at h
  | store w addr val =>
      obtain ⟨hnz, hat, vTy, hvt⟩ := hins
      unfold checkOneIrInstr at h; dsimp only at h
      have hmz : (opt.memSize == 0) = false := by simp [beq_eq_false_iff_ne, hnz]
      simp only [hmz, Bool.false_eq_true, ↓reduceIte] at h
      cases hca : checkHolding hold fp addr with
      | none => simp [hca] at h
      | some aLoc =>
          cases hcv : checkHolding hold fp val with
          | none => simp [hca, hcv] at h
          | some vLoc =>
              simp only [hca, hcv, hvt] at h
              obtain ⟨hva, _, _, _⟩ := checkHolding_spec hca
              obtain ⟨hvv, _, _, _⟩ := checkHolding_spec hcv
              obtain ⟨aLoc', hva', haLoc⟩ := hvalLocs addr .u32 hat
              rw [hva] at hva'; cases hva'
              obtain ⟨vLoc', hvv', hvLoc⟩ := hvalLocs val vTy hvt
              rw [hvv] at hvv'; cases hvv'
              have haLoc32 : locals[aLoc.toNat]? = some .i32 := by simpa [wasmValType, IntTy.is64] using haLoc
              cases hp1 : expectLocalGet body pos aLoc with
              | none => simp [hp1] at h
              | some p1 =>
                  simp only [hp1] at h
                  cases hp2 : expectLocalGet body p1 vLoc with
                  | none => simp [hp2] at h
                  | some p2 =>
                      simp only [hp2] at h
                      cases hp3 : expectInstr body p2 with
                      | none => simp [hp3] at h
                      | some pr3 =>
                          rcases pr3 with ⟨wIns, p3⟩; simp only [hp3] at h
                          split at h
                          · rename_i hms; cases h
                            refine ⟨[.localGet aLoc, .localGet vLoc, wIns],
                              ((MatchesAt_of_expectLocalGet hp1).trans (MatchesAt_of_expectLocalGet hp2)).trans
                                (MatchesAt_of_expectInstr hp3),
                              by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl
                                 · trivial
                                 · trivial
                                 · exact IsPlain_of_matchesStoreInstr hms, ?_⟩
                            have hvSt : validatePlain wm locals labels retTys
                                { stack := [wasmValType vTy, .i32], unreachable := false } wIns =
                                some { stack := [], unreachable := false } := by
                              simpa [wasmValType] using
                                validate_store_instr_s (m := wm) (locals := locals) (labels := labels)
                                  (retTys := retTys) (rest := []) (hmemOk hnz) hms
                            rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil,
                              validateSInstrs_plain_cons (validatePlain_localGet haLoc32),
                              validateSInstrs_plain_cons (validatePlain_localGet hvLoc),
                              validateSInstrs_plain_cons hvSt]
                            rfl
                          · cases h
  | call dst callee args =>
      obtain ⟨cf, cb0, hcf, hcb0, _, hlen, hdt, hargTys⟩ := hins
      obtain ⟨ft, hft, hftRes, hftParams⟩ := hfuncSig callee cf hcf
      obtain ⟨hftPLen, hftPGet⟩ := hftParams cb0 hcb0
      unfold checkOneIrInstr at h; dsimp only at h
      cases hvd : valLoc fp dst with
      | none => simp [hvd] at h
      | some dLoc =>
          simp only [hvd] at h
          obtain ⟨dLoc', hvd', hdLoc⟩ := hvalLocs dst cf.retTy hdt
          unfold valLoc at hvd; rw [hvd] at hvd'; cases hvd'
          cases hca : checkCallArgsGet body pos fp hold args 0 with
          | none => simp [hca] at h
          | some p1 =>
              simp only [hca] at h
              cases hp2 : expectInstr body p1 with
              | none => simp [hp2] at h
              | some pr2 =>
                  rcases pr2 with ⟨cIns, p2⟩; simp only [hp2] at h
                  cases cIns <;> simp at h
                  rename_i cidx
                  rcases h with ⟨hceq, h⟩
                  cases hp3 : expectLocalSet body p2 dLoc with
                  | none => simp [hp3] at h
                  | some p3 =>
                      simp only [hp3] at h
                      cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                      | none => simp [hsh] at h
                      | some h' =>
                          simp only [hsh] at h; cases h
                          have hpos_le : pos ≤ body.length :=
                            Nat.le_trans (checkCallArgsGet_le hca)
                              (Nat.le_trans (MatchesAt_of_expectInstr hp2).1 (MatchesAt_of_expectInstr hp2).2.1)
                          have hsub : (args.drop 0).length = ft.params.length ∧
                              ∀ k a vt, args[0 + k]? = some a → ft.params[k]? = some vt →
                                ∃ ty, f.valueTypes[a]? = some ty ∧ wasmValType ty = vt := by
                            constructor
                            · simp [hlen, hftPLen]
                            · intro k a vt ha hvt
                              simp only [Nat.zero_add] at ha
                              have hk : k < cb0.params.length := by have := (List.getElem?_eq_some_iff.mp hvt).1; omega
                              have hp : cb0.params[k]? = some (cb0.params[k]'hk) := List.getElem?_eq_getElem hk
                              obtain ⟨ty, hta, htp⟩ := hargTys k a _ ha hp
                              have hvt' := hftPGet k _ ty hp htp
                              rw [hvt] at hvt'; cases hvt'
                              exact ⟨ty, hta, rfl⟩
                          obtain ⟨sArgs, hmArgs, hpArgs, hvArgs⟩ :=
                            checkCallArgsGet_spec (m := wm) (locals := locals) (labels := labels)
                              (retTys := retTys) (s := []) hpos_le hvalLocs hsub hca
                          have hvCall : validatePlain wm locals labels retTys
                              { stack := ft.params.reverse, unreachable := false } (.call cidx) =
                              some { stack := [wasmValType cf.retTy], unreachable := false } := by
                            simp only [validatePlain, hceq, hft, hftRes]
                            have hpop := popExpectList_exact (s := []) (xs := ft.params)
                            simp only [List.append_nil] at hpop
                            rw [hpop]; simp [pushList]
                          refine ⟨sArgs ++ [.call cidx, .localSet dLoc],
                            by simpa [List.append_assoc] using
                              (hmArgs.trans (MatchesAt_of_expectInstr hp2)).trans (MatchesAt_of_expectLocalSet hp3),
                            IsPlain_append hpArgs (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> trivial), ?_⟩
                          exact validateSInstrs_map_append (by simpa using hvArgs)
                            (by rw [List.map_cons, List.map_cons, List.map_nil,
                                  validateSInstrs_plain_cons hvCall,
                                  validateSInstrs_plain_cons (validatePlain_localSet hdLoc)]; rfl)

private theorem checkBlockInstrsAt_step_none {opt : ModuleV2} {f : FunctionV2}
    {fp : WasmV2FuncPlan} {instrs : List InstrV2} {ii : Nat} {hold : List UInt32}
    {body : List Instr} {pos : Nat} (h : instrs[ii]? = none) :
    checkBlockInstrsAt opt f fp instrs ii hold body pos = some (pos, hold) := by
  rw [checkBlockInstrsAt_unfold]; split <;> simp_all

private theorem checkBlockInstrsAt_step_some {opt : ModuleV2} {f : FunctionV2}
    {fp : WasmV2FuncPlan} {instrs : List InstrV2} {ii : Nat} {ins : InstrV2}
    {hold : List UInt32} {body : List Instr} {pos : Nat} (h : instrs[ii]? = some ins) :
    checkBlockInstrsAt opt f fp instrs ii hold body pos =
      match checkOneIrInstr opt f fp hold body pos ins with
      | none => none
      | some (nextPos, nextHold) =>
          checkBlockInstrsAt opt f fp instrs (ii + 1) nextHold body nextPos := by
  rw [checkBlockInstrsAt_unfold]; split <;> simp_all
  cases checkOneIrInstr opt f fp hold body pos ins with
  | none => rfl
  | some p => rfl

private theorem checkBlockInstrsAt_spec {opt : ModuleV2} {wm : Module} {f : FunctionV2}
    {fp : WasmV2FuncPlan} {locals : List ValType} {labels : List (List ValType)}
    {retTys : List ValType} {instrs : List InstrV2} {ii : Nat}
    {hold hold' : List UInt32} {body : List Instr} {pos np : Nat}
    (hpos : pos ≤ body.length)
    (hmemOk : opt.memSize ≠ 0 → !wm.memories.isEmpty = true)
    (hvalLocs : ∀ (id : Nat) (ty : IntTy), f.valueTypes[id]? = some ty →
      ∃ loc, fp.valLocals[id]? = some loc ∧ locals[loc.toNat]? = some (wasmValType ty))
    (hfuncSig : ∀ c cf, opt.functions[c]? = some cf →
      ∃ ft, moduleFuncType wm c = some ft ∧
        ft.results = [wasmValType cf.retTy] ∧
        ∀ cb0, cf.blocks[0]? = some cb0 →
          ft.params.length = cb0.params.length ∧
          ∀ (k p : Nat) (ty : IntTy), cb0.params[k]? = some p → cf.valueTypes[p]? = some ty →
            ft.params[k]? = some (wasmValType ty))
    (htyped : ∀ ins, ins ∈ instrs.drop ii → IrInstrTyped opt f ins)
    (h : checkBlockInstrsAt opt f fp instrs ii hold body pos = some (np, hold')) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      validateSInstrs wm locals labels retTys { stack := [], unreachable := false }
        (seg.map SInstr.plain) = some { stack := [], unreachable := false } := by
  cases hi : instrs[ii]? with
  | none =>
      rw [checkBlockInstrsAt_step_none hi] at h; cases h
      exact ⟨[], MatchesAt.refl body pos hpos, by simp, by simp [validateSInstrs]⟩
  | some ins =>
      rw [checkBlockInstrsAt_step_some hi] at h
      cases ho : checkOneIrInstr opt f fp hold body pos ins with
      | none => simp [ho] at h
      | some pr =>
          rcases pr with ⟨p1, h1⟩; simp only [ho] at h
          have hmemIns : ins ∈ instrs.drop ii := by
            have ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hi
            rw [List.drop_eq_getElem_cons hlt, heq]; simp
          obtain ⟨s1, hm1, hp1, hv1⟩ := checkOneIrInstr_spec hmemOk hvalLocs hfuncSig (htyped ins hmemIns) ho
          have htyped' : ∀ x, x ∈ instrs.drop (ii + 1) → IrInstrTyped opt f x := fun x hx =>
            htyped x (by
              have ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hi
              rw [List.drop_eq_getElem_cons hlt, heq]; exact List.mem_cons_of_mem _ hx)
          obtain ⟨s2, hm2, hp2, hv2⟩ :=
            checkBlockInstrsAt_spec hm1.2.1 hmemOk hvalLocs hfuncSig htyped' h
          exact ⟨s1 ++ s2, hm1.trans hm2, IsPlain_append hp1 hp2, validateSInstrs_map_append hv1 hv2⟩
termination_by instrs.length - ii
decreasing_by
  have := (List.getElem?_eq_some_iff.mp hi).1
  omega

private theorem checkEdgeSetsRev_spec {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {body : List Instr} {pos np : Nat} {f : FunctionV2} {fp : WasmV2FuncPlan}
    {params : List Nat} {rem : Nat} {s : List ValType}
    (hpos : pos ≤ body.length)
    (hvalLocs : ∀ (id : Nat) (ty : IntTy), f.valueTypes[id]? = some ty →
      ∃ loc, fp.valLocals[id]? = some loc ∧ locals[loc.toNat]? = some (wasmValType ty))
    (hptys : ∀ (k p : Nat), k < rem → params[k]? = some p → ∃ ty, f.valueTypes[p]? = some ty)
    (paramTys : List ValType)
    (hlen : paramTys.length = rem)
    (hmatch : ∀ (k p : Nat) (vt : ValType), k < rem → params[k]? = some p → paramTys[k]? = some vt →
      ∃ ty, f.valueTypes[p]? = some ty ∧ wasmValType ty = vt)
    (h : checkEdgeSetsRev body pos fp params rem = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      validateSInstrs m locals labels retTys { stack := paramTys.reverse ++ s, unreachable := false }
        (seg.map SInstr.plain) = some { stack := s, unreachable := false } := by
  induction rem generalizing pos paramTys s with
  | zero =>
      simp [checkEdgeSetsRev] at h; subst h
      have : paramTys = [] := List.eq_nil_of_length_eq_zero hlen
      subst this
      exact ⟨[], MatchesAt.refl body pos hpos, by simp, by simp [validateSInstrs]⟩
  | succ idx ih =>
      simp only [checkEdgeSetsRev] at h
      cases hp : params[idx]? with
      | none => simp [hp] at h
      | some p =>
          simp only [hp] at h
          cases hvl : valLoc fp p with
          | none => simp [hvl] at h
          | some pLoc =>
              simp only [hvl] at h
              cases hset : expectLocalSet body pos pLoc with
              | none => simp [hset] at h
              | some p1 =>
                  simp only [hset] at h
                  have hm1 := MatchesAt_of_expectLocalSet hset
                  have hsplit : ∃ pref last, paramTys = pref ++ [last] ∧ pref.length = idx := by
                    cases hrev : paramTys.reverse with
                    | nil =>
                        have := congrArg List.length hrev; simp [hlen] at this
                    | cons last revPref =>
                        have hpt : paramTys = revPref.reverse ++ [last] := by
                          have := congrArg List.reverse hrev; simpa using this
                        refine ⟨revPref.reverse, last, hpt, ?_⟩
                        have hl := congrArg List.length hpt
                        rw [List.length_append, List.length_singleton, hlen] at hl
                        omega
                  obtain ⟨pref, last, hptEq, hprefLen⟩ := hsplit
                  have hlastGet : paramTys[idx]? = some last := by
                    rw [hptEq, List.getElem?_append_right (by omega), hprefLen]; simp
                  obtain ⟨ty, hty, hvtEq⟩ := hmatch idx p last (by omega) hp hlastGet
                  obtain ⟨pLoc', hvl', hpLoc⟩ := hvalLocs p ty hty
                  unfold valLoc at hvl; rw [hvl] at hvl'; cases hvl'
                  rw [hvtEq] at hpLoc
                  have hv1 : validateSInstrs m locals labels retTys
                      { stack := last :: (pref.reverse ++ s), unreachable := false }
                      ([.localSet pLoc].map SInstr.plain) =
                      some { stack := pref.reverse ++ s, unreachable := false } := by
                    simp [validateSInstrs, validateSInstr, validatePlain_localSet hpLoc]
                  obtain ⟨s2, hm2, hp2, hv2⟩ := ih hm1.2.1
                    (fun k p' hk hp' => hptys k p' (by omega) hp')
                    pref hprefLen
                    (fun k p' vt hk hp' hvt' => hmatch k p' vt (by omega) hp'
                      (by rw [hptEq, List.getElem?_append_left (by omega)]; exact hvt'))
                    h
                  refine ⟨[.localSet pLoc] ++ s2, hm1.trans hm2,
                    IsPlain_append (by intro i hi; simp at hi; subst hi; trivial) hp2, ?_⟩
                  have hrev : paramTys.reverse ++ s = last :: (pref.reverse ++ s) := by
                    rw [hptEq, List.reverse_append]; simp
                  rw [hrev]
                  exact validateSInstrs_map_append hv1 hv2

private theorem checkEdgeTransfer_spec {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {body : List Instr} {pos np : Nat} {f : FunctionV2} {fp : WasmV2FuncPlan}
    {hold : List UInt32} {target : Nat} {args : List Nat} {brDepth : UInt32}
    (hvalLocs : ∀ (id : Nat) (ty : IntTy), f.valueTypes[id]? = some ty →
      ∃ loc, fp.valLocals[id]? = some loc ∧ locals[loc.toNat]? = some (wasmValType ty))
    (hpcLoc : locals[fp.pcLocal.toNat]? = some .i32)
    (hlbl : labels[brDepth.toNat]? = some [])
    (hedge : ∃ tb, f.blocks[target]? = some tb ∧ args.length = tb.params.length ∧
      ∀ (k a p : Nat), args[k]? = some a → tb.params[k]? = some p →
        ∃ ty, f.valueTypes[a]? = some ty ∧ f.valueTypes[p]? = some ty)
    (h : checkEdgeTransfer f fp hold body pos target args brDepth = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      validateSInstrs m locals labels retTys { stack := [], unreachable := false }
        (seg.map SInstr.plain) = some { stack := [], unreachable := true } := by
  obtain ⟨tb, htb, hal, htypes⟩ := hedge
  unfold checkEdgeTransfer at h
  simp only [htb] at h
  by_cases hbad1 : (args.length != tb.params.length) = true
  · simp [hbad1] at h
  · simp only [hbad1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hbad2 : (!blockParamsDistinctLocalsAt fp tb.params 0) = true
    · simp [hbad2] at h
    · simp only [hbad2, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : checkCallArgsGet body pos fp hold args 0 with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : checkEdgeSetsRev body p1 fp tb.params tb.params.length with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectI32Const body p2 (UInt32.ofNat target) with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  cases h4 : expectLocalSet body p3 fp.pcLocal with
                  | none => simp [h4] at h
                  | some p4 =>
                      simp only [h4] at h
                      cases h5 : expectInstr body p4 with
                      | none => simp [h5] at h
                      | some pr5 =>
                          rcases pr5 with ⟨ins5, p5⟩; simp only [h5] at h
                          cases ins5 <;> simp at h
                          rename_i d
                          rcases h with ⟨hdeq, hpeq⟩; subst hdeq; subst hpeq
                          have hm3 := MatchesAt_of_expectI32Const h3
                          have hm4 := MatchesAt_of_expectLocalSet h4
                          have hm5 := MatchesAt_of_expectInstr h5
                          have hp1_le : p1 ≤ body.length := by
                            have hgo : ∀ (rem q r : Nat), checkEdgeSetsRev body q fp tb.params rem = some r → q ≤ r := by
                              intro rem q r hc
                              induction rem generalizing q with
                              | zero => simp [checkEdgeSetsRev] at hc; omega
                              | succ idx ih =>
                                  simp only [checkEdgeSetsRev] at hc
                                  split at hc; · cases hc
                                  split at hc; · cases hc
                                  split at hc; · cases hc
                                  rename_i hset
                                  exact Nat.le_trans (MatchesAt_of_expectLocalSet hset).1 (ih _ hc)
                            exact Nat.le_trans (hgo tb.params.length p1 p2 h2)
                              (Nat.le_trans hm3.1 (Nat.le_trans hm4.1 (Nat.le_trans hm5.1 hm5.2.1)))
                          have hpos_le : pos ≤ body.length :=
                            Nat.le_trans (checkCallArgsGet_le h1) hp1_le
                          let paramTys : List ValType := tb.params.map (fun pid =>
                            match f.valueTypes[pid]? with
                            | some ty => wasmValType ty
                            | none => .i32)
                          have hptLen : paramTys.length = tb.params.length := by simp [paramTys]
                          have hargSub : (args.drop 0).length = paramTys.length ∧
                              ∀ k a vt, args[0 + k]? = some a → paramTys[k]? = some vt →
                                ∃ ty, f.valueTypes[a]? = some ty ∧ wasmValType ty = vt := by
                            constructor
                            · simp [paramTys, hal]
                            · intro k a vt ha hvt
                              simp only [Nat.zero_add] at ha
                              have hk : k < tb.params.length := by
                                have := (List.getElem?_eq_some_iff.mp hvt).1; simp [paramTys] at this; exact this
                              have hp : tb.params[k]? = some (tb.params[k]'hk) := List.getElem?_eq_getElem hk
                              obtain ⟨ty, hta, htp⟩ := htypes k a _ ha hp
                              simp only [paramTys, List.getElem?_map, hp, Option.map_some, htp] at hvt
                              cases hvt; exact ⟨ty, hta, rfl⟩
                          obtain ⟨s1, hm1, hp1, hv1⟩ := checkCallArgsGet_spec (m := m) (locals := locals)
                            (labels := labels) (retTys := retTys) (s := []) hpos_le hvalLocs hargSub h1
                          obtain ⟨s2, hm2, hp2, hv2⟩ := checkEdgeSetsRev_spec (m := m) (locals := locals)
                            (labels := labels) (retTys := retTys) (s := []) hp1_le hvalLocs
                            (fun k p hk hp => by
                              have hk1 : k < args.length := by omega
                              obtain ⟨ty, _, htp⟩ := htypes k _ p (List.getElem?_eq_getElem hk1) hp
                              exact ⟨ty, htp⟩)
                            paramTys hptLen
                            (fun k p vt hk hp hvt => by
                              have hk1 : k < args.length := by omega
                              obtain ⟨ty, _, htp⟩ := htypes k _ p (List.getElem?_eq_getElem hk1) hp
                              simp only [paramTys, List.getElem?_map, hp, Option.map_some, htp] at hvt
                              cases hvt; exact ⟨ty, htp, rfl⟩)
                            h2
                          have hv345 : validateSInstrs m locals labels retTys { stack := [], unreachable := false }
                              ([.i32Const (UInt32.ofNat target), .localSet fp.pcLocal, .br d].map SInstr.plain) =
                              some { stack := [], unreachable := true } := by
                            simp [validateSInstrs, validateSInstr, validatePlain, pushList, hpcLoc, popExpect, hlbl,
                              popExpectList, popExpectListRev]
                          refine ⟨s1 ++ s2 ++ [.i32Const (UInt32.ofNat target), .localSet fp.pcLocal, .br d],
                            by simpa [List.append_assoc] using (((hm1.trans hm2).trans hm3).trans hm4).trans hm5,
                            IsPlain_append (IsPlain_append hp1 hp2)
                              (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> trivial),
                            validateSInstrs_map_append (validateSInstrs_map_append (by simpa using hv1) hv2) hv345⟩

private def wrapBlockRange (base : List SInstr) : List (List SInstr) → List SInstr
  | [] => base
  | b :: bs => wrapBlockRange (.block .empty base :: b) bs

private theorem structureLoop_replicate_blocks (n : Nat) (frames : List OpenFrame) (ys : List Instr) :
    structureLoop frames [] (List.replicate n (.block .empty) ++ ys) =
      structureLoop (List.replicate n (OpenFrame.block .empty []) ++ frames) [] ys := by
  induction n generalizing frames with
  | zero => simp
  | succ n ih =>
      simp only [List.replicate_succ, List.cons_append, structureLoop]
      rw [ih]
      congr 1
      have hrep : ∀ (m : Nat) (x : OpenFrame) (fs : List OpenFrame),
          List.replicate m x ++ x :: fs = x :: (List.replicate m x ++ fs) := by
        intro m x fs; induction m with
        | zero => rfl
        | succ m ih => simp [List.replicate_succ, ih]
      exact hrep n (OpenFrame.block .empty []) frames

private theorem validateSInstrs_wrapBlockRange_gen {m : Module} {locals : List ValType}
    {outerLabels : List (List ValType)} {retTys : List ValType}
    (base : List SInstr) (blkBodies : List (List SInstr))
    (hbase : ∃ st, validateSInstrs m locals (List.replicate blkBodies.length [] ++ outerLabels) retTys
      { stack := [], unreachable := false } base = some st ∧ st.stack = [])
    (hblks : ∀ i b, blkBodies[i]? = some b →
      ∃ st, validateSInstrs m locals (List.replicate (blkBodies.length - 1 - i) [] ++ outerLabels) retTys
        { stack := [], unreachable := false } b = some st ∧ st.stack = []) :
    ∃ st, validateSInstrs m locals outerLabels retTys
      { stack := [], unreachable := false } (wrapBlockRange base blkBodies) = some st ∧ st.stack = [] := by
  induction blkBodies generalizing base with
  | nil =>
      simp only [List.length_nil, List.replicate_zero, List.nil_append] at hbase
      exact hbase
  | cons b bs ih =>
      simp only [wrapBlockRange]
      obtain ⟨stBase, hstBase, hstBaseS⟩ := hbase
      have hrep : List.replicate (b :: bs).length ([] : List ValType) ++ outerLabels =
          [] :: (List.replicate bs.length [] ++ outerLabels) := by
        simp [List.replicate_succ]
      rw [hrep] at hstBase
      have hblock : validateSInstrs m locals (List.replicate bs.length [] ++ outerLabels) retTys
          { stack := [], unreachable := false } [.block .empty base] =
          some { stack := [], unreachable := false } := by
        simp [validateSInstrs, validateSInstr, blockResultTypes, hstBase,
          checkEndStack, popExpectList, popExpectListRev, hstBaseS, pushList]
      obtain ⟨stb, hstb, hstbs⟩ := hblks 0 b (by simp)
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero] at hstb
      have hnewBase : ∃ st, validateSInstrs m locals (List.replicate bs.length [] ++ outerLabels) retTys
          { stack := [], unreachable := false } (.block .empty base :: b) = some st ∧ st.stack = [] :=
        ⟨stb, by simpa using validateSInstrs_append hblock hstb, hstbs⟩
      exact ih (.block .empty base :: b) hnewBase
        (fun i b' hb' => by
          have := hblks (i + 1) b' (by simpa using hb')
          simpa [List.length_cons, Nat.sub_sub, Nat.add_comm] using this)

private theorem checkEntryParamMasksAt_spec {m : Module} {locals : List ValType}
    {labels : List (List ValType)} {retTys : List ValType}
    {f : FunctionV2} {ft : FuncType} {body : List Instr} {pos np k : Nat}
    (hpos : pos ≤ body.length)
    (hpc32 : f.paramCount ≤ 0xFFFFFFFF)
    (hft : checkFuncType f ft = true)
    (hloc : ∀ i, i < f.paramCount → ∃ vt, locals[i]? = some vt ∧
      ∀ b0 pid ty, f.blocks[0]? = some b0 → b0.params[i]? = some pid →
        f.valueTypes[pid]? = some ty → vt = wasmValType ty)
    (h : checkEntryParamMasksAt f body pos k f.paramCount = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      validateSInstrs m locals labels retTys { stack := [], unreachable := false }
        (seg.map SInstr.plain) = some { stack := [], unreachable := false } := by
  by_cases hge : k ≥ f.paramCount
  · rw [checkEntryParamMasksAt_unfold] at h; simp only [hge, ↓reduceIte] at h; cases h
    exact ⟨[], MatchesAt.refl body pos hpos, by simp, by simp [validateSInstrs]⟩
  · rw [checkEntryParamMasksAt_unfold] at h; simp only [hge, ↓reduceIte] at h
    cases hb0 : f.blocks[0]? with
    | none => simp [hb0] at h
    | some b0 =>
        simp only [hb0] at h
        cases hp : b0.params[k]? with
        | none => simp [hp] at h
        | some pid =>
            simp only [hp] at h
            cases hty : f.valueTypes[pid]? with
            | none => simp [hty] at h
            | some pTy =>
                simp only [hty] at h
                by_cases hnarrow : (!pTy.is64 && decide (pTy.bitWidth < 32)) = true
                · simp only [hnarrow, ↓reduceIte] at h
                  have hd32 : pTy.is64 = false := by
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnarrow; exact hnarrow.1
                  have hklt : k < f.paramCount := by omega
                  have hk32 : k < 2 ^ 32 := by omega
                  cases h1 : expectLocalGet body pos (UInt32.ofNat k) with
                  | none => simp [h1] at h
                  | some p1 =>
                      simp only [h1] at h
                      cases h2 : expectI32Mask body p1 pTy.mask.toUInt32 with
                      | none => simp [h2] at h
                      | some p2 =>
                          simp only [h2] at h
                          cases h3 : expectLocalSet body p2 (UInt32.ofNat k) with
                          | none => simp [h3] at h
                          | some p3 =>
                              simp only [h3] at h
                              obtain ⟨vt, hvt, hvtEq⟩ := hloc k hklt
                              have hvt32 : vt = .i32 := by rw [hvtEq b0 pid pTy hb0 hp hty]; simp [wasmValType, hd32]
                              rw [hvt32] at hvt
                              have hm123 := ((MatchesAt_of_expectLocalGet h1).trans
                                (MatchesAt_of_expectI32Mask h2)).trans (MatchesAt_of_expectLocalSet h3)
                              have hv123 : validateSInstrs m locals labels retTys { stack := [], unreachable := false }
                                  ([.localGet (UInt32.ofNat k), .i32Const pTy.mask.toUInt32, .i32And, .localSet (UInt32.ofNat k)].map .plain) =
                                  some { stack := [], unreachable := false } := by
                                simp [validateSInstrs, validateSInstr, validatePlain,
                                  show (UInt32.ofNat k).toNat = k by change k % 2 ^ 32 = k; exact Nat.mod_eq_of_lt hk32,
                                  hvt, pushList, popExpectList, popExpectListRev, popExpect]
                              obtain ⟨s2, hm2, hp2, hv2⟩ := checkEntryParamMasksAt_spec hm123.2.1 hpc32 hft hloc h
                              exact ⟨_ ++ s2, hm123.trans hm2,
                                IsPlain_append (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> trivial) hp2,
                                validateSInstrs_map_append hv123 hv2⟩
                · simp only [hnarrow, Bool.false_eq_true, ↓reduceIte] at h
                  exact checkEntryParamMasksAt_spec hpos hpc32 hft hloc h
termination_by f.paramCount - k

private theorem checkOpenBlocksAt_spec {body : List Instr} {pos np rem : Nat}
    (hpos : pos ≤ body.length)
    (h : checkOpenBlocksAt body pos rem = some np) :
    MatchesAt body pos np (List.replicate rem (.block .empty)) := by
  induction rem generalizing pos with
  | zero => simp [checkOpenBlocksAt] at h; subst h; exact MatchesAt.refl body pos hpos
  | succ r ih =>
      simp only [checkOpenBlocksAt] at h
      cases h1 : expectInstr body pos with
      | none => simp [h1] at h
      | some pr =>
          rcases pr with ⟨ins, p1⟩; simp only [h1] at h
          match ins with
          | .block .empty =>
              have hm1 := MatchesAt_of_expectInstr h1
              have hm2 := ih hm1.2.1 h
              simpa [List.replicate_succ] using hm1.trans hm2
          | .block (.val _) => simp at h
          | .loop _ | .if_ _ | .else_ | .end | .unreachable | .br _ | .brTable _ _ | .ret
          | .call _ | .localGet _ | .localSet _ | .i32Const _ | .i64Const _
          | .i32Load _ | .i32Load8S _ | .i32Load8U _ | .i32Load16S _ | .i32Load16U _
          | .i64Load _ | .i64Load8S _ | .i64Load8U _ | .i64Load16S _ | .i64Load16U _
          | .i64Load32S _ | .i64Load32U _
          | .i32Store _ | .i32Store8 _ | .i32Store16 _
          | .i64Store _ | .i64Store8 _ | .i64Store16 _ | .i64Store32 _
          | .i32Eq | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32GtU
          | .i32LeS | .i32LeU | .i32GeS | .i32GeU
          | .i32Add | .i32Sub | .i32And | .i32Or | .i32Xor
          | .i32Shl | .i32ShrS | .i32ShrU
          | .i64Eq | .i64Ne | .i64LtS | .i64LtU | .i64GtS | .i64GtU
          | .i64LeS | .i64LeU | .i64GeS | .i64GeU
          | .i64Add | .i64Sub | .i64And | .i64Or | .i64Xor
          | .i64Shl | .i64ShrS | .i64ShrU
          | .i32WrapI64 | .i64ExtendI32S | .i64ExtendI32U => simp at h

/-- Structural representation of a validated single block body:
    either a flat plain sequence (`jump`, `ret`, `trap`) or a plain sequence followed by an
    `if/else` terminator (`brIf`). -/
private inductive BlockShape where
  | flat (raw : List Instr)
  | brIf (pre : List Instr) (thenRaw elseRaw : List Instr)

private def BlockShape.toSInstrs : BlockShape → List SInstr
  | .flat raw => raw.map .plain
  | .brIf pre t e => pre.map .plain ++ [.ifElse .empty (t.map .plain) (e.map .plain)]

private def BlockShape.toRaw : BlockShape → List Instr
  | .flat raw => raw
  | .brIf pre t e => pre ++ [.if_ .empty] ++ t ++ [.else_] ++ e ++ [.end]

private theorem structureLoop_blockShape (frames : List OpenFrame) (acc : List SInstr)
    (sh : BlockShape) (tail : List Instr)
    (hpl : match sh with
      | .flat raw => ∀ i ∈ raw, IsPlain i
      | .brIf pre t e => (∀ i ∈ pre, IsPlain i) ∧ (∀ i ∈ t, IsPlain i) ∧ (∀ i ∈ e, IsPlain i)) :
    structureLoop frames acc (sh.toRaw ++ tail) =
      structureLoop frames (sh.toSInstrs.reverse ++ acc) tail := by
  cases sh with
  | flat raw =>
      exact structureLoop_plain_append frames acc raw tail hpl
  | brIf pre t e =>
      rcases hpl with ⟨hp, ht, he⟩
      simp only [BlockShape.toRaw, BlockShape.toSInstrs, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [structureLoop_plain_append frames acc pre _ hp]
      simp only [structureLoop]
      rw [structureLoop_plain_append (.ifThen .empty ((pre.map SInstr.plain).reverse ++ acc) :: frames)
        [] t (.else_ :: (e ++ .end :: tail)) ht]
      simp only [List.append_nil, structureLoop]
      simp only [List.reverse_reverse]
      rw [structureLoop_plain_append (.ifElse .empty ((pre.map SInstr.plain).reverse ++ acc) (t.map SInstr.plain) :: frames)
        [] e (.end :: tail) he]
      simp only [List.append_nil, structureLoop, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse]

private theorem structureLoop_blockShapes_seq (outerFrames : List OpenFrame)
    (inner : List SInstr) (shs : List BlockShape) (tail : List Instr)
    (hpl : ∀ sh ∈ shs, match sh with
      | .flat raw => ∀ i ∈ raw, IsPlain i
      | .brIf pre t e => (∀ i ∈ pre, IsPlain i) ∧ (∀ i ∈ t, IsPlain i) ∧ (∀ i ∈ e, IsPlain i)) :
    structureLoop (List.replicate shs.length (OpenFrame.block .empty []) ++ outerFrames)
      inner.reverse
      ((shs.flatMap (fun sh => .end :: sh.toRaw)) ++ tail) =
      structureLoop outerFrames (wrapBlockRange inner (shs.map BlockShape.toSInstrs)).reverse tail := by
  induction shs generalizing inner with
  | nil => simp [wrapBlockRange]
  | cons sh shs ih =>
      have hsh := hpl sh (by simp)
      simp only [List.length_cons, List.replicate_succ, List.cons_append, List.flatMap_cons,
        List.map_cons, wrapBlockRange, structureLoop, List.reverse_reverse, List.append_assoc]
      rw [structureLoop_blockShape
        (List.replicate shs.length (OpenFrame.block .empty []) ++ outerFrames)
        [.block .empty inner] sh (shs.flatMap (fun s => .end :: s.toRaw) ++ tail) hsh]
      have hrev : sh.toSInstrs.reverse ++ [SInstr.block .empty inner] =
          (SInstr.block .empty inner :: sh.toSInstrs).reverse := by
        simp [List.reverse_cons]
      rw [hrev]
      exact ih (.block .empty inner :: sh.toSInstrs) (fun s hs => hpl s (List.mem_cons_of_mem _ hs))

private theorem checkBlock_parse_and_validate {opt : ModuleV2} {wm : Module} {f : FunctionV2}
    {fp : WasmV2FuncPlan} {locals : List ValType} {outerLabels : List (List ValType)}
    {retTys : List ValType} {body : List Instr} {pos np blkIdx numBlocks : Nat}
    {blk : BlockV2}
    (hpos : pos ≤ body.length)
    (hmemOk : opt.memSize ≠ 0 → !wm.memories.isEmpty = true)
    (hvalLocs : ∀ (id : Nat) (ty : IntTy), f.valueTypes[id]? = some ty →
      ∃ loc, fp.valLocals[id]? = some loc ∧ locals[loc.toNat]? = some (wasmValType ty))
    (hpcLoc : locals[fp.pcLocal.toNat]? = some .i32)
    (hretTys : retTys = [wasmValType f.retTy])
    (houter0 : outerLabels[0]? = some [])
    (hfuncSig : ∀ c cf, opt.functions[c]? = some cf →
      ∃ ft, moduleFuncType wm c = some ft ∧
        ft.results = [wasmValType cf.retTy] ∧
        ∀ cb0, cf.blocks[0]? = some cb0 →
          ft.params.length = cb0.params.length ∧
          ∀ (k p : Nat) (ty : IntTy), cb0.params[k]? = some p → cf.valueTypes[p]? = some ty →
            ft.params[k]? = some (wasmValType ty))
    (hnb : numBlocks ≤ 2 ^ 32)
    (hblkOk : ∃ dG1 dB1 dG2 dB2,
      validateBlockInstrs opt f blk.instrs dG1 dB1 = some (dG2, dB2) ∧
      match blk.term with
      | .jump t args => checkEdgeArgs f dB2 t args = true
      | .brIf c tt ta et ea =>
          dB2[c]? = some true ∧ checkEdgeArgs f dB2 tt ta = true ∧ checkEdgeArgs f dB2 et ea = true
      | .ret v => dB2[v]? = some true ∧ f.valueTypes[v]? = some f.retTy
      | .trap => True)
    (h : checkBlock opt f fp body pos blkIdx blk numBlocks = some np) :
    ∃ sh : BlockShape,
      MatchesAt body pos np sh.toRaw ∧
      (match sh with
        | .flat raw => ∀ i ∈ raw, IsPlain i
        | .brIf pre t e => (∀ i ∈ pre, IsPlain i) ∧ (∀ i ∈ t, IsPlain i) ∧ (∀ i ∈ e, IsPlain i)) ∧
      ∃ st, validateSInstrs wm locals (List.replicate (numBlocks - 1 - blkIdx) [] ++ outerLabels)
        retTys { stack := [], unreachable := false } sh.toSInstrs = some st ∧ st.stack = [] := by
  obtain ⟨dG1, dB1, dG2, dB2, hbi, htermOk⟩ := hblkOk
  have hspec := validateBlockInstrs_spec hbi
  have htyped : ∀ ins, ins ∈ blk.instrs.drop 0 → IrInstrTyped opt f ins := by
    intro ins hi; simp only [List.drop_zero] at hi
    cases ins with
    | const d t v => exact hspec.1 d t v hi
    | copy d s => exact hspec.2.1 d s hi
    | binary d op ot l r => exact hspec.2.2.1 d op ot l r hi
    | cast d op st dt s => exact hspec.2.2.2.1 d op st dt s hi
    | load d w s dt a => exact hspec.2.2.2.2.1 d w s dt a hi
    | store w a v => exact hspec.2.2.2.2.2.1 w a v hi
    | call d c as => exact hspec.2.2.2.2.2.2 d c as hi
  unfold checkBlock at h
  by_cases hge : blkIdx ≥ numBlocks
  · simp [hge] at h
  · simp only [hge, ↓reduceIte] at h
    cases hinit : initBlockHoldingAt fp blk.params 0 (List.replicate fp.pcLocal.toNat noVal) with
    | none => simp [hinit] at h
    | some hold0 =>
        simp only [hinit] at h
        cases hbinstrs : checkBlockInstrsAt opt f fp blk.instrs 0 hold0 body pos with
        | none => simp [hbinstrs] at h
        | some pr =>
            rcases pr with ⟨p1, hold1⟩; simp only [hbinstrs] at h
            let labels := List.replicate (numBlocks - 1 - blkIdx) ([] : List ValType) ++ outerLabels
            obtain ⟨sPre, hmPre, hpPre, hvPre⟩ :=
              checkBlockInstrsAt_spec (wm := wm) (locals := locals) (labels := labels) (retTys := retTys)
                hpos hmemOk hvalLocs hfuncSig htyped hbinstrs
            have hdepthLoop : labels[(numBlocks - 1 - blkIdx)]? = some [] := by
              rw [show labels = List.replicate (numBlocks - 1 - blkIdx) [] ++ outerLabels from rfl,
                List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self, houter0]
            cases ht : blk.term with
            | jump target args =>
                simp only [ht] at h htermOk
                have hdNat : (UInt32.ofNat (numBlocks - 1 - blkIdx)).toNat = numBlocks - 1 - blkIdx := by
                  change (numBlocks - 1 - blkIdx) % 2 ^ 32 = numBlocks - 1 - blkIdx
                  exact Nat.mod_eq_of_lt (by omega)
                obtain ⟨sEdge, hmEdge, hpEdge, hvEdge⟩ :=
                  checkEdgeTransfer_spec (m := wm) (locals := locals) (labels := labels)
                    (retTys := retTys) hvalLocs hpcLoc (by rw [hdNat]; exact hdepthLoop)
                    (checkEdgeArgs_types htermOk) h
                refine ⟨.flat (sPre ++ sEdge), hmPre.trans hmEdge, IsPlain_append hpPre hpEdge,
                  { stack := [], unreachable := true },
                  validateSInstrs_map_append hvPre hvEdge, rfl⟩
            | ret val =>
                simp only [ht] at h htermOk
                cases hcv : checkHolding hold1 fp val with
                | none => simp [hcv] at h
                | some vLoc =>
                    simp only [hcv] at h
                    cases hp2 : expectLocalGet body p1 vLoc with
                    | none => simp [hp2] at h
                    | some p2 =>
                        simp only [hp2] at h
                        cases hp3 : expectInstr body p2 with
                        | none => simp [hp3] at h
                        | some pr3 =>
                            rcases pr3 with ⟨rIns, p3⟩; simp only [hp3] at h
                            cases rIns <;> simp at h; subst h
                            obtain ⟨hvv, _, _, _⟩ := checkHolding_spec hcv
                            obtain ⟨vLoc', hvv', hvLoc⟩ := hvalLocs val f.retTy htermOk.2
                            rw [hvv] at hvv'; cases hvv'
                            have hvTail : validateSInstrs wm locals labels retTys { stack := [], unreachable := false }
                                ([.localGet vLoc, .ret].map SInstr.plain) =
                                some { stack := [], unreachable := true } := by
                              rw [List.map_cons, List.map_cons, List.map_nil,
                                validateSInstrs_plain_cons (validatePlain_localGet hvLoc)]
                              simp [validateSInstrs, validateSInstr, validatePlain, hretTys,
                                popExpectList, popExpectListRev, popExpect]
                            refine ⟨.flat (sPre ++ [.localGet vLoc, .ret]),
                              by simpa [BlockShape.toRaw, List.append_assoc] using
                                (hmPre.trans (MatchesAt_of_expectLocalGet hp2)).trans (MatchesAt_of_expectInstr hp3),
                              IsPlain_append hpPre (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> trivial),
                              { stack := [], unreachable := true },
                              validateSInstrs_map_append hvPre hvTail, rfl⟩
            | trap =>
                simp only [ht] at h
                cases hp2 : expectInstr body p1 with
                | none => simp [hp2] at h
                | some pr2 =>
                    rcases pr2 with ⟨uIns, p2⟩; simp only [hp2] at h
                    cases uIns <;> simp at h; subst h
                    refine ⟨.flat (sPre ++ [.unreachable]), hmPre.trans (MatchesAt_of_expectInstr hp2),
                      IsPlain_append hpPre (by intro i hi; simp at hi; subst hi; trivial),
                      { stack := [], unreachable := true },
                      validateSInstrs_map_append hvPre (by simp [validateSInstrs, validateSInstr, validatePlain]),
                      rfl⟩
            | brIf cond tt ta et ea =>
                simp only [ht] at h htermOk
                cases hcc : checkHolding hold1 fp cond with
                | none => simp [hcc] at h
                | some cLoc =>
                    cases hct : f.valueTypes[cond]? with
                    | none => simp [hcc, hct] at h
                    | some cTy =>
                        simp only [hcc, hct] at h
                        obtain ⟨hvc, _, _, _⟩ := checkHolding_spec hcc
                        obtain ⟨cLoc', hvc', hcLoc⟩ := hvalLocs cond cTy hct
                        rw [hvc] at hvc'; cases hvc'
                        cases hp2 : expectLocalGet body p1 cLoc with
                        | none => simp [hp2] at h
                        | some p2 =>
                            simp only [hp2] at h
                            have hm2 := MatchesAt_of_expectLocalGet hp2
                            have hvGet : validateSInstrs wm locals labels retTys { stack := [], unreachable := false }
                                ([.localGet cLoc].map SInstr.plain) =
                                some { stack := [wasmValType cTy], unreachable := false } := by
                              simp [validateSInstrs, validateSInstr, validatePlain_localGet hcLoc]
                            have hcond : ∃ sC p2b, MatchesAt body p2 p2b sC ∧ (∀ i ∈ sC, IsPlain i) ∧
                                validateSInstrs wm locals labels retTys { stack := [wasmValType cTy], unreachable := false }
                                  (sC.map SInstr.plain) = some { stack := [.i32], unreachable := false } ∧
                                match expectInstr body p2b with
                                | some (.if_ .empty, p3) =>
                                    match checkEdgeTransfer f fp hold1 body p3 tt ta (UInt32.ofNat (numBlocks - blkIdx)) with
                                    | none => False
                                    | some p4 =>
                                        match expectInstr body p4 with
                                        | some (.else_, p5) =>
                                            match checkEdgeTransfer f fp hold1 body p5 et ea (UInt32.ofNat (numBlocks - blkIdx)) with
                                            | none => False
                                            | some p6 =>
                                                match expectInstr body p6 with
                                                | some (.end, p7) => p7 = np
                                                | _ => False
                                        | _ => False
                                | _ => False := by
                              by_cases h64 : cTy.is64 = true
                              · simp only [h64, ↓reduceIte] at h
                                cases hp2a : expectI64Const body p2 0 with
                                | none => simp [hp2a] at h
                                | some p2a =>
                                    simp only [hp2a] at h
                                    cases hp2b : expectInstr body p2a with
                                    | none => simp [hp2b] at h
                                    | some pr2b =>
                                        rcases pr2b with ⟨neIns, p2b⟩; simp only [hp2b] at h
                                        cases neIns <;> simp at h
                                        refine ⟨[.i64Const 0, .i64Ne], p2b,
                                          (MatchesAt_of_expectI64Const hp2a).trans (MatchesAt_of_expectInstr hp2b),
                                          by intro i hi; simp at hi; rcases hi with rfl | rfl <;> trivial,
                                          by simp [validateSInstrs, validateSInstr, validatePlain, wasmValType, h64,
                                               pushList, popExpectList, popExpectListRev, popExpect], ?_⟩
                                        cases hp3 : expectInstr body p2b with
                                        | none => simp [hp3] at h
                                        | some pr3 =>
                                            rcases pr3 with ⟨ifIns, p3⟩; simp only [hp3] at h
                                            cases ifIns <;> try (simp at h; done)
                                            rename_i bt; cases bt <;> try (simp at h; done)
                                            cases hp4 : checkEdgeTransfer f fp hold1 body p3 tt ta (UInt32.ofNat (numBlocks - blkIdx)) with
                                            | none => simp [hp4] at h
                                            | some p4 =>
                                                simp only [hp4] at h
                                                cases hp5 : expectInstr body p4 with
                                                | none => simp [hp5] at h
                                                | some pr5 =>
                                                    rcases pr5 with ⟨elIns, p5⟩; simp only [hp5] at h
                                                    cases elIns <;> simp at h
                                                    cases hp6 : checkEdgeTransfer f fp hold1 body p5 et ea (UInt32.ofNat (numBlocks - blkIdx)) with
                                                    | none => simp [hp6] at h
                                                    | some p6 =>
                                                        simp only [hp6] at h
                                                        cases hp7 : expectInstr body p6 with
                                                        | none => simp [hp7] at h
                                                        | some pr7 =>
                                                            rcases pr7 with ⟨eIns, p7⟩; simp only [hp7] at h
                                                            cases eIns <;> try (simp at h; done)
                                                            simpa [hp3, hp4, hp5, hp6, hp7] using h
                              · have hf : cTy.is64 = false := by cases hb : cTy.is64 <;> simp_all
                                simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
                                refine ⟨[], p2, MatchesAt.refl body p2 hm2.2.1, by simp,
                                  by simp [validateSInstrs, wasmValType, hf], ?_⟩
                                cases hp3 : expectInstr body p2 with
                                | none => simp [hp3] at h
                                | some pr3 =>
                                    rcases pr3 with ⟨ifIns, p3⟩; simp only [hp3] at h
                                    cases ifIns <;> try (simp at h; done)
                                    rename_i bt; cases bt <;> try (simp at h; done)
                                    cases hp4 : checkEdgeTransfer f fp hold1 body p3 tt ta (UInt32.ofNat (numBlocks - blkIdx)) with
                                    | none => simp [hp4] at h
                                    | some p4 =>
                                        simp only [hp4] at h
                                        cases hp5 : expectInstr body p4 with
                                        | none => simp [hp5] at h
                                        | some pr5 =>
                                            rcases pr5 with ⟨elIns, p5⟩; simp only [hp5] at h
                                            cases elIns <;> simp at h
                                            cases hp6 : checkEdgeTransfer f fp hold1 body p5 et ea (UInt32.ofNat (numBlocks - blkIdx)) with
                                            | none => simp [hp6] at h
                                            | some p6 =>
                                                simp only [hp6] at h
                                                cases hp7 : expectInstr body p6 with
                                                | none => simp [hp7] at h
                                                | some pr7 =>
                                                    rcases pr7 with ⟨eIns, p7⟩; simp only [hp7] at h
                                                    cases eIns <;> try (simp at h; done)
                                                    simpa [hp3, hp4, hp5, hp6, hp7] using h
                            obtain ⟨sC, p2b, hmC, hpC, hvC, hif⟩ := hcond
                            cases hp3 : expectInstr body p2b with
                            | none => simp [hp3] at hif
                            | some pr3 =>
                                rcases pr3 with ⟨ifIns, p3⟩; simp only [hp3] at hif
                                cases ifIns <;> try (simp at hif; done)
                                rename_i bt; cases bt <;> try (simp at hif; done)
                                cases hp4 : checkEdgeTransfer f fp hold1 body p3 tt ta (UInt32.ofNat (numBlocks - blkIdx)) with
                                | none => simp [hp4] at hif
                                | some p4 =>
                                    simp only [hp4] at hif
                                    cases hp5 : expectInstr body p4 with
                                    | none => simp [hp5] at hif
                                    | some pr5 =>
                                        rcases pr5 with ⟨elIns, p5⟩; simp only [hp5] at hif
                                        cases elIns <;> simp at hif
                                        cases hp6 : checkEdgeTransfer f fp hold1 body p5 et ea (UInt32.ofNat (numBlocks - blkIdx)) with
                                        | none => simp [hp6] at hif
                                        | some p6 =>
                                            simp only [hp6] at hif
                                            cases hp7 : expectInstr body p6 with
                                            | none => simp [hp7] at hif
                                            | some pr7 =>
                                                rcases pr7 with ⟨eIns, p7⟩; simp only [hp7] at hif
                                                cases eIns <;> simp at hif; subst hif
                                                have hlblIf : (([] :: labels)[(UInt32.ofNat (numBlocks - blkIdx)).toNat]?) = some [] := by
                                                  by_cases hlt32 : numBlocks - blkIdx < 2 ^ 32
                                                  · have hdIfNat : (UInt32.ofNat (numBlocks - blkIdx)).toNat = numBlocks - blkIdx :=
                                                      Nat.mod_eq_of_lt hlt32
                                                    rw [hdIfNat, show numBlocks - blkIdx = (numBlocks - 1 - blkIdx) + 1 by omega]
                                                    simpa using hdepthLoop
                                                  · have heq32 : numBlocks - blkIdx = 2 ^ 32 := by omega
                                                    rw [heq32]; simp
                                                obtain ⟨sThen, hmThen, hpThen, hvThen⟩ :=
                                                  checkEdgeTransfer_spec (m := wm) (locals := locals) (labels := [] :: labels)
                                                    (retTys := retTys) hvalLocs hpcLoc hlblIf (checkEdgeArgs_types htermOk.2.1) hp4
                                                obtain ⟨sElse, hmElse, hpElse, hvElse⟩ :=
                                                  checkEdgeTransfer_spec (m := wm) (locals := locals) (labels := [] :: labels)
                                                    (retTys := retTys) hvalLocs hpcLoc hlblIf (checkEdgeArgs_types htermOk.2.2) hp6
                                                have hmAll : MatchesAt body pos p7
                                                    ((BlockShape.brIf (sPre ++ [.localGet cLoc] ++ sC) sThen sElse).toRaw) := by
                                                  unfold BlockShape.toRaw
                                                  simpa [List.append_assoc] using
                                                    (((((((hmPre.trans hm2).trans hmC).trans (MatchesAt_of_expectInstr hp3)).trans
                                                      hmThen).trans (MatchesAt_of_expectInstr hp5)).trans hmElse).trans
                                                      (MatchesAt_of_expectInstr hp7))
                                                have hvAll : validateSInstrs wm locals labels retTys
                                                    { stack := [], unreachable := false }
                                                    (BlockShape.brIf (sPre ++ [.localGet cLoc] ++ sC) sThen sElse).toSInstrs =
                                                    some { stack := [], unreachable := false } := by
                                                  unfold BlockShape.toSInstrs
                                                  exact validateSInstrs_append
                                                    (validateSInstrs_map_append (validateSInstrs_map_append hvPre hvGet) hvC)
                                                    (by simp [validateSInstrs, validateSInstr, blockResultTypes,
                                                          popExpect, hvThen, hvElse, checkEndStack,
                                                          popExpectList, popExpectListRev, pushList])
                                                refine ⟨.brIf (sPre ++ [.localGet cLoc] ++ sC) sThen sElse, hmAll,
                                                  ⟨IsPlain_append (IsPlain_append hpPre (by intro i hi; simp at hi; subst hi; trivial)) hpC,
                                                    hpThen, hpElse⟩,
                                                  { stack := [], unreachable := false }, hvAll, rfl⟩

private theorem checkBlocksAt_parse_and_validate {opt : ModuleV2} {wm : Module} {f : FunctionV2}
    {fp : WasmV2FuncPlan} {locals : List ValType} {outerLabels : List (List ValType)}
    {retTys : List ValType} {body : List Instr} {pos np bk numBlocks : Nat}
    (hpos : pos ≤ body.length)
    (hmemOk : opt.memSize ≠ 0 → !wm.memories.isEmpty = true)
    (hvalLocs : ∀ (id : Nat) (ty : IntTy), f.valueTypes[id]? = some ty →
      ∃ loc, fp.valLocals[id]? = some loc ∧ locals[loc.toNat]? = some (wasmValType ty))
    (hpcLoc : locals[fp.pcLocal.toNat]? = some .i32)
    (hretTys : retTys = [wasmValType f.retTy])
    (houter0 : outerLabels[0]? = some [])
    (hfuncSig : ∀ c cf, opt.functions[c]? = some cf →
      ∃ ft, moduleFuncType wm c = some ft ∧
        ft.results = [wasmValType cf.retTy] ∧
        ∀ cb0, cf.blocks[0]? = some cb0 →
          ft.params.length = cb0.params.length ∧
          ∀ (k p : Nat) (ty : IntTy), cb0.params[k]? = some p → cf.valueTypes[p]? = some ty →
            ft.params[k]? = some (wasmValType ty))
    (hnb : numBlocks ≤ 2 ^ 32)
    (hfval : validateFunctionV2 opt f = true)
    (h : checkBlocksAt opt f fp body pos bk numBlocks = some np) :
    ∃ shs : List BlockShape,
      shs.length = numBlocks - bk ∧
      MatchesAt body pos np (shs.flatMap (fun sh => .end :: sh.toRaw)) ∧
      (∀ sh ∈ shs, match sh with
        | .flat raw => ∀ i ∈ raw, IsPlain i
        | .brIf pre t e => (∀ i ∈ pre, IsPlain i) ∧ (∀ i ∈ t, IsPlain i) ∧ (∀ i ∈ e, IsPlain i)) ∧
      (∀ i sh, shs[i]? = some sh →
        ∃ st, validateSInstrs wm locals (List.replicate (shs.length - 1 - i) [] ++ outerLabels)
          retTys { stack := [], unreachable := false } sh.toSInstrs = some st ∧ st.stack = []) := by
  by_cases hge : bk ≥ numBlocks
  · rw [checkBlocksAt_unfold] at h; simp only [hge, ↓reduceIte] at h; cases h
    exact ⟨[], by simp; omega, MatchesAt.refl body pos hpos, by simp, by intro i _ hi; simp at hi⟩
  · rw [checkBlocksAt_unfold] at h; simp only [hge, ↓reduceIte] at h
    cases hp1 : expectInstr body pos with
    | none => simp [hp1] at h
    | some pr1 =>
        rcases pr1 with ⟨eIns, p1⟩; simp only [hp1] at h
        cases eIns <;> simp at h
        cases hblk : f.blocks[bk]? with
        | none => simp [hblk] at h
        | some blk =>
            simp only [hblk] at h
            cases hcb : checkBlock opt f fp body p1 bk blk numBlocks with
            | none => simp [hcb] at h
            | some p2 =>
                simp only [hcb] at h
                have hm1 := MatchesAt_of_expectInstr hp1
                obtain ⟨_, _, dG1, dB1, dG2, dB2, _, hbi, htermOk⟩ := validateFunctionV2_block_ok hfval bk blk hblk
                obtain ⟨sh, hmSh, hpSh, stSh, hvSh, hsSh⟩ :=
                  checkBlock_parse_and_validate hm1.2.1 hmemOk hvalLocs hpcLoc hretTys houter0
                    hfuncSig hnb ⟨dG1, dB1, dG2, dB2, hbi, htermOk⟩ hcb
                obtain ⟨shs, hlen, hmRest, hpRest, hvRest⟩ :=
                  checkBlocksAt_parse_and_validate hmSh.2.1 hmemOk hvalLocs hpcLoc hretTys houter0
                    hfuncSig hnb hfval h
                refine ⟨sh :: shs, by simp [hlen]; omega,
                  by simpa [List.flatMap_cons, List.cons_append, List.append_assoc] using (hm1.trans hmSh).trans hmRest,
                  fun s hs => by rcases List.mem_cons.mp hs with rfl | hs; exact hpSh; exact hpRest s hs,
                  ?_⟩
                intro i s hi
                cases i with
                | zero =>
                    simp at hi; subst hi
                    have hidxEq : (sh :: shs).length - 1 - 0 = numBlocks - 1 - bk := by simp [hlen]; omega
                    exact ⟨stSh, by rw [hidxEq]; exact hvSh, hsSh⟩
                | succ i' =>
                    have := hvRest i' s (by simpa using hi)
                    simpa [List.length_cons, Nat.sub_sub, Nat.add_comm] using this
termination_by numBlocks - bk

private theorem checkFunctionBool_validateFuncBody {opt : ModuleV2} {wm : Module}
    {fi : Nat} {f : FunctionV2} {fp : WasmV2FuncPlan} {tidx : UInt32} {cb : CodeBody} {ft : FuncType}
    (hopt : validateModuleV2 opt = true)
    (hmemOk : opt.memSize ≠ 0 → !wm.memories.isEmpty = true)
    (ht : wm.types[tidx.toNat]? = some ft)
    (hft : checkFuncType f ft = true)
    (hfuncSig : ∀ c cf, opt.functions[c]? = some cf →
      ∃ ft', moduleFuncType wm c = some ft' ∧
        ft'.results = [wasmValType cf.retTy] ∧
        ∀ cb0, cf.blocks[0]? = some cb0 →
          ft'.params.length = cb0.params.length ∧
          ∀ (k p : Nat) (ty : IntTy), cb0.params[k]? = some p → cf.valueTypes[p]? = some ty →
            ft'.params[k]? = some (wasmValType ty))
    (hf : opt.functions[fi]? = some f)
    (hcb : checkFunctionBool opt f fp cb = true) :
    validateFuncBody wm tidx cb = true := by
  have hfval : validateFunctionV2 opt f = true := by
    unfold validateModuleV2 at hopt
    simp only [Bool.and_eq_true, List.all_eq_true] at hopt
    exact hopt.2 f (List.mem_of_getElem? hf)
  unfold checkFunctionBool at hcb
  dsimp only at hcb
  by_cases hbad0 : (f.blocks.length == 0 || decide (f.blocks.length ≥ noVal.toNat) || decide (f.valueTypes.length ≥ noVal.toNat)) = true
  · simp [hbad0] at hcb
  · simp only [hbad0, Bool.false_eq_true, ↓reduceIte] at hcb
    have hnbPos : 0 < f.blocks.length := by
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbad0; omega
    cases hex : expandLocalGroups cb.localGroups with
    | none => simp [hex] at hcb
    | some extra =>
        simp only [hex] at hcb
        by_cases hempty : extra.isEmpty = true
        · simp [hempty] at hcb
        · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hcb
          by_cases htot : (decide (f.paramCount + extra.length > 0xFFFFFFFF) ||
              fp.pcLocal.toNat != f.paramCount + extra.length - 1) = true
          · simp [htot] at hcb
          · simp only [htot, Bool.false_eq_true, ↓reduceIte] at hcb
            have htotOk : f.paramCount + extra.length ≤ 0xFFFFFFFF ∧
                fp.pcLocal.toNat = f.paramCount + extra.length - 1 := by
              have : ¬(decide (f.paramCount + extra.length > 0xFFFFFFFF) ||
                  fp.pcLocal.toNat != f.paramCount + extra.length - 1) = true := htot
              simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not,
                bne_eq_false_iff_eq] at this
              exact ⟨by omega, this.2⟩
            by_cases hpcT : (!localHasType f extra fp.pcLocal .i32) = true
            · simp [hpcT] at hcb
            · simp only [hpcT, Bool.false_eq_true, ↓reduceIte] at hcb
              by_cases hvlLen : (fp.valLocals.length != f.valueTypes.length) = true
              · simp [hvlLen] at hcb
              · simp only [hvlLen, Bool.false_eq_true, ↓reduceIte] at hcb
                by_cases hvlOk : (!checkValLocalsAt f fp extra 0) = true
                · simp [hvlOk] at hcb
                · simp only [hvlOk, Bool.false_eq_true, ↓reduceIte] at hcb
                  by_cases hepOk : (!checkEntryParamLocsAt f fp 0 f.paramCount) = true
                  · simp [hepOk] at hcb
                  · simp only [hepOk, Bool.false_eq_true, ↓reduceIte] at hcb
                    have hpcLoc : (ft.params ++ extra)[fp.pcLocal.toNat]? = some .i32 := by
                      have : localHasType f extra fp.pcLocal .i32 = true := by simpa using hpcT
                      unfold localHasType at this
                      split at this
                      · rename_i vt hflt
                        simp only [beq_iff_eq] at this; subst this
                        exact funcLocalType_eq_allLocals hft hflt
                      · cases this
                    have hvalLocs : ∀ (id : Nat) (ty : IntTy), f.valueTypes[id]? = some ty →
                        ∃ loc, fp.valLocals[id]? = some loc ∧ (ft.params ++ extra)[loc.toNat]? = some (wasmValType ty) := by
                      intro id ty hty
                      have hok : checkValLocalsAt f fp extra 0 = true := by simpa using hvlOk
                      obtain ⟨loc, hvl, _, hlht⟩ := checkValLocalsAt_spec hok id ty (Nat.zero_le _) hty
                      unfold localHasType at hlht
                      split at hlht
                      · rename_i vt hflt
                        simp only [beq_iff_eq] at hlht; subst hlht
                        exact ⟨loc, hvl, funcLocalType_eq_allLocals hft hflt⟩
                      · cases hlht
                    have hftRes : ft.results = [wasmValType f.retTy] := by
                      unfold checkFuncType at hft
                      split at hft; · cases hft
                      split at hft; · cases hft
                      simp only [Bool.and_eq_true, beq_iff_eq] at hft; exact hft.2
                    have hparamLoc : ∀ i, i < f.paramCount → ∃ vt, (ft.params ++ extra)[i]? = some vt ∧
                        ∀ b0 pid ty, f.blocks[0]? = some b0 → b0.params[i]? = some pid →
                          f.valueTypes[pid]? = some ty → vt = wasmValType ty := by
                      intro i hi
                      have hft' := hft; unfold checkFuncType at hft'
                      cases hb0 : f.blocks[0]? with
                      | none => simp [hb0] at hft'
                      | some b0 =>
                          simp only [hb0] at hft'
                          by_cases hbadl : (b0.params.length != f.paramCount || ft.params.length != f.paramCount) = true
                          · simp [hbadl] at hft'
                          · simp only [hbadl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hft'
                            obtain ⟨_, pid, fpt, ty, hb0', hp', hfpt, hty, hveq⟩ :=
                              checkFuncTypeParamsAt_spec hft'.1 i (Nat.zero_le _) hi
                            rw [hb0] at hb0'; cases hb0'
                            refine ⟨fpt, by rw [List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hfpt).1; omega)]; exact hfpt, ?_⟩
                            intro b0'' pid'' ty'' hb0'' hp'' hty''
                            cases hb0''; rw [hp'] at hp''; cases hp''; rw [hty] at hty''; cases hty''
                            exact hveq
                    -- Now parse the body structure directly
                    cases h1 : checkEntryParamMasksAt f cb.body 0 0 f.paramCount with
                    | none => simp [h1] at hcb
                    | some p1 =>
                        simp only [h1] at hcb
                        cases h2 : expectInstr cb.body p1 with
                        | none => simp [h2] at hcb
                        | some pr2 =>
                            rcases pr2 with ⟨lIns, p2⟩; simp only [h2] at hcb
                            cases lIns <;> simp at hcb
                            rename_i lbt; cases lbt <;> simp at hcb
                            cases h3 : checkOpenBlocksAt cb.body p2 f.blocks.length with
                            | none => simp [h3] at hcb
                            | some p3 =>
                                simp only [h3] at hcb
                                cases h4 : expectLocalGet cb.body p3 fp.pcLocal with
                                | none => simp [h4] at hcb
                                | some p4 =>
                                    simp only [h4] at hcb
                                    cases h5 : expectInstr cb.body p4 with
                                    | none => simp [h5] at hcb
                                    | some pr5 =>
                                        rcases pr5 with ⟨btIns, p5⟩; simp only [h5] at hcb
                                        cases btIns <;> simp at hcb
                                        rename_i labels defLbl
                                        rcases hcb with ⟨⟨⟨hbtLen, hdefEq⟩, hbtLabels⟩, hcb⟩
                                        have hbtOk : labels.length = f.blocks.length ∧
                                            defLbl.toNat = f.blocks.length - 1 ∧
                                            checkBrTableLabelsAt labels 0 = true :=
                                          ⟨hbtLen, hdefEq, hbtLabels⟩
                                        have hnb32 : f.blocks.length ≤ 2 ^ 32 := by
                                          have hdlt : defLbl.toNat < 2 ^ 32 := defLbl.toBitVec.isLt
                                          omega
                                        cases h6 : checkBlocksAt opt f fp cb.body p5 0 f.blocks.length with
                                        | none => simp [h6] at hcb
                                        | some p6 =>
                                            simp only [h6] at hcb
                                            cases h7 : expectInstr cb.body p6 with
                                            | none => simp [h7] at hcb
                                            | some pr7 =>
                                                rcases pr7 with ⟨u1, p7⟩; simp only [h7] at hcb
                                                cases u1 <;> simp at hcb
                                                cases h8 : expectInstr cb.body p7 with
                                                | none => simp [h8] at hcb
                                                | some pr8 =>
                                                    rcases pr8 with ⟨e1, p8⟩; simp only [h8] at hcb
                                                    cases e1 <;> simp at hcb
                                                    cases h9 : expectInstr cb.body p8 with
                                                    | none => simp [h9] at hcb
                                                    | some pr9 =>
                                                        rcases pr9 with ⟨u2, p9⟩; simp only [h9] at hcb
                                                        cases u2 <;> simp at hcb
                                                        cases h10 : expectInstr cb.body p9 with
                                                        | none => simp [h10] at hcb
                                                        | some pr10 =>
                                                            rcases pr10 with ⟨e2, p10⟩; simp only [h10] at hcb
                                                            cases e2 <;> simp at hcb
                                                            have hp10 : p10 = cb.body.length := by simpa using hcb
                                                            have hm2 := MatchesAt_of_expectInstr h2
                                                            have hm3 := checkOpenBlocksAt_spec hm2.2.1 h3
                                                            have hm4 := MatchesAt_of_expectLocalGet h4
                                                            have hm5 := MatchesAt_of_expectInstr h5
                                                            have hm7 := MatchesAt_of_expectInstr h7
                                                            have hm8 := MatchesAt_of_expectInstr h8
                                                            have hm9 := MatchesAt_of_expectInstr h9
                                                            have hm10 := MatchesAt_of_expectInstr h10
                                                            obtain ⟨sMask, hm1, hpMask, hvMask⟩ :=
                                                              checkEntryParamMasksAt_spec (m := wm) (locals := ft.params ++ extra)
                                                                (labels := [ft.results]) (retTys := ft.results)
                                                                (Nat.zero_le _) (by omega) hft hparamLoc h1
                                                            obtain ⟨shs, hshLen, hm6, hpShs, hvShs⟩ :=
                                                              checkBlocksAt_parse_and_validate (wm := wm) (locals := ft.params ++ extra)
                                                                (outerLabels := [[], ft.results]) (retTys := ft.results)
                                                                hm5.2.1 hmemOk hvalLocs hpcLoc hftRes rfl hfuncSig hnb32 hfval h6
                                                            have hshLenEq : shs.length = f.blocks.length := by omega
                                                            have hbodyEq : cb.body = sMask ++ [.loop .empty] ++
                                                                List.replicate shs.length (.block .empty) ++
                                                                [.localGet fp.pcLocal, .brTable labels defLbl] ++
                                                                shs.flatMap (fun sh => .end :: sh.toRaw) ++
                                                                [.unreachable, .end, .unreachable, .end] := by
                                                              have hmAll := (((((((((hm1.trans hm2).trans hm3).trans hm4).trans hm5).trans hm6).trans hm7).trans hm8).trans hm9).trans hm10)
                                                              have := hmAll.2.2
                                                              rw [hp10] at this
                                                              simpa [hshLenEq, List.drop_zero, List.drop_length, List.append_assoc] using this
                                                            let dispatch : List SInstr :=
                                                              [.plain (.localGet fp.pcLocal), .plain (.brTable labels defLbl)]
                                                            let sbody : List SInstr :=
                                                              sMask.map .plain ++
                                                                [.loop .empty (wrapBlockRange dispatch (shs.map BlockShape.toSInstrs) ++ [.plain .unreachable]),
                                                                 .plain .unreachable]
                                                            have hstruct : structureBody cb.body = some sbody := by
                                                              unfold structureBody
                                                              rw [hbodyEq]
                                                              simp only [List.append_assoc, List.cons_append, List.nil_append]
                                                              rw [structureLoop_plain_append [] [] sMask _ hpMask]
                                                              simp only [List.append_nil, structureLoop]
                                                              rw [structureLoop_replicate_blocks shs.length
                                                                [.loop .empty (sMask.map .plain).reverse] _]
                                                              have hdisp : ∀ x ∈ ([.localGet fp.pcLocal, .brTable labels defLbl] : List Instr), IsPlain x := by
                                                                intro x hx; simp at hx; rcases hx with rfl | rfl <;> trivial
                                                              rw [show Instr.localGet fp.pcLocal :: Instr.brTable labels defLbl ::
                                                                    (List.flatMap (fun sh => Instr.end :: sh.toRaw) shs ++
                                                                      [Instr.unreachable, Instr.end, Instr.unreachable, Instr.end]) =
                                                                    [Instr.localGet fp.pcLocal, Instr.brTable labels defLbl] ++
                                                                    (List.flatMap (fun sh => Instr.end :: sh.toRaw) shs ++
                                                                      [Instr.unreachable, Instr.end, Instr.unreachable, Instr.end]) from rfl]
                                                              have hmid := structureLoop_plain_append
                                                                (List.replicate shs.length (OpenFrame.block .empty []) ++
                                                                  [.loop .empty (sMask.map SInstr.plain).reverse])
                                                                [] [.localGet fp.pcLocal, .brTable labels defLbl]
                                                                (List.flatMap (fun sh => Instr.end :: sh.toRaw) shs ++
                                                                  [Instr.unreachable, Instr.end, Instr.unreachable, Instr.end]) hdisp
                                                              rw [hmid]
                                                              simp only [List.append_nil]
                                                              have hdispRev : (([.localGet fp.pcLocal, .brTable labels defLbl] : List Instr).map SInstr.plain).reverse = dispatch.reverse := rfl
                                                              rw [hdispRev]
                                                              rw [structureLoop_blockShapes_seq [.loop .empty (sMask.map SInstr.plain).reverse] dispatch shs
                                                                [.unreachable, .end, .unreachable, .end] hpShs]
                                                              simp only [structureLoop, sbody, List.reverse_cons,
                                                                List.nil_append, List.cons_append,
                                                                List.append_assoc, List.reverse_reverse]
                                                            -- Validate dispatch + wrapBlockRange + loop + trailing unreachable
                                                            have hvDisp : validateSInstrs wm (ft.params ++ extra)
                                                                (List.replicate shs.length [] ++ [[], ft.results]) ft.results
                                                                { stack := [], unreachable := false } dispatch =
                                                                some { stack := [], unreachable := true } := by
                                                              have hdef : (List.replicate shs.length ([] : List ValType) ++ [[], ft.results])[defLbl.toNat]? = some [] := by
                                                                rw [hbtOk.2.1, List.getElem?_append_left (by rw [List.length_replicate]; omega),
                                                                  List.getElem?_replicate]
                                                                simp [show f.blocks.length - 1 < shs.length by omega]
                                                              have hall : labels.all (fun l =>
                                                                  (List.replicate shs.length ([] : List ValType) ++ [[], ft.results])[l.toNat]? == some []) = true := by
                                                                rw [List.all_eq_true]
                                                                intro l hl
                                                                obtain ⟨i, hilt, rfl⟩ := List.mem_iff_getElem.mp hl
                                                                have heqi := checkBrTableLabelsAt_eq hbtOk.2.2 i (Nat.zero_le _) hilt
                                                                have hltNat : labels[i].toNat = i := by
                                                                  rw [List.getElem?_eq_getElem hilt] at heqi; simpa using heqi
                                                                rw [hltNat, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
                                                                simp [show i < shs.length by omega]
                                                              simp [dispatch, validateSInstrs, validateSInstr, validatePlain,
                                                                hpcLoc, pushList, popExpect, hdef, hall, popExpectList, popExpectListRev]
                                                            obtain ⟨stWrap, hvWrap, hsWrap⟩ :=
                                                              validateSInstrs_wrapBlockRange_gen dispatch (shs.map BlockShape.toSInstrs)
                                                                ⟨{ stack := [], unreachable := true }, by simpa using hvDisp, rfl⟩
                                                                (fun i b hb => by
                                                                  simp only [List.getElem?_map] at hb
                                                                  cases hsi : shs[i]? with
                                                                  | none => simp [hsi] at hb
                                                                  | some sh =>
                                                                      simp only [hsi, Option.map_some] at hb; cases hb
                                                                      simpa using hvShs i sh hsi)
                                                            have hvLoopBody : validateSInstrs wm (ft.params ++ extra) [[], ft.results] ft.results
                                                                { stack := [], unreachable := false }
                                                                (wrapBlockRange dispatch (shs.map BlockShape.toSInstrs) ++ [.plain .unreachable]) =
                                                                some { stack := [], unreachable := true } :=
                                                              validateSInstrs_append hvWrap
                                                                (by simp [validateSInstrs, validateSInstr, validatePlain])
                                                            have hvBody : validateSInstrs wm (ft.params ++ extra) [ft.results] ft.results
                                                                { stack := [], unreachable := false } sbody =
                                                                some { stack := [], unreachable := true } := by
                                                              have hvLoop : validateSInstrs wm (ft.params ++ extra) [ft.results] ft.results
                                                                  { stack := [], unreachable := false }
                                                                  [.loop .empty (wrapBlockRange dispatch (shs.map BlockShape.toSInstrs) ++ [.plain .unreachable]),
                                                                   .plain .unreachable] =
                                                                  some { stack := [], unreachable := true } := by
                                                                simp [validateSInstrs, validateSInstr, blockResultTypes,
                                                                  hvLoopBody, checkEndStack, popExpectList, popExpectListRev,
                                                                  pushList, validatePlain]
                                                              exact validateSInstrs_append hvMask hvLoop
                                                            have hpopU : ∀ (zs : List ValType),
                                                                popExpectListRev { stack := [], unreachable := true } zs =
                                                                  some { stack := [], unreachable := true } := by
                                                              intro zs; induction zs <;> simp [popExpectListRev, popExpect, *]
                                                            unfold validateFuncBody
                                                            simp [ht, hex, hstruct, hvBody, checkEndStack, popExpectList, hpopU]

private theorem validateAllFuncs_of_idx {wm : Module} {tidxs : List UInt32} {cbs : List CodeBody}
    (hlen : tidxs.length = cbs.length)
    (h : ∀ (k : Nat) (tidx : UInt32) (cb : CodeBody), tidxs[k]? = some tidx → cbs[k]? = some cb → validateFuncBody wm tidx cb = true) :
    validateAllFuncs wm tidxs cbs = true := by
  induction tidxs generalizing cbs with
  | nil => cases cbs; rfl; simp at hlen
  | cons t ts ih =>
      cases cbs with
      | nil => simp at hlen
      | cons c cs =>
          simp only [validateAllFuncs, Bool.and_eq_true]
          exact ⟨h 0 t c (by simp) (by simp),
            ih (by simpa using hlen) (fun k t' c' ht' hc' => h (k + 1) t' c' (by simpa using ht') (by simpa using hc'))⟩

private theorem checkModuleStructure_spec {opt : ModuleV2} {wm : Module}
    (hmem : opt.memSize ≤ 4294967296)
    (h : checkModuleStructure opt wm = true) :
    0 < opt.functions.length ∧
    opt.entryFunc < opt.functions.length ∧
    wm.types.length = opt.functions.length ∧
    wm.funcs.length = opt.functions.length ∧
    wm.codes.length = opt.functions.length ∧
    (∀ k, k < opt.functions.length →
      ∃ f ft, k < 2 ^ 32 ∧ wm.funcs[k]? = some (UInt32.ofNat k) ∧
        opt.functions[k]? = some f ∧ wm.types[k]? = some ft ∧ checkFuncType f ft = true) ∧
    wm.memories.length ≤ 1 ∧
    wm.memories.all validMemLimits = true ∧
    uniqueExportNames wm.exports = true ∧
    wm.exports.all (validExport wm) = true ∧
    (opt.memSize = 0 → wm.memories = [] ∧ wm.exports = [{ name := mainExportName, desc := .func (UInt32.ofNat opt.entryFunc) }]) ∧
    (opt.memSize ≠ 0 →
      ∃ mem0, wm.memories = [mem0] ∧
        mem0.min.toNat = wasmMemPages opt.memSize ∧
        mem0.max = some mem0.min ∧
        wm.exports = [{ name := mainExportName, desc := .func (UInt32.ofNat opt.entryFunc) },
                      { name := memoryExportName, desc := .mem 0 }]) := by
  unfold checkModuleStructure at h
  dsimp only at h
  by_cases h1 : (opt.functions.length == 0 || decide (opt.entryFunc ≥ opt.functions.length)) = true
  · simp [h1] at h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    have hne : 0 < opt.functions.length ∧ opt.entryFunc < opt.functions.length := by
      have : ¬(opt.functions.length == 0 || decide (opt.entryFunc ≥ opt.functions.length)) = true := h1
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at this
      omega
    by_cases h2 : (wm.types.length != opt.functions.length ||
        wm.funcs.length != opt.functions.length ||
        wm.codes.length != opt.functions.length) = true
    · simp [h2] at h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      have hlens : wm.types.length = opt.functions.length ∧
          wm.funcs.length = opt.functions.length ∧
          wm.codes.length = opt.functions.length := by
        have : ¬(wm.types.length != opt.functions.length ||
            wm.funcs.length != opt.functions.length ||
            wm.codes.length != opt.functions.length) = true := h2
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
      by_cases h3 : (!checkFuncSigsAt opt wm 0 opt.functions.length) = true
      · simp [h3] at h
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        have hsigs : ∀ k, k < opt.functions.length →
            ∃ f ft, k < 2 ^ 32 ∧ wm.funcs[k]? = some (UInt32.ofNat k) ∧
              opt.functions[k]? = some f ∧ wm.types[k]? = some ft ∧ checkFuncType f ft = true :=
          fun k hk => checkFuncSigsAt_spec (by simpa using h3) k (Nat.zero_le _) hk
        have hent32 : opt.entryFunc < 2 ^ 32 := by
          obtain ⟨_, _, hk32, _, _, _, _⟩ := hsigs opt.entryFunc hne.2
          exact hk32
        by_cases hz : (opt.memSize == 0) = true
        · simp only [hz, ↓reduceIte] at h
          have hzEq : opt.memSize = 0 := beq_iff_eq.mp hz
          cases hm : wm.memories with
          | cons _ _ => simp [hm] at h
          | nil =>
              cases he : wm.exports with
              | nil => simp [hm, he] at h
              | cons ex0 rest =>
                  cases rest with
                  | cons _ _ => simp [hm, he] at h
                  | nil =>
                      simp only [hm, he, Bool.and_eq_true, beq_iff_eq] at h
                      rcases h with ⟨hname, hdesc⟩
                      have hex0 : ex0 = { name := mainExportName, desc := .func (UInt32.ofNat opt.entryFunc) } := by
                        cases ex0; simp_all
                      subst hex0
                      have hve : validExport wm { name := mainExportName, desc := .func (UInt32.ofNat opt.entryFunc) } = true := by
                        simp only [validExport, decide_eq_true_eq, hlens.2.1]
                        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hne.2
                      exact ⟨hne.1, hne.2, hlens.1, hlens.2.1, hlens.2.2, hsigs,
                        by simp, by simp, by simp [uniqueExportNames], by simp [hve],
                        fun _ => ⟨rfl, rfl⟩, fun hc => absurd hzEq hc⟩
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
          have hnz : opt.memSize ≠ 0 := by simpa [beq_eq_false_iff_ne] using hz
          cases hm : wm.memories with
          | nil => simp [hm] at h
          | cons mem0 ms =>
              cases ms with
              | cons _ _ => simp [hm] at h
              | nil =>
                  cases he : wm.exports with
                  | nil => simp [hm, he] at h
                  | cons ex0 rest =>
                      cases rest with
                      | nil => simp [hm, he] at h
                      | cons ex1 rest2 =>
                          cases rest2 with
                          | cons _ _ => simp [hm, he] at h
                          | nil =>
                              simp only [hm, he, Bool.and_eq_true, beq_iff_eq] at h
                              rcases h with ⟨⟨⟨⟨hlim, hname0⟩, hdesc0⟩, hname1⟩, hdesc1⟩
                              unfold memLimitsEq at hlim
                              simp only [Bool.and_eq_true, beq_iff_eq] at hlim
                              have hmin := hlim.1
                              cases hmax : mem0.max with
                              | none => simp [hmax] at hlim
                              | some mx =>
                                  simp only [hmax, beq_iff_eq] at hlim
                                  have hmxEq : mx = mem0.min := u32_eq_of_toNat (by omega)
                                  have ⟨_, hpagesLe⟩ := wasmMemPages_bounds (by omega) hmem
                                  have hml : validMemLimits mem0 = true := by
                                    simp [validMemLimits, hmin, hmax, hmxEq, hpagesLe]
                                  have hex0 : ex0 = { name := mainExportName, desc := .func (UInt32.ofNat opt.entryFunc) } := by
                                    cases ex0; simp_all
                                  have hex1 : ex1 = { name := memoryExportName, desc := .mem 0 } := by
                                    cases ex1; simp_all
                                  subst hex0; subst hex1
                                  have huniq : uniqueExportNames
                                      [{ name := mainExportName, desc := .func (UInt32.ofNat opt.entryFunc) },
                                       { name := memoryExportName, desc := .mem 0 }] = true := by
                                    simp [uniqueExportNames, mainExportName, memoryExportName]
                                  have hve0 : validExport wm { name := mainExportName, desc := .func (UInt32.ofNat opt.entryFunc) } = true := by
                                    simp only [validExport, decide_eq_true_eq, hlens.2.1]
                                    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hne.2
                                  have hve1 : validExport wm { name := memoryExportName, desc := .mem 0 } = true := by
                                    simp [validExport, hm]
                                  exact ⟨hne.1, hne.2, hlens.1, hlens.2.1, hlens.2.2, hsigs,
                                    by simp, by simp [hml], huniq, by simp [hve0, hve1],
                                    fun hc => absurd hc hnz,
                                    fun _ => ⟨mem0, rfl, hmin, by rw [hmax, hmxEq], rfl⟩⟩

private theorem validateWasmV2_extract {opt : ModuleV2} {plan : WasmV2Plan}
    {wasmBytes : List UInt8} (hval : validateWasmV2 opt plan wasmBytes = true) :
    validateModuleV2 opt = true ∧
    ∃ wm, decodeWasmV2Module wasmBytes = some wm ∧
      checkModuleStructure opt wm = true ∧
      plan.funcs.length = opt.functions.length ∧
      checkFunctionsAt opt plan wm 0 opt.functions.length = true := by
  unfold validateWasmV2 at hval
  by_cases hopt : (!validateModuleV2 opt) = true
  · simp [hopt] at hval
  · simp only [hopt, Bool.false_eq_true, ↓reduceIte] at hval
    cases hdec : decodeWasmV2Module wasmBytes with
    | none => simp [hdec] at hval
    | some wm =>
        simp only [hdec] at hval
        by_cases hms : (!checkModuleStructure opt wm) = true
        · simp [hms] at hval
        · simp only [hms, Bool.false_eq_true, ↓reduceIte] at hval
          by_cases hpl : (plan.funcs.length != opt.functions.length) = true
          · simp [hpl] at hval
          · simp only [hpl, Bool.false_eq_true, ↓reduceIte] at hval
            exact ⟨by simpa using hopt, wm, rfl, by simpa using hms,
              by simpa [bne_eq_false_iff_eq] using hpl, hval⟩

/-- **Gate 2 Static Validity Theorem:** any `.wasm` binary accepted by `validateWasmV2`
    decodes cleanly under the strict Core 1.0 MVP binary decoder and passes `validateModule`. -/
theorem validateWasmV2_valid_module
    (opt : ModuleV2) (plan : WasmV2Plan) (wasmBytes : List UInt8)
    (hmem : opt.memSize ≤ 4294967296)
    (hval : validateWasmV2 opt plan wasmBytes = true) :
    ∃ wasmMod, decodeWasmV2Module wasmBytes = some wasmMod ∧ validateModule wasmMod = true := by
  obtain ⟨hopt, wm, hdec, hms, _, hfuns⟩ := validateWasmV2_extract hval
  obtain ⟨_, _, _, hfl, hcl, hsigs, hmlen, hmlim, huniq, hvexp, hmem0, hmemPos⟩ :=
    checkModuleStructure_spec hmem hms
  have hmemOk : opt.memSize ≠ 0 → !wm.memories.isEmpty = true := by
    intro hnz; obtain ⟨mem0, hm, _, _, _⟩ := hmemPos hnz; simp [hm]
  have hfuncSig : ∀ c cf, opt.functions[c]? = some cf →
      ∃ ft, moduleFuncType wm c = some ft ∧
        ft.results = [wasmValType cf.retTy] ∧
        ∀ cb0, cf.blocks[0]? = some cb0 →
          ft.params.length = cb0.params.length ∧
          ∀ (k p : Nat) (ty : IntTy), cb0.params[k]? = some p → cf.valueTypes[p]? = some ty →
            ft.params[k]? = some (wasmValType ty) := by
    intro c cf hcf
    have hc := (List.getElem?_eq_some_iff.mp hcf).1
    obtain ⟨cf', ft, hc32, hfidx, hcf', hft, hck⟩ := hsigs c hc
    rw [hcf] at hcf'; cases hcf'
    have hmodft : moduleFuncType wm c = some ft := by
      unfold moduleFuncType; rw [hfidx]
      have hcEq : (UInt32.ofNat c).toNat = c := Nat.mod_eq_of_lt hc32
      simp only [hcEq, hft]
    unfold checkFuncType at hck
    cases hcb0 : cf.blocks[0]? with
    | none => simp [hcb0] at hck
    | some cb0 =>
        simp only [hcb0] at hck
        by_cases hbadl : (cb0.params.length != cf.paramCount || ft.params.length != cf.paramCount) = true
        · simp [hbadl] at hck
        · simp only [hbadl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hck
          have hlens : cb0.params.length = cf.paramCount ∧ ft.params.length = cf.paramCount := by
            have : ¬(cb0.params.length != cf.paramCount || ft.params.length != cf.paramCount) = true := hbadl
            simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at this
            exact this
          refine ⟨ft, hmodft, hck.2, ?_⟩
          intro cb0' hcb0'; cases hcb0'
          refine ⟨by omega, ?_⟩
          intro k p ty hp hty
          have hk := (List.getElem?_eq_some_iff.mp hp).1
          obtain ⟨_, p', fpt, ty', hb', hp', hfpt, hty', hveq⟩ :=
            checkFuncTypeParamsAt_spec hck.1 k (Nat.zero_le _) (by omega)
          rw [hcb0] at hb'; cases hb'; rw [hp] at hp'; cases hp'; rw [hty] at hty'; cases hty'
          rw [hfpt, hveq]
  have hallFuncs : validateAllFuncs wm wm.funcs wm.codes = true := by
    apply validateAllFuncs_of_idx (by omega)
    intro k tidx cb htidx hcb
    have hk : k < opt.functions.length := by have := (List.getElem?_eq_some_iff.mp htidx).1; omega
    obtain ⟨f, ft, hk32, hfidx, hf, hft, hck⟩ := hsigs k hk
    obtain ⟨f', fp, cb', hf', _, hcb', hckb⟩ := checkFunctionsAt_spec hfuns k (Nat.zero_le _) hk
    rw [hf] at hf'; cases hf'
    rw [hcb] at hcb'; cases hcb'
    rw [hfidx] at htidx; cases htidx
    have hftAt : wm.types[(UInt32.ofNat k).toNat]? = some ft := by
      have : (UInt32.ofNat k).toNat = k := Nat.mod_eq_of_lt hk32
      rw [this, hft]
    exact checkFunctionBool_validateFuncBody hopt hmemOk hftAt hck hfuncSig hf hckb
  refine ⟨wm, hdec, ?_⟩
  simp [validateModule, hmlen, hmlim, hfl, hcl, huniq, hvexp, hallFuncs]



/-! ## Section 7: Operational Simulation, `validateWasmV2_sound` & `validateWasmV2_sound_trapped` -/

/-! ### `SameCore`, Effects Preservation, Fuel Monotonicity & Sequential Composition -/

private def SameCore (s1 s2 : ExecState) : Prop :=
  s1.stack = s2.stack ∧ s1.locals = s2.locals ∧ s1.mem = s2.mem ∧
  s1.ctrlDepth = s2.ctrlDepth ∧ s1.effects = s2.effects

private def SameCoreResult : CtrlResult → CtrlResult → Prop
  | .next a, .next b => SameCore a b
  | .br d1 a, .br d2 b => d1 = d2 ∧ SameCore a b
  | .ret v1 a, .ret v2 b => v1 = v2 ∧ SameCore a b
  | .trap t1, .trap t2 => t1 = t2
  | .outOfFuel, .outOfFuel => True
  | _, _ => False

private theorem SameCore.refl (s : ExecState) : SameCore s s :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem SameCore.symm {a b : ExecState} (h : SameCore a b) : SameCore b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

private theorem SameCore.trans {a b c : ExecState} (h1 : SameCore a b) (h2 : SameCore b c) : SameCore a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩

private theorem execSInstrs_plain_eq {funcs : List FuncInstance} {f : Nat}
    {st : ExecState} {i : Instr} {rest : List SInstr} (hnc : ∀ c, i ≠ .call c) :
    execSInstrs funcs (f + 1) st (.plain i :: rest) =
      match execPlainOp st i with
      | .next st' => execSInstrs funcs f st' rest
      | .br d st' => .br d st'
      | .ret v st' => .ret v st'
      | .trap r => .trap r
      | .outOfFuel => .outOfFuel := by
  cases i <;> first | rfl | exact absurd rfl (hnc _)

private theorem execPlainOp_sameCore {s1 s2 : ExecState} (hs : SameCore s1 s2) (i : Instr) :
    SameCoreResult (execPlainOp s1 i) (execPlainOp s2 i) := by
  rcases s1 with ⟨st1, lo1, me1, cd1, pk1, pc1, sp1, ef1⟩
  rcases s2 with ⟨st2, lo2, me2, cd2, pk2, pc2, sp2, ef2⟩
  rcases hs with ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hload : ∀ ma w conv, SameCoreResult (execPlainOp.execLoad
      ⟨st1, lo1, me1, cd1, pk1, pc1, sp1, ef1⟩ ma w conv)
      (execPlainOp.execLoad ⟨st1, lo1, me1, cd1, pk2, pc2, sp2, ef1⟩ ma w conv) := by
    intro ma w conv; unfold execPlainOp.execLoad
    cases me1 with
    | none => simp [SameCoreResult]
    | some m => cases st1 with
      | nil => simp [SameCoreResult]
      | cons hd tl => cases hd with
        | i64 _ => simp [SameCoreResult]
        | i32 addr =>
            dsimp only
            cases readBytesLE m (addr.toNat + ma.offset.toNat) w <;>
              simp [SameCoreResult, SameCore]
  have hs32 : ∀ ma w, SameCoreResult (execPlainOp.execStoreI32
      ⟨st1, lo1, me1, cd1, pk1, pc1, sp1, ef1⟩ ma w)
      (execPlainOp.execStoreI32 ⟨st1, lo1, me1, cd1, pk2, pc2, sp2, ef1⟩ ma w) := by
    intro ma w; unfold execPlainOp.execStoreI32
    cases me1 with
    | none => simp [SameCoreResult]
    | some m => cases st1 with
      | nil => simp [SameCoreResult]
      | cons hd tl => cases tl with
        | nil => simp [SameCoreResult]
        | cons hd2 tl2 =>
            cases hd with
            | i64 _ => simp [SameCoreResult]
            | i32 v =>
                cases hd2 with
                | i64 _ => simp [SameCoreResult]
                | i32 a =>
                    dsimp only
                    cases writeBytesLE m (a.toNat + ma.offset.toNat) w v.toUInt64 <;>
                      simp [SameCoreResult, SameCore]
  have hs64 : ∀ ma w, SameCoreResult (execPlainOp.execStoreI64
      ⟨st1, lo1, me1, cd1, pk1, pc1, sp1, ef1⟩ ma w)
      (execPlainOp.execStoreI64 ⟨st1, lo1, me1, cd1, pk2, pc2, sp2, ef1⟩ ma w) := by
    intro ma w; unfold execPlainOp.execStoreI64
    cases me1 with
    | none => simp [SameCoreResult]
    | some m => cases st1 with
      | nil => simp [SameCoreResult]
      | cons hd tl => cases tl with
        | nil => simp [SameCoreResult]
        | cons hd2 tl2 =>
            cases hd with
            | i32 _ => simp [SameCoreResult]
            | i64 v =>
                cases hd2 with
                | i64 _ => simp [SameCoreResult]
                | i32 a =>
                    dsimp only
                    cases writeBytesLE m (a.toNat + ma.offset.toNat) w v <;>
                      simp [SameCoreResult, SameCore]
  have hb32 : ∀ fn, SameCoreResult (execPlainOp.execI32Bin
      ⟨st1, lo1, me1, cd1, pk1, pc1, sp1, ef1⟩ fn)
      (execPlainOp.execI32Bin ⟨st1, lo1, me1, cd1, pk2, pc2, sp2, ef1⟩ fn) := by
    intro fn; unfold execPlainOp.execI32Bin
    cases st1 with
    | nil => simp [SameCoreResult]
    | cons hd tl => cases tl with
      | nil => simp [SameCoreResult]
      | cons hd2 tl2 => cases hd <;> cases hd2 <;> simp [SameCoreResult, SameCore]
  have hb64 : ∀ fn, SameCoreResult (execPlainOp.execI64Bin
      ⟨st1, lo1, me1, cd1, pk1, pc1, sp1, ef1⟩ fn)
      (execPlainOp.execI64Bin ⟨st1, lo1, me1, cd1, pk2, pc2, sp2, ef1⟩ fn) := by
    intro fn; unfold execPlainOp.execI64Bin
    cases st1 with
    | nil => simp [SameCoreResult]
    | cons hd tl => cases tl with
      | nil => simp [SameCoreResult]
      | cons hd2 tl2 => cases hd <;> cases hd2 <;> simp [SameCoreResult, SameCore]
  cases i
  case i32Load | i32Load8S | i32Load8U | i32Load16S | i32Load16U
     | i64Load | i64Load8S | i64Load8U | i64Load16S | i64Load16U
     | i64Load32S | i64Load32U => exact hload _ _ _
  case i32Store | i32Store8 | i32Store16 => exact hs32 _ _
  case i64Store | i64Store8 | i64Store16 | i64Store32 => exact hs64 _ _
  case i32Add | i32Sub | i32And | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU
     | i32Eq | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU
     | i32LeS | i32LeU | i32GeS | i32GeU => exact hb32 _
  case i64Add | i64Sub | i64And | i64Or | i64Xor | i64Shl | i64ShrS | i64ShrU
     | i64Eq | i64Ne | i64LtS | i64LtU | i64GtS | i64GtU
     | i64LeS | i64LeU | i64GeS | i64GeU => exact hb64 _
  case unreachable => exact rfl
  case block | loop | if_ | else_ | «end» | call => exact rfl
  case br => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  case brTable =>
    cases st1 with
    | nil => exact rfl
    | cons hd tl => cases hd with
      | i32 _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | i64 _ => exact rfl
  case ret =>
    cases st1 with
    | nil => exact rfl
    | cons hd tl => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  case localGet =>
    rename_i idx
    change SameCoreResult
      (match lo1[idx.toNat]? with
       | some v => CtrlResult.next (pushVal ⟨st1, lo1, me1, cd1, pk1, pc1, sp1, ef1⟩ v)
       | none => CtrlResult.trap .invalidLocalIndex)
      (match lo1[idx.toNat]? with
       | some v => CtrlResult.next (pushVal ⟨st1, lo1, me1, cd1, pk2, pc2, sp2, ef1⟩ v)
       | none => CtrlResult.trap .invalidLocalIndex)
    cases lo1[idx.toNat]? with
    | none => exact rfl
    | some v => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case localSet =>
    rename_i idx
    cases st1 with
    | nil => exact rfl
    | cons v tl =>
        change SameCoreResult
          (match lo1[idx.toNat]? with
           | some cur => if (v.ty == cur.ty) = true then .next _ else .trap .typeMismatch
           | none => .trap .invalidLocalIndex)
          (match lo1[idx.toNat]? with
           | some cur => if (v.ty == cur.ty) = true then .next _ else .trap .typeMismatch
           | none => .trap .invalidLocalIndex)
        cases lo1[idx.toNat]? with
        | none => exact rfl
        | some cur =>
            dsimp only
            by_cases hty : (v.ty == cur.ty) = true
            · simp only [hty, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · simp only [hty, Bool.false_eq_true, ↓reduceIte]; exact rfl
  case i32Const | i64Const => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case i32WrapI64 =>
    cases st1 with
    | nil => exact rfl
    | cons hd tl => cases hd with
      | i64 _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | i32 _ => exact rfl
  case i64ExtendI32S | i64ExtendI32U =>
    cases st1 with
    | nil => exact rfl
    | cons hd tl => cases hd with
      | i32 _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | i64 _ => exact rfl

private theorem execSInstrs_sameCore {funcs : List FuncInstance} {f : Nat}
    {s1 s2 : ExecState} {prog : List SInstr} (hs : SameCore s1 s2) :
    SameCoreResult (execSInstrs funcs f s1 prog) (execSInstrs funcs f s2 prog) := by
  induction f generalizing s1 s2 prog with
  | zero => simp [execSInstrs, SameCoreResult]
  | succ f ih =>
      cases prog with
      | nil => exact hs
      | cons sinstr rest =>
          cases sinstr with
          | plain i =>
              by_cases hcall : ∃ c, i = .call c
              · obtain ⟨fidx, rfl⟩ := hcall
                simp only [execSInstrs]
                cases funcs[fidx.toNat]? with
                | none => simp [SameCoreResult]
                | some fn =>
                    dsimp only; rw [hs.1]
                    cases popArgs fn.funcType.params.length s2.stack [] with
                    | none => simp [SameCoreResult]
                    | some pr =>
                        rcases pr with ⟨args, srest⟩; dsimp only
                        by_cases hbad : (!argsMatchTypes args fn.funcType.params) = true
                        · simp [hbad, SameCoreResult]
                        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
                          have hcal : SameCore
                              { stack := [], locals := args ++ fn.extraLocalTypes.map WasmVal.zero,
                                mem := s1.mem, ctrlDepth := s1.ctrlDepth + 1,
                                peakStack := s1.peakStack, peakCtrl := max s1.peakCtrl (s1.ctrlDepth + 1),
                                steps := s1.steps + 1, effects := s1.effects }
                              { stack := [], locals := args ++ fn.extraLocalTypes.map WasmVal.zero,
                                mem := s2.mem, ctrlDepth := s2.ctrlDepth + 1,
                                peakStack := s2.peakStack, peakCtrl := max s2.peakCtrl (s2.ctrlDepth + 1),
                                steps := s2.steps + 1, effects := s2.effects } :=
                            ⟨rfl, rfl, hs.2.2.1, congrArg (· + 1) hs.2.2.2.1, hs.2.2.2.2⟩
                          have hcr := ih (prog := fn.body) hcal
                          cases h1 : execSInstrs funcs f _ fn.body <;>
                          cases h2 : execSInstrs funcs f _ fn.body <;>
                            rw [h1, h2] at hcr
                          all_goals try exact False.elim hcr
                          · dsimp only [SameCoreResult] at hcr
                            dsimp only; rw [hcr.1]
                            split
                            · simp [SameCoreResult]
                            · exact ih ⟨rfl, hs.2.1, hcr.2.2.1, hs.2.2.2.1, hcr.2.2.2.2⟩
                          · simp [SameCoreResult]
                          · rcases hcr with ⟨rfl, hst⟩; dsimp only
                            cases fn.funcType.results with
                            | nil => simp [SameCoreResult]
                            | cons rt rts =>
                                cases rts with
                                | cons _ _ => simp [SameCoreResult]
                                | nil =>
                                    dsimp only
                                    by_cases hty : (‹WasmVal›.ty == rt) = true <;> simp [hty, SameCoreResult]
                                    exact ih ⟨rfl, hs.2.1, hst.2.2.1, hs.2.2.2.1, hst.2.2.2.2⟩
                          · simpa [SameCoreResult] using hcr
                          · simp [SameCoreResult]
              · have hnc : ∀ c, i ≠ .call c := fun c hc => hcall ⟨c, hc⟩
                rw [execSInstrs_plain_eq hnc, execSInstrs_plain_eq hnc]
                have hp := execPlainOp_sameCore hs i
                cases h1 : execPlainOp s1 i <;> cases h2 : execPlainOp s2 i <;> rw [h1, h2] at hp
                all_goals try exact False.elim hp
                · exact ih hp
                · exact hp
                · exact hp
                · exact hp
                · exact hp
          | block bt body =>
              simp only [execSInstrs]
              have hsub : SameCore
                  { s1 with ctrlDepth := s1.ctrlDepth + 1, peakCtrl := max s1.peakCtrl (s1.ctrlDepth + 1), steps := s1.steps + 1 }
                  { s2 with ctrlDepth := s2.ctrlDepth + 1, peakCtrl := max s2.peakCtrl (s2.ctrlDepth + 1), steps := s2.steps + 1 } :=
                ⟨hs.1, hs.2.1, hs.2.2.1, congrArg (· + 1) hs.2.2.2.1, hs.2.2.2.2⟩
              have hbr := ih (prog := body) hsub
              cases h1 : execSInstrs funcs f _ body <;> cases h2 : execSInstrs funcs f _ body <;> rw [h1, h2] at hbr
              all_goals try exact False.elim hbr
              · exact ih ⟨hbr.1, hbr.2.1, hbr.2.2.1, hs.2.2.2.1, hbr.2.2.2.2⟩
              · rcases hbr with ⟨rfl, hst⟩
                cases ‹Nat›
                · exact ih ⟨hst.1, hst.2.1, hst.2.2.1, hs.2.2.2.1, hst.2.2.2.2⟩
                · exact ⟨rfl, hst.1, hst.2.1, hst.2.2.1, hs.2.2.2.1, hst.2.2.2.2⟩
              · exact hbr
              · exact hbr
              · exact hbr
          | loop bt body =>
              simp only [execSInstrs]
              have hsub : SameCore
                  { s1 with ctrlDepth := s1.ctrlDepth + 1, peakCtrl := max s1.peakCtrl (s1.ctrlDepth + 1), steps := s1.steps + 1 }
                  { s2 with ctrlDepth := s2.ctrlDepth + 1, peakCtrl := max s2.peakCtrl (s2.ctrlDepth + 1), steps := s2.steps + 1 } :=
                ⟨hs.1, hs.2.1, hs.2.2.1, congrArg (· + 1) hs.2.2.2.1, hs.2.2.2.2⟩
              have hbr := ih (prog := body) hsub
              cases h1 : execSInstrs funcs f _ body <;> cases h2 : execSInstrs funcs f _ body <;> rw [h1, h2] at hbr
              all_goals try exact False.elim hbr
              · exact ih ⟨hbr.1, hbr.2.1, hbr.2.2.1, hs.2.2.2.1, hbr.2.2.2.2⟩
              · rcases hbr with ⟨rfl, hst⟩
                cases ‹Nat›
                · exact ih ⟨hst.1, hst.2.1, hst.2.2.1, hs.2.2.2.1, hst.2.2.2.2⟩
                · exact ⟨rfl, hst.1, hst.2.1, hst.2.2.1, hs.2.2.2.1, hst.2.2.2.2⟩
              · exact hbr
              · exact hbr
              · exact hbr
          | ifElse bt tb eb =>
              simp only [execSInstrs]; rw [hs.1]
              cases s2.stack with
              | nil => simp [SameCoreResult]
              | cons hd srest =>
                  cases hd with
                  | i64 _ => simp [SameCoreResult]
                  | i32 cond =>
                      dsimp only
                      have hsub : SameCore
                          (ExecState.mk srest s1.locals s1.mem (s1.ctrlDepth + 1)
                            s1.peakStack (max s1.peakCtrl (s1.ctrlDepth + 1)) (s1.steps + 1) s1.effects)
                          (ExecState.mk srest s2.locals s2.mem (s2.ctrlDepth + 1)
                            s2.peakStack (max s2.peakCtrl (s2.ctrlDepth + 1)) (s2.steps + 1) s2.effects) :=
                        ⟨rfl, hs.2.1, hs.2.2.1, congrArg (· + 1) hs.2.2.2.1, hs.2.2.2.2⟩
                      have hbr := ih (prog := if cond != 0 then tb else eb) hsub
                      cases h1 : execSInstrs funcs f _ (if cond != 0 then tb else eb) <;>
                      cases h2 : execSInstrs funcs f _ (if cond != 0 then tb else eb) <;> rw [h1, h2] at hbr
                      all_goals try exact False.elim hbr
                      · exact ih ⟨hbr.1, hbr.2.1, hbr.2.2.1, hs.2.2.2.1, hbr.2.2.2.2⟩
                      · rcases hbr with ⟨rfl, hst⟩
                        cases ‹Nat›
                        · exact ih ⟨hst.1, hst.2.1, hst.2.2.1, hs.2.2.2.1, hst.2.2.2.2⟩
                        · exact ⟨rfl, hst.1, hst.2.1, hst.2.2.1, hs.2.2.2.1, hst.2.2.2.2⟩
                      · exact hbr
                      · exact hbr
                      · exact hbr

private theorem execSInstrs_fuel_mono {funcs : List FuncInstance} {f1 f2 : Nat}
    {st : ExecState} {prog : List SInstr} {r : CtrlResult}
    (h : execSInstrs funcs f1 st prog = r)
    (hne : r ≠ .outOfFuel)
    (hle : f1 ≤ f2) :
    execSInstrs funcs f2 st prog = r := by
  induction f1 generalizing f2 st prog r with
  | zero => simp [execSInstrs] at h; exact absurd h.symm hne
  | succ f1 ih =>
      cases f2 with
      | zero => omega
      | succ f2 =>
          have hle' : f1 ≤ f2 := by omega
          cases prog with
          | nil => simpa [execSInstrs] using h
          | cons sinstr rest =>
              cases sinstr with
              | plain i =>
                  by_cases hcall : ∃ c, i = .call c
                  · obtain ⟨fidx, rfl⟩ := hcall
                    simp only [execSInstrs] at h ⊢
                    cases hfn : funcs[fidx.toNat]? with
                    | none => simpa [hfn] using h
                    | some fn =>
                        simp only [hfn] at h ⊢
                        cases hp : popArgs fn.funcType.params.length st.stack [] with
                        | none => simpa [hp] using h
                        | some pr =>
                            rcases pr with ⟨args, srest⟩; simp only [hp] at h ⊢
                            by_cases hbad : (!argsMatchTypes args fn.funcType.params) = true
                            · simpa [hbad] using h
                            · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h ⊢
                              cases hcall : execSInstrs funcs f1 _ fn.body with
                              | ret rv retSt =>
                                  rw [hcall] at h; rw [ih hcall (by simp) hle']; dsimp only at h ⊢
                                  cases hr : fn.funcType.results with
                                  | nil => simpa [hr] using h
                                  | cons rt rts =>
                                      cases rts with
                                      | cons _ _ => simpa [hr] using h
                                      | nil =>
                                          simp only [hr] at h ⊢
                                          by_cases hty : (rv.ty == rt) = true
                                          · simp only [hty, ↓reduceIte] at h ⊢; exact ih h hne hle'
                                          · simpa [hty] using h
                              | next retSt =>
                                  rw [hcall] at h; rw [ih hcall (by simp) hle']; dsimp only at h ⊢
                                  split at h
                                  · exact h
                                  · exact ih h hne hle'
                              | br _ _ => rw [hcall] at h; rw [ih hcall (by simp) hle']; exact h
                              | trap _ => rw [hcall] at h; rw [ih hcall (by simp) hle']; exact h
                              | outOfFuel => rw [hcall] at h; simp at h; exact absurd h.symm hne
                  · have hnc : ∀ c, i ≠ .call c := fun c hc => hcall ⟨c, hc⟩
                    rw [execSInstrs_plain_eq hnc] at h ⊢
                    cases hp : execPlainOp st i <;> simp only [hp] at h ⊢
                    · exact ih h hne hle'
                    · exact h
                    · exact h
                    · exact h
                    · exact h
              | block bt body =>
                  simp only [execSInstrs] at h ⊢
                  cases hb : execSInstrs funcs f1 _ body with
                  | next after => rw [hb] at h; rw [ih hb (by simp) hle']; exact ih h hne hle'
                  | br d after =>
                      rw [hb] at h; rw [ih hb (by simp) hle']
                      cases d with
                      | zero => exact ih h hne hle'
                      | succ _ => exact h
                  | ret _ _ => rw [hb] at h; rw [ih hb (by simp) hle']; exact h
                  | trap _ => rw [hb] at h; rw [ih hb (by simp) hle']; exact h
                  | outOfFuel => rw [hb] at h; simp at h; exact absurd h.symm hne
              | loop bt body =>
                  simp only [execSInstrs] at h ⊢
                  cases hb : execSInstrs funcs f1 _ body with
                  | next after => rw [hb] at h; rw [ih hb (by simp) hle']; exact ih h hne hle'
                  | br d after =>
                      rw [hb] at h; rw [ih hb (by simp) hle']
                      cases d with
                      | zero => exact ih h hne hle'
                      | succ _ => exact h
                  | ret _ _ => rw [hb] at h; rw [ih hb (by simp) hle']; exact h
                  | trap _ => rw [hb] at h; rw [ih hb (by simp) hle']; exact h
                  | outOfFuel => rw [hb] at h; simp at h; exact absurd h.symm hne
              | ifElse bt tb eb =>
                  simp only [execSInstrs] at h ⊢
                  cases hs : st.stack with
                  | nil => simpa [hs] using h
                  | cons hd srest =>
                      cases hd with
                      | i64 _ => simpa [hs] using h
                      | i32 cond =>
                          simp only [hs] at h ⊢
                          cases hb : execSInstrs funcs f1 _ (if cond != 0 then tb else eb) with
                          | next after => rw [hb] at h; rw [ih hb (by simp) hle']; exact ih h hne hle'
                          | br d after =>
                              rw [hb] at h; rw [ih hb (by simp) hle']
                              cases d with
                              | zero => exact ih h hne hle'
                              | succ _ => exact h
                          | ret _ _ => rw [hb] at h; rw [ih hb (by simp) hle']; exact h
                          | trap _ => rw [hb] at h; rw [ih hb (by simp) hle']; exact h
                          | outOfFuel => rw [hb] at h; simp at h; exact absurd h.symm hne

private theorem execSInstrs_append_next {funcs : List FuncInstance} {f1 f2 : Nat}
    {st st1 : ExecState} {s1 s2 : List SInstr} {r : CtrlResult}
    (h1 : execSInstrs funcs f1 st s1 = .next st1)
    (h2 : execSInstrs funcs f2 st1 s2 = r)
    (hne : r ≠ .outOfFuel) :
    execSInstrs funcs (f1 + f2) st (s1 ++ s2) = r := by
  induction f1 generalizing f2 st s1 with
  | zero => simp [execSInstrs] at h1
  | succ f1 ih =>
      cases s1 with
      | nil =>
          simp only [execSInstrs] at h1; cases h1
          exact execSInstrs_fuel_mono h2 hne (by omega)
      | cons sinstr rest =>
          rw [List.cons_append, show f1 + 1 + f2 = (f1 + f2) + 1 by omega]
          cases sinstr with
          | plain i =>
              by_cases hisCall : ∃ c, i = .call c
              · obtain ⟨fidx, rfl⟩ := hisCall
                simp only [execSInstrs] at h1 ⊢
                cases hfn : funcs[fidx.toNat]? with
                | none => simp [hfn] at h1
                | some fn =>
                    simp only [hfn] at h1 ⊢
                    cases hp : popArgs fn.funcType.params.length st.stack [] with
                    | none => simp [hp] at h1
                    | some pr =>
                        rcases pr with ⟨args, srest⟩; simp only [hp] at h1 ⊢
                        by_cases hbad : (!argsMatchTypes args fn.funcType.params) = true
                        · simp [hbad] at h1
                        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                          split at h1
                          · next rv retSt hcall =>
                              rw [execSInstrs_fuel_mono hcall (by simp) (by omega)]
                              dsimp only
                              split at h1
                              · next rt =>
                                  split at h1
                                  · next hty => simp only [hty, ↓reduceIte]; exact ih h1 h2
                                  · cases h1
                              · cases h1
                          · next retSt hcall =>
                              rw [execSInstrs_fuel_mono hcall (by simp) (by omega)]
                              split at h1
                              · simp at h1
                              · next stack' hres =>
                                  simp only [hres]
                                  exact ih h1 h2
                          · cases h1
                          · cases h1
                          · cases h1
              · have hnc : ∀ c, i ≠ .call c := fun c hc => hisCall ⟨c, hc⟩
                rw [execSInstrs_plain_eq hnc] at h1 ⊢
                cases hp : execPlainOp st i <;> simp only [hp] at h1 ⊢
                · exact ih h1 h2
                · simp at h1
                · simp at h1
                · simp at h1
                · simp at h1
          | block bt body =>
              simp only [execSInstrs] at h1 ⊢
              split at h1
              · next after hb =>
                  rw [execSInstrs_fuel_mono hb (by simp) (by omega)]; exact ih h1 h2
              · next after hb =>
                  rw [execSInstrs_fuel_mono hb (by simp) (by omega)]; exact ih h1 h2
              · cases h1
              · cases h1
              · cases h1
              · cases h1
          | loop bt body =>
              simp only [execSInstrs] at h1 ⊢
              split at h1
              · next after hb =>
                  rw [execSInstrs_fuel_mono hb (by simp) (by omega)]; exact ih h1 h2
              · next after hb =>
                  rw [execSInstrs_fuel_mono hb (by simp) (by omega)]; exact ih h1 h2
              · cases h1
              · cases h1
              · cases h1
              · cases h1
          | ifElse bt tb eb =>
              simp only [execSInstrs] at h1 ⊢
              cases hs : st.stack with
              | nil => simp [hs] at h1
              | cons hd srest =>
                  cases hd with
                  | i64 _ => simp [hs] at h1
                  | i32 cond =>
                      simp only [hs] at h1 ⊢
                      split at h1
                      · next after hb =>
                          rw [execSInstrs_fuel_mono hb (by simp) (by omega)]; exact ih h1 h2
                      · next after hb =>
                          rw [execSInstrs_fuel_mono hb (by simp) (by omega)]; exact ih h1 h2
                      · cases h1
                      · cases h1
                      · cases h1
                      · cases h1

private theorem execSInstrs_append_term {funcs : List FuncInstance} {f1 : Nat}
    {st : ExecState} {s1 s2 : List SInstr} {r : CtrlResult}
    (h1 : execSInstrs funcs f1 st s1 = r)
    (hnn : ∀ s, r ≠ .next s) :
    execSInstrs funcs f1 st (s1 ++ s2) = r := by
  induction f1 generalizing st s1 r with
  | zero => simp [execSInstrs] at h1 ⊢; exact h1
  | succ f1 ih =>
      cases s1 with
      | nil => simp [execSInstrs] at h1; exact absurd h1.symm (hnn _)
      | cons sinstr rest =>
          rw [List.cons_append]
          cases sinstr with
          | plain i =>
              by_cases hcall : ∃ c, i = .call c
              · obtain ⟨fidx, rfl⟩ := hcall
                simp only [execSInstrs] at h1 ⊢
                cases hfn : funcs[fidx.toNat]? with
                | none => simpa [hfn] using h1
                | some fn =>
                    simp only [hfn] at h1 ⊢
                    cases hp : popArgs fn.funcType.params.length st.stack [] with
                    | none => simpa [hp] using h1
                    | some pr =>
                        rcases pr with ⟨args, srest⟩; simp only [hp] at h1 ⊢
                        by_cases hbad : (!argsMatchTypes args fn.funcType.params) = true
                        · simpa [hbad] using h1
                        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                          cases hcall : execSInstrs funcs f1 _ fn.body <;> simp only [hcall] at h1 ⊢
                          · -- next
                            split at h1
                            · exact h1
                            · exact ih h1 hnn
                          · -- br
                            exact h1
                          · -- ret
                            rename_i rv retSt
                            cases hr : fn.funcType.results with
                            | nil => simpa [hr] using h1
                            | cons rt rts =>
                                cases rts with
                                | cons _ _ => simpa [hr] using h1
                                | nil =>
                                    simp only [hr] at h1 ⊢
                                    by_cases hty : (rv.ty == rt) = true
                                    · simp only [hty, ↓reduceIte] at h1 ⊢; exact ih h1 hnn
                                    · simpa [hty] using h1
                          · -- trap
                            exact h1
                          · -- outOfFuel
                            exact h1
              · have hnc : ∀ c, i ≠ .call c := fun c hc => hcall ⟨c, hc⟩
                rw [execSInstrs_plain_eq hnc] at h1 ⊢
                cases hp : execPlainOp st i <;> simp only [hp] at h1 ⊢
                · exact ih h1 hnn
                · exact h1
                · exact h1
                · exact h1
                · exact h1
          | block bt body =>
              simp only [execSInstrs] at h1 ⊢
              cases hb : execSInstrs funcs f1 _ body <;> simp only [hb] at h1 ⊢
              · exact ih h1 hnn
              · rename_i d after; cases d with
                | zero => exact ih h1 hnn
                | succ _ => exact h1
              · exact h1
              · exact h1
              · exact h1
          | loop bt body =>
              simp only [execSInstrs] at h1 ⊢
              cases hb : execSInstrs funcs f1 _ body <;> simp only [hb] at h1 ⊢
              · exact ih h1 hnn
              · rename_i d after; cases d with
                | zero => exact ih h1 hnn
                | succ _ => exact h1
              · exact h1
              · exact h1
              · exact h1
          | ifElse bt tb eb =>
              simp only [execSInstrs] at h1 ⊢
              cases hs : st.stack with
              | nil => simpa [hs] using h1
              | cons hd srest =>
                  cases hd with
                  | i64 _ => simpa [hs] using h1
                  | i32 cond =>
                      simp only [hs] at h1 ⊢
                      cases hb : execSInstrs funcs f1 _ (if cond != 0 then tb else eb) <;> simp only [hb] at h1 ⊢
                      · exact ih h1 hnn
                      · rename_i d after; cases d with
                        | zero => exact ih h1 hnn
                        | succ _ => exact h1
                      · exact h1
                      · exact h1
                      · exact h1

private theorem execPlainOp_effects {st st' : ExecState} {i : Instr} :
    (execPlainOp st i = .next st' → st'.effects = st.effects) ∧
    (∀ d, execPlainOp st i = .br d st' → st'.effects = st.effects) ∧
    (∀ v, execPlainOp st i = .ret v st' → st'.effects = st.effects) := by
  have hcheck : ∀ r, r = execPlainOp st i →
      match r with | .next s | .br _ s | .ret _ s => s.effects = st.effects | _ => True := by
    intro r hr; subst hr
    rcases st with ⟨stS, stL, stM, stCd, stPk, stPc, stSp, stEf⟩
    have hload : ∀ ma w conv, match execPlainOp.execLoad ⟨stS, stL, stM, stCd, stPk, stPc, stSp, stEf⟩ ma w conv with
        | .next s | .br _ s | .ret _ s => s.effects = stEf | _ => True := by
      intro ma w conv; unfold execPlainOp.execLoad
      cases stM with
      | none => trivial
      | some m => cases stS with
        | nil => trivial
        | cons hd tl => cases hd with
          | i64 _ => trivial
          | i32 a => dsimp only; cases readBytesLE m (a.toNat + ma.offset.toNat) w <;> trivial
    have hs32 : ∀ ma w, match execPlainOp.execStoreI32 ⟨stS, stL, stM, stCd, stPk, stPc, stSp, stEf⟩ ma w with
        | .next s | .br _ s | .ret _ s => s.effects = stEf | _ => True := by
      intro ma w; unfold execPlainOp.execStoreI32
      cases stM with
      | none => trivial
      | some m => cases stS with
        | nil => trivial
        | cons hd tl => cases tl with
          | nil => cases hd <;> trivial
          | cons hd2 tl2 =>
              cases hd with
              | i64 _ => trivial
              | i32 v => cases hd2 with
                | i64 _ => trivial
                | i32 a => dsimp only; cases writeBytesLE m (a.toNat + ma.offset.toNat) w v.toUInt64 <;> trivial
    have hs64 : ∀ ma w, match execPlainOp.execStoreI64 ⟨stS, stL, stM, stCd, stPk, stPc, stSp, stEf⟩ ma w with
        | .next s | .br _ s | .ret _ s => s.effects = stEf | _ => True := by
      intro ma w; unfold execPlainOp.execStoreI64
      cases stM with
      | none => trivial
      | some m => cases stS with
        | nil => trivial
        | cons hd tl => cases tl with
          | nil => cases hd <;> trivial
          | cons hd2 tl2 =>
              cases hd with
              | i32 _ => trivial
              | i64 v => cases hd2 with
                | i64 _ => trivial
                | i32 a => dsimp only; cases writeBytesLE m (a.toNat + ma.offset.toNat) w v <;> trivial
    have hb32 : ∀ fn, match execPlainOp.execI32Bin ⟨stS, stL, stM, stCd, stPk, stPc, stSp, stEf⟩ fn with
        | .next s | .br _ s | .ret _ s => s.effects = stEf | _ => True := by
      intro fn; unfold execPlainOp.execI32Bin
      cases stS with
      | nil => trivial
      | cons hd tl => cases tl with
        | nil => cases hd <;> trivial
        | cons hd2 tl2 => cases hd <;> cases hd2 <;> trivial
    have hb64 : ∀ fn, match execPlainOp.execI64Bin ⟨stS, stL, stM, stCd, stPk, stPc, stSp, stEf⟩ fn with
        | .next s | .br _ s | .ret _ s => s.effects = stEf | _ => True := by
      intro fn; unfold execPlainOp.execI64Bin
      cases stS with
      | nil => trivial
      | cons hd tl => cases tl with
        | nil => cases hd <;> trivial
        | cons hd2 tl2 => cases hd <;> cases hd2 <;> trivial
    cases i
    case i32Load | i32Load8S | i32Load8U | i32Load16S | i32Load16U
       | i64Load | i64Load8S | i64Load8U | i64Load16S | i64Load16U
       | i64Load32S | i64Load32U => exact hload _ _ _
    case i32Store | i32Store8 | i32Store16 => exact hs32 _ _
    case i64Store | i64Store8 | i64Store16 | i64Store32 => exact hs64 _ _
    case i32Add | i32Sub | i32And | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU
       | i32Eq | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU
       | i32LeS | i32LeU | i32GeS | i32GeU => exact hb32 _
    case i64Add | i64Sub | i64And | i64Or | i64Xor | i64Shl | i64ShrS | i64ShrU
       | i64Eq | i64Ne | i64LtS | i64LtU | i64GtS | i64GtU
       | i64LeS | i64LeU | i64GeS | i64GeU => exact hb64 _
    case unreachable | block | loop | if_ | else_ | «end» | call => trivial
    case br | i32Const | i64Const => rfl
    case brTable =>
      cases stS with
      | nil => trivial
      | cons hd tl => cases hd with
        | i32 _ => rfl
        | i64 _ => trivial
    case ret =>
      cases stS with
      | nil => trivial
      | cons _ _ => rfl
    case localGet =>
      rename_i idx
      change match (match stL[idx.toNat]? with
        | some v => CtrlResult.next (pushVal ⟨stS, stL, stM, stCd, stPk, stPc, stSp, stEf⟩ v)
        | none => CtrlResult.trap .invalidLocalIndex) with
        | .next s | .br _ s | .ret _ s => s.effects = stEf | _ => True
      cases stL[idx.toNat]? with
      | none => trivial
      | some _ => rfl
    case localSet =>
      rename_i idx
      cases stS with
      | nil => trivial
      | cons v tl =>
          change match (match stL[idx.toNat]? with
            | some cur => if (v.ty == cur.ty) = true then CtrlResult.next ⟨tl, stL.set idx.toNat v, stM, stCd, stPk, stPc, stSp + 1, stEf⟩ else CtrlResult.trap .typeMismatch
            | none => CtrlResult.trap .invalidLocalIndex) with
            | .next s | .br _ s | .ret _ s => s.effects = stEf | _ => True
          cases stL[idx.toNat]? with
          | none => trivial
          | some cur =>
              dsimp only
              by_cases hty : (v.ty == cur.ty) = true
              · simp only [hty, ↓reduceIte]
              · simp only [hty, Bool.false_eq_true, ↓reduceIte]
    case i32WrapI64 =>
      cases stS with
      | nil => trivial
      | cons hd tl => cases hd with
        | i64 _ => rfl
        | i32 _ => trivial
    case i64ExtendI32S | i64ExtendI32U =>
      cases stS with
      | nil => trivial
      | cons hd tl => cases hd with
        | i32 _ => rfl
        | i64 _ => trivial
  refine ⟨fun h => ?_, fun d h => ?_, fun v h => ?_⟩
  · have := hcheck _ h.symm; simpa using this
  · have := hcheck _ h.symm; simpa using this
  · have := hcheck _ h.symm; simpa using this

private theorem execSInstrs_effects {funcs : List FuncInstance} {f : Nat}
    {st : ExecState} {prog : List SInstr} {r : CtrlResult}
    (h : execSInstrs funcs f st prog = r) :
    (∀ st', r = .next st' → st'.effects = st.effects) ∧
    (∀ d st', r = .br d st' → st'.effects = st.effects) ∧
    (∀ v st', r = .ret v st' → st'.effects = st.effects) := by
  induction f generalizing st prog r with
  | zero =>
      simp [execSInstrs] at h; subst h
      exact ⟨by simp, by simp, by simp⟩
  | succ f ih =>
      have hlift : ∀ {s1 s2 : ExecState} {r' : CtrlResult},
          ((∀ st', r' = .next st' → st'.effects = s1.effects) ∧
           (∀ d st', r' = .br d st' → st'.effects = s1.effects) ∧
           (∀ v st', r' = .ret v st' → st'.effects = s1.effects)) →
          s1.effects = s2.effects →
          ((∀ st', r' = .next st' → st'.effects = s2.effects) ∧
           (∀ d st', r' = .br d st' → st'.effects = s2.effects) ∧
           (∀ v st', r' = .ret v st' → st'.effects = s2.effects)) :=
        fun ⟨h1, h2, h3⟩ he =>
          ⟨fun s hr => (h1 s hr).trans he, fun d s hr => (h2 d s hr).trans he, fun v s hr => (h3 v s hr).trans he⟩
      cases prog with
      | nil =>
          simp [execSInstrs] at h; subst h
          exact ⟨fun _ hr => by cases hr; rfl, by simp, by simp⟩
      | cons sinstr rest =>
          cases sinstr with
          | plain i =>
              by_cases hisCall : ∃ c, i = .call c
              · obtain ⟨fidx, rfl⟩ := hisCall
                simp only [execSInstrs] at h
                cases hfn : funcs[fidx.toNat]? with
                | none => simp [hfn] at h; subst h; exact ⟨by simp, by simp, by simp⟩
                | some fn =>
                    simp only [hfn] at h
                    cases hp : popArgs fn.funcType.params.length st.stack [] with
                    | none => simp [hp] at h; subst h; exact ⟨by simp, by simp, by simp⟩
                    | some pr =>
                        rcases pr with ⟨args, srest⟩; simp only [hp] at h
                        by_cases hbad : (!argsMatchTypes args fn.funcType.params) = true
                        · simp [hbad] at h; subst h; exact ⟨by simp, by simp, by simp⟩
                        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
                          split at h
                          · next rv retSt hcall =>
                              have hce : retSt.effects = st.effects := (ih hcall).2.2 rv retSt rfl
                              split at h
                              · split at h
                                · exact hlift (ih h) hce
                                · subst h; exact ⟨by simp, by simp, by simp⟩
                              · subst h; exact ⟨by simp, by simp, by simp⟩
                          · next retSt hcall =>
                              have hce : retSt.effects = st.effects := (ih hcall).1 retSt rfl
                              split at h
                              · subst h; exact ⟨by simp, by simp, by simp⟩
                              · exact hlift (ih h) hce
                          · subst h; exact ⟨by simp, by simp, by simp⟩
                          · subst h; exact ⟨by simp, by simp, by simp⟩
                          · subst h; exact ⟨by simp, by simp, by simp⟩
              · have hnc : ∀ c, i ≠ .call c := fun c hc => hisCall ⟨c, hc⟩
                rw [execSInstrs_plain_eq hnc] at h
                cases hp : execPlainOp st i <;> simp only [hp] at h
                · exact hlift (ih h) ((execPlainOp_effects (st := st) (st' := _)).1 hp)
                · subst h; exact ⟨by simp, fun _ _ hr => by cases hr; exact (execPlainOp_effects (st := st) (st' := _)).2.1 _ hp, by simp⟩
                · subst h; exact ⟨by simp, by simp, fun _ _ hr => by cases hr; exact (execPlainOp_effects (st := st) (st' := _)).2.2 _ hp⟩
                · subst h; exact ⟨by simp, by simp, by simp⟩
                · subst h; exact ⟨by simp, by simp, by simp⟩
          | block bt body =>
              simp only [execSInstrs] at h
              split at h
              · next after hb => exact hlift (ih h) ((ih hb).1 after rfl)
              · next after hb => exact hlift (ih h) ((ih hb).2.1 0 after rfl)
              · next d after hb =>
                  subst h; exact ⟨by simp, fun _ _ hr => by cases hr; exact (ih hb).2.1 (d + 1) after rfl, by simp⟩
              · next v after hb =>
                  subst h; exact ⟨by simp, by simp, fun _ _ hr => by cases hr; exact (ih hb).2.2 v after rfl⟩
              · subst h; exact ⟨by simp, by simp, by simp⟩
              · subst h; exact ⟨by simp, by simp, by simp⟩
          | loop bt body =>
              simp only [execSInstrs] at h
              split at h
              · next after hb => exact hlift (ih h) ((ih hb).1 after rfl)
              · next after hb => exact hlift (ih h) ((ih hb).2.1 0 after rfl)
              · next d after hb =>
                  subst h; exact ⟨by simp, fun _ _ hr => by cases hr; exact (ih hb).2.1 (d + 1) after rfl, by simp⟩
              · next v after hb =>
                  subst h; exact ⟨by simp, by simp, fun _ _ hr => by cases hr; exact (ih hb).2.2 v after rfl⟩
              · subst h; exact ⟨by simp, by simp, by simp⟩
              · subst h; exact ⟨by simp, by simp, by simp⟩
          | ifElse bt tb eb =>
              simp only [execSInstrs] at h
              cases hs : st.stack with
              | nil => simp [hs] at h; subst h; exact ⟨by simp, by simp, by simp⟩
              | cons hd srest =>
                  cases hd with
                  | i64 _ => simp [hs] at h; subst h; exact ⟨by simp, by simp, by simp⟩
                  | i32 cond =>
                      simp only [hs] at h
                      split at h
                      · next after hb => exact hlift (ih h) ((ih hb).1 after rfl)
                      · next after hb => exact hlift (ih h) ((ih hb).2.1 0 after rfl)
                      · next d after hb =>
                          subst h; exact ⟨by simp, fun _ _ hr => by cases hr; exact (ih hb).2.1 (d + 1) after rfl, by simp⟩
                      · next v after hb =>
                          subst h; exact ⟨by simp, by simp, fun _ _ hr => by cases hr; exact (ih hb).2.2 v after rfl⟩
                      · subst h; exact ⟨by simp, by simp, by simp⟩
                      · subst h; exact ⟨by simp, by simp, by simp⟩

private def SameData (s1 s2 : ExecState) : Prop :=
  s1.stack = s2.stack ∧ s1.locals = s2.locals ∧ s1.mem = s2.mem ∧ s1.effects = s2.effects

private def SameDataResult : CtrlResult → CtrlResult → Prop
  | .next a, .next b => SameData a b
  | .br d1 a, .br d2 b => d1 = d2 ∧ SameData a b
  | .ret v1 a, .ret v2 b => v1 = v2 ∧ SameData a b
  | .trap t1, .trap t2 => t1 = t2
  | .outOfFuel, .outOfFuel => True
  | _, _ => False

private def brShift (n : Nat) : CtrlResult → CtrlResult
  | .br 0 st2 => .br n st2
  | other => other

private theorem execSInstrs_wrapBlockRange_br_out {funcs : List FuncInstance}
    (inner : List SInstr) (blkBodies : List (List SInstr))
    (st : ExecState) (fInner : Nat) (r : CtrlResult)
    (hr : match r with | .br 0 _ | .ret _ _ | .trap _ => True | _ => False)
    (hinner : ∃ ri, execSInstrs funcs fInner { st with ctrlDepth := st.ctrlDepth + blkBodies.length } inner = ri ∧
      SameDataResult ri (brShift blkBodies.length r)) :
    ∃ r', execSInstrs funcs (fInner + blkBodies.length) st (wrapBlockRange inner blkBodies) = r' ∧
      SameDataResult r' r := by
  induction blkBodies generalizing inner fInner with
  | nil =>
      simp only [wrapBlockRange, List.length_nil, Nat.add_zero] at hinner ⊢
      obtain ⟨ri, hri, hriC⟩ := hinner
      refine ⟨ri, hri, ?_⟩
      cases r <;> simp only [brShift, SameDataResult] at hr hriC ⊢
      all_goals try exact False.elim hr
      · rename_i d st2; cases d with
        | succ _ => exact False.elim hr
        | zero => cases ri <;> exact hriC
      · exact hriC
      · exact hriC
  | cons b bs ih =>
      simp only [wrapBlockRange, List.length_cons] at hinner ⊢
      obtain ⟨ri, hri, hriC⟩ := hinner
      have hsub := execSInstrs_sameCore (funcs := funcs) (f := fInner) (prog := inner)
        (s1 := ExecState.mk st.stack st.locals st.mem (st.ctrlDepth + bs.length + 1)
                 st.peakStack (max st.peakCtrl (st.ctrlDepth + bs.length + 1)) (st.steps + 1) st.effects)
        (s2 := { st with ctrlDepth := st.ctrlDepth + (bs.length + 1) })
        ⟨rfl, rfl, rfl, by dsimp only; omega, rfl⟩
      rw [hri] at hsub
      have hstep : ∃ ri', execSInstrs funcs (fInner + 1)
          { st with ctrlDepth := st.ctrlDepth + bs.length } (.block .empty inner :: b) = ri' ∧
          SameDataResult ri' (brShift bs.length r) := by
        cases r <;> simp only [brShift, SameDataResult] at hr hriC ⊢
        all_goals try exact False.elim hr
        · rename_i d st2; cases d with
          | succ _ => exact False.elim hr
          | zero =>
              cases ri <;> simp only at hriC hsub ⊢
              all_goals try exact False.elim hriC
              rcases hriC with ⟨hd1, hc1⟩; subst hd1
              cases hrun : execSInstrs funcs fInner
                  (ExecState.mk st.stack st.locals st.mem (st.ctrlDepth + bs.length + 1)
                    st.peakStack (max st.peakCtrl (st.ctrlDepth + bs.length + 1)) (st.steps + 1) st.effects)
                  inner <;> rw [hrun] at hsub <;> simp only [SameCoreResult] at hsub
              all_goals try exact False.elim hsub
              rcases hsub with ⟨hd2, hc2⟩; subst hd2
              rename_i sOut
              have hblk : execSInstrs funcs (fInner + 1)
                  { st with ctrlDepth := st.ctrlDepth + bs.length } [.block .empty inner] =
                  .br bs.length { sOut with ctrlDepth := st.ctrlDepth + bs.length } := by
                rw [execSInstrs]; dsimp only; rw [hrun]
              exact ⟨_, execSInstrs_append_term hblk (fun _ hc => by cases hc), rfl,
                hc2.1.trans hc1.1, hc2.2.1.trans hc1.2.1, hc2.2.2.1.trans hc1.2.2.1,
                hc2.2.2.2.2.trans hc1.2.2.2⟩
        · rename_i rv st2
          cases ri <;> simp only at hriC hsub ⊢
          all_goals try exact False.elim hriC
          rcases hriC with ⟨hv1, hc1⟩; subst hv1
          cases hrun : execSInstrs funcs fInner
              (ExecState.mk st.stack st.locals st.mem (st.ctrlDepth + bs.length + 1)
                st.peakStack (max st.peakCtrl (st.ctrlDepth + bs.length + 1)) (st.steps + 1) st.effects)
              inner <;> rw [hrun] at hsub <;> simp only [SameCoreResult] at hsub
          all_goals try exact False.elim hsub
          rcases hsub with ⟨hv2, hc2⟩; subst hv2
          rename_i rvOut sOut
          have hblk : execSInstrs funcs (fInner + 1)
              { st with ctrlDepth := st.ctrlDepth + bs.length } [.block .empty inner] = .ret rvOut sOut := by
            rw [execSInstrs]; dsimp only; rw [hrun]
          exact ⟨_, execSInstrs_append_term hblk (fun _ hc => by cases hc), rfl,
            hc2.1.trans hc1.1, hc2.2.1.trans hc1.2.1, hc2.2.2.1.trans hc1.2.2.1,
            hc2.2.2.2.2.trans hc1.2.2.2⟩
        · rename_i tr
          cases ri <;> simp only at hriC hsub ⊢
          all_goals try exact False.elim hriC
          subst hriC
          cases hrun : execSInstrs funcs fInner
              (ExecState.mk st.stack st.locals st.mem (st.ctrlDepth + bs.length + 1)
                st.peakStack (max st.peakCtrl (st.ctrlDepth + bs.length + 1)) (st.steps + 1) st.effects)
              inner <;> rw [hrun] at hsub <;> simp only [SameCoreResult] at hsub
          all_goals try exact False.elim hsub
          subst hsub
          rename_i trOut
          have hblk : execSInstrs funcs (fInner + 1)
              { st with ctrlDepth := st.ctrlDepth + bs.length } [.block .empty inner] = .trap trOut := by
            rw [execSInstrs]; dsimp only; rw [hrun]
          exact ⟨_, execSInstrs_append_term hblk (fun _ hc => by cases hc), rfl⟩
      rw [show fInner + (bs.length + 1) = (fInner + 1) + bs.length by omega]
      exact ih (.block .empty inner :: b) (fInner + 1) hstep

private theorem execSInstrs_wrapBlockRange_dispatch {funcs : List FuncInstance}
    (base : List SInstr) (blkBodies : List (List SInstr))
    (target : Nat) (st st1 : ExecState) (fBase fBody : Nat)
    (htgt : target < blkBodies.length)
    (hbase : ∃ st1', execSInstrs funcs fBase { st with ctrlDepth := st.ctrlDepth + blkBodies.length } base = .br target st1' ∧ SameCore st1' st1)
    (r : CtrlResult)
    (hr : match r with | .br 0 _ | .ret _ _ | .trap _ => True | _ => False)
    (hbody : ∀ b, blkBodies[target]? = some b →
      ∃ rb, execSInstrs funcs fBody { st1 with ctrlDepth := st.ctrlDepth + (blkBodies.length - 1 - target) } b = rb ∧
        SameDataResult rb (brShift (blkBodies.length - 1 - target) r)) :
    ∃ r', execSInstrs funcs (fBase + fBody + blkBodies.length) st (wrapBlockRange base blkBodies) = r' ∧
      SameDataResult r' r := by
  induction blkBodies generalizing base target fBase st1 with
  | nil => simp at htgt
  | cons b bs ih =>
      simp only [wrapBlockRange, List.length_cons] at htgt hbase hbody ⊢
      obtain ⟨st1', hbase', hcore1⟩ := hbase
      have hsub := execSInstrs_sameCore (funcs := funcs) (f := fBase) (prog := base)
        (s1 := ExecState.mk st.stack st.locals st.mem (st.ctrlDepth + bs.length + 1)
                 st.peakStack (max st.peakCtrl (st.ctrlDepth + bs.length + 1)) (st.steps + 1) st.effects)
        (s2 := { st with ctrlDepth := st.ctrlDepth + (bs.length + 1) })
        ⟨rfl, rfl, rfl, by dsimp only; omega, rfl⟩
      rw [hbase'] at hsub
      cases target with
      | zero =>
          obtain ⟨rb, hrb, hrbC⟩ := hbody b (by simp)
          simp only [Nat.add_sub_cancel, Nat.sub_zero] at hrb hrbC
          cases hrun : execSInstrs funcs fBase
              (ExecState.mk st.stack st.locals st.mem (st.ctrlDepth + bs.length + 1)
                st.peakStack (max st.peakCtrl (st.ctrlDepth + bs.length + 1)) (st.steps + 1) st.effects)
              base <;> rw [hrun] at hsub
          all_goals try exact False.elim hsub
          rcases hsub with ⟨rfl, hsc⟩
          rename_i sOut
          have hblk : execSInstrs funcs (fBase + 1)
              { st with ctrlDepth := st.ctrlDepth + bs.length } [.block .empty base] =
              .next { sOut with ctrlDepth := st.ctrlDepth + bs.length } := by
            cases fBase with
            | zero => simp [execSInstrs] at hrun
            | succ _ => rw [execSInstrs]; dsimp only; rw [hrun]; rfl
          have hstEC : SameCore { sOut with ctrlDepth := st.ctrlDepth + bs.length }
              { st1 with ctrlDepth := st.ctrlDepth + bs.length } :=
            ⟨hsc.1.trans hcore1.1, hsc.2.1.trans hcore1.2.1,
              hsc.2.2.1.trans hcore1.2.2.1, rfl, hsc.2.2.2.2.trans hcore1.2.2.2.2⟩
          have hbRun := execSInstrs_sameCore (funcs := funcs) (f := fBody) (prog := b) hstEC
          rw [hrb] at hbRun
          have hbNe : execSInstrs funcs fBody { sOut with ctrlDepth := st.ctrlDepth + bs.length } b ≠ .outOfFuel := by
            intro hof; rw [hof] at hbRun
            cases rb <;> cases r <;> simp only [brShift, SameCoreResult] at hr hbRun hrbC
            all_goals try exact False.elim hr
            all_goals try exact False.elim hbRun
            all_goals try exact False.elim hrbC
            all_goals (rename_i d _; cases d <;> exact False.elim hrbC)
          have hseq := execSInstrs_append_next hblk (rfl : execSInstrs funcs fBody { sOut with ctrlDepth := st.ctrlDepth + bs.length } b = _) hbNe
          have hbTrans : SameDataResult (execSInstrs funcs fBody { sOut with ctrlDepth := st.ctrlDepth + bs.length } b) (brShift bs.length r) := by
            cases r <;> simp only [brShift, SameDataResult] at hr hrbC ⊢
            all_goals try exact False.elim hr
            · rename_i d st2; cases d with
              | succ _ => exact False.elim hr
              | zero =>
                  cases hbb : execSInstrs funcs fBody { sOut with ctrlDepth := st.ctrlDepth + bs.length } b <;> rw [hbb] at hbRun
                  all_goals cases hrb' : rb <;> rw [hrb'] at hbRun hrbC
                  all_goals simp only [SameCoreResult] at hbRun hrbC ⊢
                  all_goals try exact False.elim hbRun
                  all_goals try exact False.elim hrbC
                  exact ⟨hbRun.1.trans hrbC.1, hbRun.2.1.trans hrbC.2.1,
                    hbRun.2.2.1.trans hrbC.2.2.1, hbRun.2.2.2.1.trans hrbC.2.2.2.1,
                    hbRun.2.2.2.2.2.trans hrbC.2.2.2.2⟩
            · cases hbb : execSInstrs funcs fBody { sOut with ctrlDepth := st.ctrlDepth + bs.length } b <;> rw [hbb] at hbRun
              all_goals cases hrb' : rb <;> rw [hrb'] at hbRun hrbC
              all_goals simp only [SameCoreResult] at hbRun hrbC ⊢
              all_goals try exact False.elim hbRun
              all_goals try exact False.elim hrbC
              exact ⟨hbRun.1.trans hrbC.1, hbRun.2.1.trans hrbC.2.1,
                hbRun.2.2.1.trans hrbC.2.2.1, hbRun.2.2.2.1.trans hrbC.2.2.2.1,
                hbRun.2.2.2.2.2.trans hrbC.2.2.2.2⟩
            · cases hbb : execSInstrs funcs fBody { sOut with ctrlDepth := st.ctrlDepth + bs.length } b <;> rw [hbb] at hbRun
              all_goals cases hrb' : rb <;> rw [hrb'] at hbRun hrbC
              all_goals simp only [SameCoreResult] at hbRun hrbC ⊢
              all_goals try exact False.elim hbRun
              all_goals try exact False.elim hrbC
              exact hbRun.trans hrbC
          rw [show fBase + fBody + (bs.length + 1) = (fBase + 1 + fBody) + bs.length by omega]
          exact execSInstrs_wrapBlockRange_br_out (.block .empty base :: b) bs st (fBase + 1 + fBody) r
            hr ⟨_, hseq, hbTrans⟩
      | succ t' =>
          cases hrun : execSInstrs funcs fBase
              (ExecState.mk st.stack st.locals st.mem (st.ctrlDepth + bs.length + 1)
                st.peakStack (max st.peakCtrl (st.ctrlDepth + bs.length + 1)) (st.steps + 1) st.effects)
              base <;> rw [hrun] at hsub
          all_goals try exact False.elim hsub
          rcases hsub with ⟨rfl, hsc⟩
          rename_i sOut
          have hblk : execSInstrs funcs (fBase + 1)
              { st with ctrlDepth := st.ctrlDepth + bs.length } [.block .empty base] =
              .br t' { sOut with ctrlDepth := st.ctrlDepth + bs.length } := by
            rw [execSInstrs]; dsimp only; rw [hrun]
          have hseq := execSInstrs_append_term (s2 := b) hblk (fun _ hc => by cases hc)
          have hbaseNext : ∃ st1'', execSInstrs funcs (fBase + 1)
              { st with ctrlDepth := st.ctrlDepth + bs.length } (.block .empty base :: b) = .br t' st1'' ∧
              SameCore st1'' { st1 with ctrlDepth := st.ctrlDepth + bs.length } :=
            ⟨_, hseq, hsc.1.trans hcore1.1, hsc.2.1.trans hcore1.2.1,
              hsc.2.2.1.trans hcore1.2.2.1, rfl, hsc.2.2.2.2.trans hcore1.2.2.2.2⟩
          have hbodyNext : ∀ b', bs[t']? = some b' →
              ∃ rb, execSInstrs funcs fBody
                { { st1 with ctrlDepth := st.ctrlDepth + bs.length } with
                  ctrlDepth := st.ctrlDepth + (bs.length - 1 - t') } b' = rb ∧
                SameDataResult rb (brShift (bs.length - 1 - t') r) := by
            intro b' hb'
            have := hbody b' (by simpa using hb')
            simpa [Nat.add_sub_cancel, Nat.sub_sub, Nat.add_comm] using this
          rw [show fBase + fBody + (bs.length + 1) = (fBase + 1) + fBody + bs.length by omega]
          exact ih (.block .empty base :: b) t' { st1 with ctrlDepth := st.ctrlDepth + bs.length } (fBase + 1)
            (by omega) hbaseNext hbodyNext

private theorem execSInstrs_brTable_dispatch {funcs : List FuncInstance}
    {st : ExecState} {pcLoc : UInt32} {labels : List UInt32} {defLbl : UInt32}
    {target numBlocks : Nat}
    (hget : st.locals[pcLoc.toNat]? = some (.i32 (UInt32.ofNat target)))
    (hlt : target < numBlocks)
    (hnb32 : numBlocks < 2 ^ 32)
    (hlen : labels.length = numBlocks)
    (hlbls : checkBrTableLabelsAt labels 0 = true) :
    ∃ st1', execSInstrs funcs 3 st [.plain (.localGet pcLoc), .plain (.brTable labels defLbl)] = .br target st1' ∧
      SameCore st1' st := by
  have htgt32 : target < 2 ^ 32 := by omega
  have htgtNat : (UInt32.ofNat target).toNat = target := Nat.mod_eq_of_lt htgt32
  have htbl : labels.getD target defLbl = labels[target]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : target < labels.length)]
  have heq := checkBrTableLabelsAt_eq hlbls target (Nat.zero_le _) (by omega : target < labels.length)
  have hlblNat : (labels[target]'(by omega)).toNat = target := by
    rw [List.getElem?_eq_getElem (by omega : target < labels.length)] at heq
    simpa using heq
  refine ⟨ExecState.mk st.stack st.locals st.mem st.ctrlDepth
    (max st.peakStack (WasmVal.i32 (UInt32.ofNat target) :: st.stack).length)
    st.peakCtrl (st.steps + 1 + 1) st.effects, ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [execSInstrs_plain_eq (by intro c hc; cases hc)]
  have h1 : execPlainOp st (.localGet pcLoc) = .next (pushVal st (.i32 (UInt32.ofNat target))) := by
    dsimp only [execPlainOp]; rw [hget]
  rw [h1]; dsimp only
  rw [execSInstrs_plain_eq (by intro c hc; cases hc)]
  dsimp only [execPlainOp, pushVal]
  simp only [htgtNat, htbl, hlblNat]

/-! ### Value, Binary Op, Cast, Load & Store Execution Equivalences -/

private theorem execI32Bin_cons (st : ExecState) (f : UInt32 → UInt32 → WasmVal)
    (a b : UInt32) (rest : List WasmVal) (hs : st.stack = .i32 b :: .i32 a :: rest) :
    execPlainOp.execI32Bin st f = .next { st with stack := f a b :: rest, steps := st.steps + 1 } := by
  unfold execPlainOp.execI32Bin; rw [hs]

private theorem execI64Bin_cons (st : ExecState) (f : UInt64 → UInt64 → WasmVal)
    (a b : UInt64) (rest : List WasmVal) (hs : st.stack = .i64 b :: .i64 a :: rest) :
    execPlainOp.execI64Bin st f = .next { st with stack := f a b :: rest, steps := st.steps + 1 } := by
  unfold execPlainOp.execI64Bin; rw [hs]

private theorem execPlainOp_i32_binop {st : ExecState} {ins : Instr} {op : BinOpV2}
    {opTy : IntTy} {a b : UInt64} {rest : List WasmVal}
    (h32 : opTy.is64 = false) (hw32 : opTy.bitWidth = 32)
    (ha : maskVal opTy a = a) (hb : maskVal opTy b = b)
    (hs : st.stack = .i32 b.toUInt32 :: .i32 a.toUInt32 :: rest)
    (hm : matchesI32BinOp ins op = true) :
    ∃ st', execPlainOp st ins = .next st' ∧
      st'.stack = encodeWasmVal (op.resultTy opTy) (evalBinOpV2 op opTy a b) :: rest ∧
      st'.locals = st.locals ∧ st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧
      st'.effects = st.effects := by
  have hma : a.toUInt32.toUInt64 = a := toUInt32_toUInt64_of_masked32 h32 ha
  have hmb : b.toUInt32.toUInt64 = b := toUInt32_toUInt64_of_masked32 h32 hb
  have hlt_a : a.toNat < 4294967296 := by
    have := ha ▸ maskVal_toNat_lt a; rw [hw32] at this; exact this
  have hlt_b : b.toNat < 4294967296 := by
    have := hb ▸ maskVal_toNat_lt b; rw [hw32] at this; exact this
  have haNat : a.toUInt32.toNat = a.toNat := by simp [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hlt_a]
  have hbNat : b.toUInt32.toNat = b.toNat := by simp [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt hlt_b]
  have hmask32 : ∀ v : UInt64, (maskVal opTy v).toUInt32 = v.toUInt32 := fun v => by
    apply u32_ext_lsb; intro i hi
    simp only [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
      maskVal_bit_lt opTy v i (by omega), hw32, Bool.and_true]
  have hsh32 : opTy.shiftMask = 31 := by cases opTy <;> simp [IntTy.bitWidth, IntTy.shiftMask] at hw32 ⊢
  have hsext32 : (sextToU64 opTy a).toUInt32 = a.toUInt32 ∧ (sextToU64 opTy b).toUInt32 = b.toUInt32 := by
    constructor
    · apply u32_ext_lsb; intro i hi
      rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, sextToU64_bit opTy a i (by omega)]
      simp [hi, hw32, UInt64.toBitVec_toUInt32]
    · apply u32_ext_lsb; intro i hi
      rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, sextToU64_bit opTy b i (by omega)]
      simp [hi, hw32, UInt64.toBitVec_toUInt32]
  have hres32 : (op.resultTy opTy).is64 = false := by
    cases op <;> cases opTy <;> simp [BinOpV2.resultTy, BinOpV2.isComparison, IntTy.is64] at h32 ⊢
  cases op <;> cases ins <;> simp [matchesI32BinOp] at hm
  all_goals
    refine ⟨_, execI32Bin_cons st _ a.toUInt32 b.toUInt32 rest hs, ?_, rfl, rfl, rfl, rfl⟩
    simp only [encodeWasmVal, hres32, Bool.false_eq_true, ↓reduceIte, evalBinOpV2, ha, hb]
  · rw [hmask32]; apply congrArg (· :: rest); apply congrArg WasmVal.i32
    apply u32_eq_of_toNat; simp [UInt32.toNat_add, haNat, hbNat]
  · rw [hmask32]; apply congrArg (· :: rest); apply congrArg WasmVal.i32
    apply u32_eq_of_toNat; simp [UInt32.toNat_sub, haNat, hbNat]
  · apply congrArg (· :: rest); apply congrArg WasmVal.i32
    apply u32_ext_lsb; intro i hi; simp [UInt32.toBitVec_and, UInt64.toBitVec_toUInt32, hi]
  · apply congrArg (· :: rest); apply congrArg WasmVal.i32
    apply u32_ext_lsb; intro i hi; simp [UInt32.toBitVec_or, UInt64.toBitVec_toUInt32, hi]
  · apply congrArg (· :: rest); apply congrArg WasmVal.i32
    apply u32_ext_lsb; intro i hi; simp [UInt32.toBitVec_xor, UInt64.toBitVec_toUInt32, hi]
  · rw [hmask32, hsh32]; apply congrArg (· :: rest); apply congrArg WasmVal.i32
    apply u32_ext_lsb; intro i hi
    have hshNat : (b.toUInt32 &&& 31).toNat = (b.toUInt32 &&& 31).toUInt64.toNat := (UInt32.toNat_toUInt64 _).symm
    have hshLt : (b.toUInt32 &&& 31).toNat < 32 := by
      rw [UInt32.toNat_and]; change b.toUInt32.toNat &&& (2 ^ 5 - 1) < 2 ^ 5
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
      u32_shl_getLsbD _ _ i hi, u64_shl_getLsbD _ _ i (by omega),
      Nat.mod_eq_of_lt hshLt, ← hshNat, Nat.mod_eq_of_lt (by omega : (b.toUInt32 &&& 31).toNat < 64)]
    by_cases hle : (b.toUInt32 &&& 31).toNat ≤ i
    · have hlt32 : i - (b.toUInt32 &&& 31).toNat < 32 := by omega
      simp only [hle, decide_true, Bool.true_and, UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, hlt32]
    · simp only [hle, decide_false, Bool.false_and]
  · rw [hmask32, hsh32]; apply congrArg (· :: rest); apply congrArg WasmVal.i32
    apply u32_ext_lsb; intro i hi
    have hshNat : (b.toUInt32 &&& 31).toNat = (b.toUInt32 &&& 31).toUInt64.toNat := (UInt32.toNat_toUInt64 _).symm
    have hshLt : (b.toUInt32 &&& 31).toNat < 32 := by
      rw [UInt32.toNat_and]; change b.toUInt32.toNat &&& (2 ^ 5 - 1) < 2 ^ 5
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
      u32_shr_getLsbD, u64_shr_getLsbD,
      Nat.mod_eq_of_lt hshLt, ← hshNat, Nat.mod_eq_of_lt (by omega : (b.toUInt32 &&& 31).toNat < 64)]
    by_cases hlt : (b.toUInt32 &&& 31).toNat + i < 32
    · rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, decide_eq_true hlt, Bool.true_and]
    · by_cases hlt64 : (b.toUInt32 &&& 31).toNat + i < 64
      · have hm0 := maskVal_bit_lt opTy a ((b.toUInt32 &&& 31).toNat + i) hlt64
        rw [ha, hw32, decide_eq_false hlt, Bool.and_false] at hm0
        rw [hm0, BitVec.getLsbD_of_ge _ _ (by omega)]
      · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
  · apply congrArg (· :: rest); apply congrArg WasmVal.i32
    apply u32_ext_lsb; intro i hi
    rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
      i32ShrSVal_bit _ _ i hi, shrSVal_bit opTy a b i (by omega), hsh32, hw32]
    dsimp only
    by_cases hadd : i + (b.toUInt32 &&& 31).toNat < 32
    · simp only [hi, hadd, decide_true, ↓reduceIte, UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth,
        Bool.true_and]
      try (rw [Nat.add_comm (b.toUInt32 &&& 31).toNat i]; simp [hadd])
    · simp only [hi, hadd, decide_true, ↓reduceIte, UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth,
        Bool.true_and, show (31 : Nat) < 32 by decide]
      try (rw [Nat.add_comm (b.toUInt32 &&& 31).toNat i]; simp [hadd])
  · have heq : (a.toUInt32 == b.toUInt32) = (a == b) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
      exact ⟨fun h => by rw [← hma, ← hmb, h], fun h => by rw [h]⟩
    rw [heq]; cases a == b <;> rfl
  · have heq : (a.toUInt32 != b.toUInt32) = (a != b) := by
      apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne]
      exact ⟨fun h hc => h (by rw [hc]), fun h hc => h (by rw [← hma, ← hmb, hc])⟩
    rw [heq]; cases a != b <;> rfl
  · have hiff : (a.toUInt32 < b.toUInt32) ↔ (a < b) := by
      simp only [UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, haNat, hbNat]
    by_cases h : a < b
    · simp [h, hiff.mpr h]
    · simp [h, show ¬(a.toUInt32 < b.toUInt32) from fun h' => h (hiff.mp h')]
  · have hiff : (a.toUInt32 ≤ b.toUInt32) ↔ (a ≤ b) := by
      simp only [UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le, haNat, hbNat]
    by_cases h : a ≤ b
    · simp [h, hiff.mpr h]
    · simp [h, show ¬(a.toUInt32 ≤ b.toUInt32) from fun h' => h (hiff.mp h')]
  · have hiff : (b.toUInt32 < a.toUInt32) ↔ (b < a) := by
      simp only [UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, haNat, hbNat]
    by_cases h : b < a
    · simp [h, hiff.mpr h]
    · simp [h, show ¬(b.toUInt32 < a.toUInt32) from fun h' => h (hiff.mp h')]
  · have hiff : (b.toUInt32 ≤ a.toUInt32) ↔ (b ≤ a) := by
      simp only [UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le, haNat, hbNat]
    by_cases h : b ≤ a
    · simp [h, hiff.mpr h]
    · simp [h, show ¬(b.toUInt32 ≤ a.toUInt32) from fun h' => h (hiff.mp h')]
  · rw [signedLt_eq_i32LtS h32 ha hb, hsext32.1, hsext32.2]
    cases i32LtSVal a.toUInt32 b.toUInt32 <;> rfl
  · rw [signedLt_eq_i32LtS h32 hb ha, hsext32.1, hsext32.2]
    cases i32LtSVal b.toUInt32 a.toUInt32 <;> rfl
  · rw [signedLt_eq_i32LtS h32 hb ha, hsext32.1, hsext32.2]
    cases i32LtSVal b.toUInt32 a.toUInt32 <;> rfl
  · rw [signedLt_eq_i32LtS h32 ha hb, hsext32.1, hsext32.2]
    cases i32LtSVal a.toUInt32 b.toUInt32 <;> rfl

private theorem execPlainOp_i64_binop {st : ExecState} {ins : Instr} {op : BinOpV2}
    {opTy : IntTy} {a b : UInt64} {rest : List WasmVal}
    (h64 : opTy.is64 = true)
    (hs : st.stack = .i64 b :: .i64 a :: rest)
    (hm : matchesI64BinOp ins op = true) :
    ∃ st', execPlainOp st ins = .next st' ∧
      st'.stack = encodeWasmVal (op.resultTy opTy) (evalBinOpV2 op opTy a b) :: rest ∧
      st'.locals = st.locals ∧ st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧
      st'.effects = st.effects := by
  have hm64 : ∀ v : UInt64, maskVal opTy v = v := fun v => by
    apply u64_ext_lsb; intro i hi
    rw [maskVal_bit_lt opTy v i hi]
    have hw64 : opTy.bitWidth = 64 := by cases opTy <;> simp [IntTy.is64, IntTy.bitWidth] at h64 ⊢
    simp [hw64, hi]
  have hsh64 : opTy.shiftMask = 63 := by cases opTy <;> simp [IntTy.is64, IntTy.shiftMask] at h64 ⊢
  have hshEq : (b.toUInt32 &&& 63).toUInt64 = b &&& 63 := by
    apply u64_ext_lsb; intro i hi
    rw [UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
      UInt64.toBitVec_and, BitVec.getLsbD_and]
    by_cases h6 : i < 6
    · have h32 : i < 32 := by omega
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth,
        decide_eq_true h32, Bool.true_and]
      have hm1 : (63 : UInt32).toBitVec.getLsbD i = true := by
        have h : ∀ j : Fin 6, (63 : UInt32).toBitVec.getLsbD j.val = true := by decide
        exact h ⟨i, h6⟩
      have hm2 : (63 : UInt64).toBitVec.getLsbD i = true := by
        have h : ∀ j : Fin 6, (63 : UInt64).toBitVec.getLsbD j.val = true := by decide
        exact h ⟨i, h6⟩
      rw [hm1, hm2]
    · have hm2 : (63 : UInt64).toBitVec.getLsbD i = false := by
        change ((63 : Nat).testBit i) = false
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hm2, Bool.and_false]
      by_cases h32 : i < 32
      · rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
        have hm1 : (63 : UInt32).toBitVec.getLsbD i = false := by
          change ((63 : Nat).testBit i) = false
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hm1, Bool.and_false]
      · exact BitVec.getLsbD_of_ge _ _ (by omega)
  have hshrEq : shrSVal opTy a b = i64ShrSVal a b := by
    have hsext64 : sextToU64 opTy a = a := by
      apply u64_ext_lsb; intro i hi
      rw [sextToU64_bit opTy a i hi]
      have hw64 : opTy.bitWidth = 64 := by cases opTy <;> simp [IntTy.is64, IntTy.bitWidth] at h64 ⊢
      simp [hw64, hi]
    apply u64_ext_lsb; intro i hi
    rw [shrSVal_bit opTy a b i hi, i64ShrSVal_bit a b i hi]
    have hw64 : opTy.bitWidth = 64 := by cases opTy <;> simp [IntTy.is64, IntTy.bitWidth] at h64 ⊢
    have hshNat : (b.toUInt32 &&& opTy.shiftMask).toNat = (b &&& 63).toNat := by
      rw [hsh64, ← UInt32.toNat_toUInt64, hshEq]
    simp [hw64, hi, hshNat]
  cases op <;> cases ins <;> simp [matchesI64BinOp] at hm
  all_goals
    refine ⟨_, execI64Bin_cons st _ a b rest hs, ?_, rfl, rfl, rfl, rfl⟩
    simp only [encodeWasmVal, BinOpV2.resultTy, BinOpV2.isComparison,
      ↓reduceIte, Bool.false_eq_true, evalBinOpV2, hm64, hsh64, hshEq, hshrEq]
  all_goals first
    | (simp only [h64, ↓reduceIte]; rfl)
    | (simp only [IntTy.is64];
       first
       | (rw [signedLt_eq_i64LtS h64]; cases i64LtSVal a b <;> rfl)
       | (rw [signedLt_eq_i64LtS h64]; cases i64LtSVal b a <;> rfl)
       | (cases (a == b) <;> rfl)
       | (cases (a != b) <;> rfl)
       | (by_cases hc : a < b <;> simp [hc] <;> decide)
       | (by_cases hc : a ≤ b <;> simp [hc] <;> decide)
       | (by_cases hc : b < a <;> simp [hc] <;> decide)
       | (by_cases hc : b ≤ a <;> simp [hc] <;> decide)
       | (cases opTy <;> simp [IntTy.is64] at h64 ⊢))

private theorem sext64From32_toUInt32_eq {ty : IntTy} (h32 : ty.is64 = false)
    {v : UInt64} :
    sext64From32 (sextToU64 ty v).toUInt32.toUInt64 = sextToU64 ty v := by
  have hw32 : ty.bitWidth ≤ 32 := by cases ty <;> simp [IntTy.is64, IntTy.bitWidth] at h32 ⊢
  let x : UInt64 := (sextToU64 ty v).toUInt32.toUInt64
  have hx_def : x = (sextToU64 ty v).toUInt32.toUInt64 := rfl
  have hlow : x &&& 0xFFFFFFFF = x := by
    apply u64_ext_lsb; intro k hk
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, hx_def, UInt32.toBitVec_toUInt64,
      BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and]
    by_cases h32k : k < 32
    · have hm : (0xFFFFFFFF : UInt64).toBitVec.getLsbD k = true := by
        change (0xFFFFFFFF : Nat).testBit k = true
        rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 2 ^ 0 by omega,
          nat_testBit_two_pow_sub_two_pow (by omega : 0 ≤ 32)]
        simp [h32k]
      rw [hm, Bool.and_true]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), Bool.false_and]
  have hsign : ((x &&& 0x80000000) != 0) = x.toBitVec.getLsbD 31 := by
    have := u64_and_signBit_bne_zero .u32 x
    change ((x &&& 0xFFFFFFFF) &&& 0x80000000 != 0) = x.toBitVec.getLsbD 31 at this
    rwa [hlow] at this
  have hbit31 : x.toBitVec.getLsbD 31 = v.toBitVec.getLsbD (ty.bitWidth - 1) := by
    rw [hx_def, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth,
      UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth]
    simp only [show (31 : Nat) < 64 by omega, show (31 : Nat) < 32 by omega, decide_true, Bool.true_and]
    rw [sextToU64_bit ty v 31 (by omega)]
    by_cases hlt : 31 < ty.bitWidth
    · simp [show ty.bitWidth = 32 by omega]
    · simp [hlt]
  apply u64_ext_lsb; intro i hi
  unfold sext64From32; dsimp only
  rw [hlow, hsign, hbit31, sextToU64_bit ty v i hi]
  by_cases hs : v.toBitVec.getLsbD (ty.bitWidth - 1) = true
  · simp only [hs, ↓reduceIte, UInt64.toBitVec_or, BitVec.getLsbD_or,
      hx_def, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth,
      UInt64.toBitVec_toUInt32, decide_eq_true hi, Bool.true_and]
    by_cases h32i : i < 32
    · have hhi : (0xFFFFFFFF00000000 : UInt64).toBitVec.getLsbD i = false := by
        change (0xFFFFFFFF00000000 : Nat).testBit i = false
        rw [show (0xFFFFFFFF00000000 : Nat) = 2 ^ 64 - 2 ^ 32 by omega,
          nat_testBit_two_pow_sub_two_pow (by omega : 32 ≤ 64)]
        simp [hi, show ¬(32 ≤ i) by omega]
      rw [hhi, Bool.or_false, decide_eq_true h32i, Bool.true_and, sextToU64_bit ty v i hi, hs]
    · have hhi : (0xFFFFFFFF00000000 : UInt64).toBitVec.getLsbD i = true := by
        change (0xFFFFFFFF00000000 : Nat).testBit i = true
        rw [show (0xFFFFFFFF00000000 : Nat) = 2 ^ 64 - 2 ^ 32 by omega,
          nat_testBit_two_pow_sub_two_pow (by omega : 32 ≤ 64)]
        simp [hi, show 32 ≤ i by omega]
      rw [hhi, Bool.or_true]; simp [show ¬(i < ty.bitWidth) by omega]
  · have hsf : v.toBitVec.getLsbD (ty.bitWidth - 1) = false := by cases h : v.toBitVec.getLsbD (ty.bitWidth - 1) <;> simp_all
    simp only [hsf, Bool.false_eq_true, ↓reduceIte,
      hx_def, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth,
      UInt64.toBitVec_toUInt32, decide_eq_true hi, Bool.true_and]
    by_cases h32i : i < 32
    · rw [decide_eq_true h32i, Bool.true_and, sextToU64_bit ty v i hi, hsf]
    · rw [decide_eq_false h32i, Bool.false_and]; simp [show ¬(i < ty.bitWidth) by omega]

private theorem sext32From8_toUInt64 (raw : UInt64) :
    (sext32From8 raw).toUInt64 = maskVal .u32 (sextToU64 .u8 raw) := by
  apply u64_ext_lsb; intro i hi
  rw [UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
    maskVal_bit_lt .u32 _ i hi]
  by_cases h32 : i < 32
  · simp only [IntTy.bitWidth, h32, decide_true, Bool.and_true]
    unfold sext32From8 sextToU64
    simp only [IntTy.mask, IntTy.signBit, UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth,
      decide_eq_true h32, Bool.true_and]
    by_cases hsign : ((raw &&& 255) &&& 128 != 0) = true
    · simp only [hsign, ↓reduceIte, UInt64.toBitVec_or, BitVec.getLsbD_or]
      have : (0xFFFFFF00 : UInt64).toBitVec.getLsbD i = (~~~(255 : UInt64)).toBitVec.getLsbD i := by
        have h : ∀ j : Fin 32, (0xFFFFFF00 : UInt64).toBitVec.getLsbD j.val =
            (~~~(255 : UInt64)).toBitVec.getLsbD j.val := by decide
        exact h ⟨i, h32⟩
      rw [this]
    · simp only [hsign, Bool.false_eq_true, ↓reduceIte]
  · simp [IntTy.bitWidth, h32, BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ i)]

private theorem sext32From16_toUInt64 (raw : UInt64) :
    (sext32From16 raw).toUInt64 = maskVal .u32 (sextToU64 .u16 raw) := by
  apply u64_ext_lsb; intro i hi
  rw [UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
    maskVal_bit_lt .u32 _ i hi]
  by_cases h32 : i < 32
  · simp only [IntTy.bitWidth, h32, decide_true, Bool.and_true]
    unfold sext32From16 sextToU64
    simp only [IntTy.mask, IntTy.signBit, UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth,
      decide_eq_true h32, Bool.true_and]
    by_cases hsign : ((raw &&& 65535) &&& 32768 != 0) = true
    · simp only [hsign, ↓reduceIte, UInt64.toBitVec_or, BitVec.getLsbD_or]
      have : (0xFFFF0000 : UInt64).toBitVec.getLsbD i = (~~~(65535 : UInt64)).toBitVec.getLsbD i := by
        have h : ∀ j : Fin 32, (0xFFFF0000 : UInt64).toBitVec.getLsbD j.val =
            (~~~(65535 : UInt64)).toBitVec.getLsbD j.val := by decide
        exact h ⟨i, h32⟩
      rw [this]
    · simp only [hsign, Bool.false_eq_true, ↓reduceIte]
  · simp [IntTy.bitWidth, h32, BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ i)]

/-! ### Local-Holding Simulation Invariant -/

private def SubDef (defB defG : List Bool) : Prop :=
  ∀ (id : Nat), defB[id]? = some true → defG[id]? = some true

private def EnvTyped (f : FunctionV2) (defB : List Bool) (env : List UInt64) : Prop :=
  env.length = f.valueTypes.length ∧
  defB.length = f.valueTypes.length ∧
  ∀ (id : Nat) (ty : IntTy), defB[id]? = some true → f.valueTypes[id]? = some ty →
    ∃ v, env[id]? = some v ∧ maskVal ty v = v

private def LocalsMatch (f : FunctionV2) (fp : WasmV2FuncPlan) (defB : List Bool)
    (hold : List UInt32) (env : List UInt64) (locals : List WasmVal) : Prop :=
  hold.length = fp.pcLocal.toNat ∧
  fp.pcLocal.toNat < locals.length ∧
  ∀ (loc : Nat) (hv : UInt32), hold[loc]? = some hv → hv ≠ noVal →
    ∃ ty v, f.valueTypes[hv.toNat]? = some ty ∧
      defB[hv.toNat]? = some true ∧
      env[hv.toNat]? = some v ∧
      maskVal ty v = v ∧
      locals[loc]? = some (encodeWasmVal ty v) ∧
      fp.valLocals[hv.toNat]? = some (UInt32.ofNat loc)

private theorem LocalsMatch_lookup {f : FunctionV2} {fp : WasmV2FuncPlan}
    {defB : List Bool} {hold : List UInt32} {env : List UInt64} {locals : List WasmVal}
    {id : Nat} {loc : UInt32} {ty : IntTy}
    (hnoVal : f.valueTypes.length < noVal.toNat)
    (hlm : LocalsMatch f fp defB hold env locals)
    (hch : checkHolding hold fp id = some loc)
    (hty : f.valueTypes[id]? = some ty) :
    ∃ v, env[id]? = some v ∧ maskVal ty v = v ∧
      locals[loc.toNat]? = some (encodeWasmVal ty v) := by
  obtain ⟨_, hv, hget, hveq⟩ := checkHolding_spec hch
  have hidLt : id < f.valueTypes.length := (List.getElem?_eq_some_iff.mp hty).1
  have hne : hv ≠ noVal := by intro hc; subst hc; omega
  obtain ⟨ty', v, hty', _, henv, hmask, hloc, _⟩ := hlm.2.2 loc.toNat hv hget hne
  rw [hveq, hty] at hty'; cases hty'
  rw [hveq] at henv
  exact ⟨v, henv, hmask, hloc⟩

private theorem LocalsMatch_set {f : FunctionV2} {fp : WasmV2FuncPlan}
    {defG defB : List Bool} {hold hold' : List UInt32} {env : List UInt64} {locals : List WasmVal}
    {dst : Nat} {ty : IntTy} {v : UInt64} {dLoc : UInt32}
    (hnoVal : f.valueTypes.length < noVal.toNat)
    (henvLen : dst < env.length)
    (hdefLen : dst < defB.length)
    (hsub : SubDef defB defG)
    (hgFalse : defG[dst]? = some false)
    (hdt : f.valueTypes[dst]? = some ty)
    (hvl : fp.valLocals[dst]? = some dLoc)
    (hmask : maskVal ty v = v)
    (hsh : setHolding hold dLoc (UInt32.ofNat dst) = some hold')
    (hlm : LocalsMatch f fp defB hold env locals) :
    LocalsMatch f fp (defB.set dst true) hold' (env.set dst v)
      (locals.set dLoc.toNat (encodeWasmVal ty v)) := by
  obtain ⟨hdlt, rfl⟩ := setHolding_spec hsh
  have hdstLt : dst < f.valueTypes.length := (List.getElem?_eq_some_iff.mp hdt).1
  have hdst32 : dst < 2 ^ 32 := Nat.lt_trans (Nat.lt_trans hdstLt hnoVal) noVal.toBitVec.isLt
  have hdstNat : (UInt32.ofNat dst).toNat = dst := Nat.mod_eq_of_lt hdst32
  have hdLocLt : dLoc.toNat < locals.length := by have := hlm.1; have := hlm.2.1; omega
  have hdLoc32 : dLoc.toNat < 2 ^ 32 := dLoc.toBitVec.isLt
  refine ⟨by rw [List.length_set]; exact hlm.1, by rw [List.length_set]; exact hlm.2.1, ?_⟩
  intro loc hv hget hne
  by_cases heq : loc = dLoc.toNat
  · subst heq
    rw [List.getElem?_set_self hdlt] at hget; cases hget
    refine ⟨ty, v, by rw [hdstNat]; exact hdt, by rw [hdstNat, List.getElem?_set_self hdefLen],
      by rw [hdstNat, List.getElem?_set_self henvLen], hmask,
      List.getElem?_set_self hdLocLt, ?_⟩
    rw [hdstNat, hvl]
    exact congrArg some (u32_eq_of_toNat (show (UInt32.ofNat dLoc.toNat).toNat = dLoc.toNat from Nat.mod_eq_of_lt hdLoc32)).symm
  · rw [List.getElem?_set_ne (Ne.symm heq)] at hget
    obtain ⟨ty', v', hty', hdef', henv', hmask', hloc', hvl'⟩ := hlm.2.2 loc hv hget hne
    have hneDst : hv.toNat ≠ dst := by
      intro hc; rw [hc] at hdef'
      have := hsub dst hdef'; rw [hgFalse] at this; cases this
    refine ⟨ty', v', hty', by rw [List.getElem?_set_ne (Ne.symm hneDst)]; exact hdef',
      by rw [List.getElem?_set_ne (Ne.symm hneDst)]; exact henv', hmask',
      by rw [List.getElem?_set_ne (Ne.symm heq)]; exact hloc', hvl'⟩

private theorem EnvTyped_set {f : FunctionV2} {defB : List Bool} {env : List UInt64}
    {dst : Nat} {ty : IntTy} {v : UInt64}
    (ht : EnvTyped f defB env) (hdt : f.valueTypes[dst]? = some ty) (hmask : maskVal ty v = v) :
    EnvTyped f (defB.set dst true) (env.set dst v) := by
  have hdstLt : dst < f.valueTypes.length := (List.getElem?_eq_some_iff.mp hdt).1
  have henvLen : dst < env.length := by rw [ht.1]; exact hdstLt
  refine ⟨by rw [List.length_set]; exact ht.1, by rw [List.length_set]; exact ht.2.1, ?_⟩
  intro id ty' hdef hty
  by_cases heq : id = dst
  · subst heq; rw [hdt] at hty; cases hty
    exact ⟨v, by rw [List.getElem?_set_self henvLen], hmask⟩
  · rw [List.getElem?_set_ne (Ne.symm heq)] at hdef ⊢
    exact ht.2.2 id ty' hdef hty


/-! ### `MatchesAt` Uniqueness, `BlockShape` Determinism, and Plain-Slice Execution Helpers -/

private theorem MatchesAt_unique {body : List Instr} {p1 p2 : Nat} {s1 s2 : List Instr}
    (h1 : MatchesAt body p1 p2 s1) (h2 : MatchesAt body p1 p2 s2) : s1 = s2 :=
  List.append_cancel_right (h1.2.2.symm.trans h2.2.2)

private theorem list_eq_of_plain_append_nonplain {a1 a2 t1 t2 : List Instr}
    (h1 : ∀ i ∈ a1, IsPlain i) (h2 : ∀ i ∈ a2, IsPlain i)
    (hd1 : ∀ hd, t1.head? = some hd → ¬IsPlain hd)
    (hd2 : ∀ hd, t2.head? = some hd → ¬IsPlain hd)
    (heq : a1 ++ t1 = a2 ++ t2) : a1 = a2 ∧ t1 = t2 := by
  induction a1 generalizing a2 with
  | nil =>
      cases a2 with
      | nil => exact ⟨rfl, heq⟩
      | cons y ys =>
          simp only [List.nil_append, List.cons_append] at heq
          exact False.elim (hd1 y (by rw [heq]; rfl) (h2 y (by simp)))
  | cons x xs ih =>
      cases a2 with
      | nil =>
          simp only [List.nil_append, List.cons_append] at heq
          exact False.elim (hd2 x (by rw [← heq]; rfl) (h1 x (by simp)))
      | cons y ys =>
          simp only [List.cons_append] at heq
          obtain ⟨hxy, htail⟩ := List.cons.inj heq
          subst hxy
          obtain ⟨hxs, hts⟩ := ih (fun i hi => h1 i (List.mem_cons_of_mem _ hi))
            (fun i hi => h2 i (List.mem_cons_of_mem _ hi)) htail
          exact ⟨congrArg (x :: ·) hxs, hts⟩

private theorem BlockShape_eq_of_toRaw_eq {sh1 sh2 : BlockShape}
    (hp1 : match sh1 with
      | .flat raw => ∀ i ∈ raw, IsPlain i
      | .brIf pre t e => (∀ i ∈ pre, IsPlain i) ∧ (∀ i ∈ t, IsPlain i) ∧ (∀ i ∈ e, IsPlain i))
    (hp2 : match sh2 with
      | .flat raw => ∀ i ∈ raw, IsPlain i
      | .brIf pre t e => (∀ i ∈ pre, IsPlain i) ∧ (∀ i ∈ t, IsPlain i) ∧ (∀ i ∈ e, IsPlain i))
    (heq : sh1.toRaw = sh2.toRaw) : sh1 = sh2 := by
  cases sh1 with
  | flat r1 =>
      cases sh2 with
      | flat r2 => simp [BlockShape.toRaw] at heq; exact congrArg BlockShape.flat heq
      | brIf p2 t2 e2 =>
          exfalso
          have hmem : Instr.if_ .empty ∈ r1 := by
            rw [show r1 = p2 ++ .if_ .empty :: (t2 ++ .else_ :: (e2 ++ [.end])) by
              simpa [BlockShape.toRaw, List.append_assoc] using heq]
            simp
          exact hp1 _ hmem
  | brIf p1 t1 e1 =>
      cases sh2 with
      | flat r2 =>
          exfalso
          have hmem : Instr.if_ .empty ∈ r2 := by
            rw [show r2 = p1 ++ .if_ .empty :: (t1 ++ .else_ :: (e1 ++ [.end])) by
              simpa [BlockShape.toRaw, List.append_assoc] using heq.symm]
            simp
          exact hp2 _ hmem
      | brIf p2 t2 e2 =>
          simp only [BlockShape.toRaw, List.append_assoc, List.cons_append, List.nil_append] at heq
          obtain ⟨hp, hr1⟩ := list_eq_of_plain_append_nonplain hp1.1 hp2.1
            (fun hd h => by simp at h; subst h; simp [IsPlain])
            (fun hd h => by simp at h; subst h; simp [IsPlain]) heq
          obtain ⟨_, hr2⟩ := List.cons.inj hr1
          obtain ⟨ht, hr3⟩ := list_eq_of_plain_append_nonplain hp1.2.1 hp2.2.1
            (fun hd h => by simp at h; subst h; simp [IsPlain])
            (fun hd h => by simp at h; subst h; simp [IsPlain]) hr2
          obtain ⟨_, hr4⟩ := List.cons.inj hr3
          obtain ⟨he, _⟩ := list_eq_of_plain_append_nonplain hp1.2.2 hp2.2.2
            (fun hd h => by simp at h; subst h; simp [IsPlain])
            (fun hd h => by simp at h; subst h; simp [IsPlain]) hr4
          subst hp; subst ht; subst he; rfl

private theorem exec_plain_step {funcs : List FuncInstance} {f : Nat}
    {st st' : ExecState} {i : Instr} {rest : List SInstr} {r : CtrlResult}
    (hp : execPlainOp st i = .next st')
    (hcall : ∀ c, i ≠ .call c)
    (hrest : execSInstrs funcs f st' rest = r) :
    execSInstrs funcs (f + 1) st (.plain i :: rest) = r := by
  cases i <;> simp only [execSInstrs, hp, hrest]
  exact absurd rfl (hcall _)

private theorem exec_localGet {funcs : List FuncInstance} {body : List Instr}
    {pos np : Nat} {loc : UInt32} {v : WasmVal} {st : ExecState}
    (hloc : st.locals[loc.toNat]? = some v)
    (h : expectLocalGet body pos loc = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ st', execSInstrs funcs 2 st (seg.map .plain) = .next st' ∧
        st'.stack = v :: st.stack ∧ st'.locals = st.locals ∧
        st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧ st'.effects = st.effects := by
  refine ⟨[.localGet loc], MatchesAt_of_expectLocalGet h, by simp [IsPlain],
    pushVal st v, ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [List.map_singleton, execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp]; rw [hloc]; rfl

private theorem exec_localSet {funcs : List FuncInstance} {body : List Instr}
    {pos np : Nat} {loc : UInt32} {v cur : WasmVal} {rest : List WasmVal} {st : ExecState}
    (hs : st.stack = v :: rest)
    (hloc : st.locals[loc.toNat]? = some cur)
    (hty : v.ty = cur.ty)
    (h : expectLocalSet body pos loc = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ st', execSInstrs funcs 2 st (seg.map .plain) = .next st' ∧
        st'.stack = rest ∧ st'.locals = st.locals.set loc.toNat v ∧
        st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧ st'.effects = st.effects := by
  refine ⟨[.localSet loc], MatchesAt_of_expectLocalSet h, by simp [IsPlain],
    { st with stack := rest, locals := st.locals.set loc.toNat v, steps := st.steps + 1 },
    ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [List.map_singleton, execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp]; rw [hs, hloc]; simp [hty]; rfl

private theorem exec_i32Const {funcs : List FuncInstance} {body : List Instr}
    {pos np : Nat} {val : UInt32} {st : ExecState}
    (h : expectI32Const body pos val = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ st', execSInstrs funcs 2 st (seg.map .plain) = .next st' ∧
        st'.stack = .i32 val :: st.stack ∧ st'.locals = st.locals ∧
        st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧ st'.effects = st.effects := by
  refine ⟨[.i32Const val], MatchesAt_of_expectI32Const h, by simp [IsPlain],
    pushVal st (.i32 val), by rw [List.map_singleton, execSInstrs_plain_eq (by intro c hc; cases hc)]; rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem exec_i64Const {funcs : List FuncInstance} {body : List Instr}
    {pos np : Nat} {val : UInt64} {st : ExecState}
    (h : expectI64Const body pos val = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ st', execSInstrs funcs 2 st (seg.map .plain) = .next st' ∧
        st'.stack = .i64 val :: st.stack ∧ st'.locals = st.locals ∧
        st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧ st'.effects = st.effects := by
  refine ⟨[.i64Const val], MatchesAt_of_expectI64Const h, by simp [IsPlain],
    pushVal st (.i64 val), by rw [List.map_singleton, execSInstrs_plain_eq (by intro c hc; cases hc)]; rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem exec_i32Mask {funcs : List FuncInstance} {body : List Instr}
    {pos np : Nat} {v mask : UInt32} {rest : List WasmVal} {st : ExecState}
    (hs : st.stack = .i32 v :: rest)
    (h : expectI32Mask body pos mask = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ st', execSInstrs funcs 3 st (seg.map .plain) = .next st' ∧
        st'.stack = .i32 (v &&& mask) :: rest ∧ st'.locals = st.locals ∧
        st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧ st'.effects = st.effects := by
  unfold expectI32Mask at h
  cases h1 : expectI32Const body pos mask with
  | none => simp [h1] at h
  | some p1 =>
      simp only [h1] at h
      cases h2 : expectInstr body p1 with
      | none => simp [h2] at h
      | some pr =>
          rcases pr with ⟨ins, p2⟩; simp only [h2] at h
          cases ins <;> simp at h; subst h
          refine ⟨[.i32Const mask, .i32And],
            (MatchesAt_of_expectI32Const h1).trans (MatchesAt_of_expectInstr h2),
            by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IsPlain],
            { st with stack := .i32 (v &&& mask) :: rest, peakStack := max st.peakStack (WasmVal.i32 mask :: WasmVal.i32 v :: rest).length, steps := st.steps + 1 + 1 }, ?_, rfl, rfl, rfl, rfl, rfl⟩
          change execSInstrs funcs 3 st [.plain (.i32Const mask), .plain .i32And] = _
          rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, pushVal]
          rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execI32Bin]
          rw [hs]; rfl

private theorem exec_i32SextFromBits {funcs : List FuncInstance} {body : List Instr}
    {pos np : Nat} {ty : IntTy} {v : UInt64} {rest : List WasmVal} {st : ExecState}
    (h32 : ty.is64 = false)
    (hpos : pos ≤ body.length)
    (hv : maskVal ty v = v)
    (hs : st.stack = .i32 v.toUInt32 :: rest)
    (h : expectI32SextFromBits body pos ty.bitWidth = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ st', execSInstrs funcs 5 st (seg.map .plain) = .next st' ∧
        st'.stack = .i32 (sextToU64 ty v).toUInt32 :: rest ∧ st'.locals = st.locals ∧
        st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧ st'.effects = st.effects := by
  cases ty with
  | i64 | u64 => simp [IntTy.is64] at h32
  | i32 =>
      unfold expectI32SextFromBits at h; simp [IntTy.bitWidth] at h; subst h
      have hsext : (sextToU64 .i32 v).toUInt32 = v.toUInt32 := by
        apply u32_ext_lsb; intro i hi
        rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, UInt64.toBitVec_toUInt32,
          BitVec.getLsbD_setWidth, sextToU64_bit .i32 v i (by omega)]
        simp [IntTy.bitWidth, hi]
      exact ⟨[], MatchesAt.refl body pos hpos, by simp, st,
        by simp [execSInstrs], by rw [hs, hsext], rfl, rfl, rfl, rfl⟩
  | u32 =>
      unfold expectI32SextFromBits at h; simp [IntTy.bitWidth] at h; subst h
      have hsext : (sextToU64 .u32 v).toUInt32 = v.toUInt32 := by
        apply u32_ext_lsb; intro i hi
        rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, UInt64.toBitVec_toUInt32,
          BitVec.getLsbD_setWidth, sextToU64_bit .u32 v i (by omega)]
        simp [IntTy.bitWidth, hi]
      exact ⟨[], MatchesAt.refl body pos hpos, by simp, st,
        by simp [execSInstrs], by rw [hs, hsext], rfl, rfl, rfl, rfl⟩
  | i16 | u16 =>
      unfold expectI32SextFromBits at h; simp [IntTy.bitWidth] at h
      cases hq1 : expectI32Const body pos 16 with
      | none => simp [hq1] at h
      | some q1 =>
          simp only [hq1] at h
          cases hq2 : expectInstr body q1 with
          | none => simp [hq2] at h
          | some pr2 =>
              rcases pr2 with ⟨ins2, q2⟩; simp only [hq2] at h
              cases ins2 <;> simp at h
              cases hq3 : expectI32Const body q2 16 with
              | none => simp [hq3] at h
              | some q3 =>
                  simp only [hq3] at h
                  cases hq4 : expectInstr body q3 with
                  | none => simp [hq4] at h
                  | some pr4 =>
                      rcases pr4 with ⟨ins4, q4⟩; simp only [hq4] at h
                      cases ins4 <;> simp at h; subst h
                      have hm := (((MatchesAt_of_expectI32Const hq1).trans
                        (MatchesAt_of_expectInstr hq2)).trans
                        (MatchesAt_of_expectI32Const hq3)).trans
                        (MatchesAt_of_expectInstr hq4)
                      have hsh := i32ShrS_shl_eq_sextToU64 rfl v hv
                      let stMid1 := pushVal st (.i32 16)
                      let stMid2 := ExecState.mk (.i32 (v.toUInt32 <<< (16 &&& 31)) :: rest) st.locals st.mem st.ctrlDepth (max stMid1.peakStack (WasmVal.i32 16 :: WasmVal.i32 v.toUInt32 :: rest).length) st.peakCtrl (st.steps + 1 + 1) st.effects
                      let stMid3 := pushVal stMid2 (.i32 16)
                      let stOut := ExecState.mk (.i32 (i32ShrSVal (v.toUInt32 <<< (16 &&& 31)) 16) :: rest) st.locals st.mem st.ctrlDepth (max stMid3.peakStack (WasmVal.i32 16 :: stMid2.stack).length) st.peakCtrl (stMid2.steps + 1 + 1) st.effects
                      refine ⟨[.i32Const 16, .i32Shl, .i32Const 16, .i32ShrS], hm,
                        by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp [IsPlain],
                        stOut, ?_, ?_, rfl, rfl, rfl, rfl⟩
                      · change execSInstrs funcs 5 st [.plain (.i32Const 16), .plain .i32Shl, .plain (.i32Const 16), .plain .i32ShrS] = _
                        rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, pushVal]
                        rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execI32Bin, pushVal]
                        rw [hs]; dsimp only
                        rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, pushVal]
                        rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execI32Bin, pushVal, stOut, stMid3, stMid2, stMid1]
                        rw [execSInstrs]; congr 1; apply congrArg (fun pk => ExecState.mk _ _ _ _ pk _ _ _); simp only [hs, List.length_cons]; omega
                      · have hsh' := hsh
                        simp only [IntTy.bitWidth] at hsh'
                        have h16 : (16 : UInt32) &&& 31 = 16 := by decide
                        dsimp only [stOut]; rw [h16]
                        first
                        | (exact congrArg (fun x => .i32 x :: rest) (by simpa using hsh' : i32ShrSVal (v.toUInt32 <<< 16) 16 = (sextToU64 .i16 v).toUInt32))
                        | (exact congrArg (fun x => .i32 x :: rest) (by simpa using hsh' : i32ShrSVal (v.toUInt32 <<< 16) 16 = (sextToU64 .u16 v).toUInt32))
  | i8 | u8 =>
      unfold expectI32SextFromBits at h; simp [IntTy.bitWidth] at h
      cases hq1 : expectI32Const body pos 24 with
      | none => simp [hq1] at h
      | some q1 =>
          simp only [hq1] at h
          cases hq2 : expectInstr body q1 with
          | none => simp [hq2] at h
          | some pr2 =>
              rcases pr2 with ⟨ins2, q2⟩; simp only [hq2] at h
              cases ins2 <;> simp at h
              cases hq3 : expectI32Const body q2 24 with
              | none => simp [hq3] at h
              | some q3 =>
                  simp only [hq3] at h
                  cases hq4 : expectInstr body q3 with
                  | none => simp [hq4] at h
                  | some pr4 =>
                      rcases pr4 with ⟨ins4, q4⟩; simp only [hq4] at h
                      cases ins4 <;> simp at h; subst h
                      have hm := (((MatchesAt_of_expectI32Const hq1).trans
                        (MatchesAt_of_expectInstr hq2)).trans
                        (MatchesAt_of_expectI32Const hq3)).trans
                        (MatchesAt_of_expectInstr hq4)
                      have hsh := i32ShrS_shl_eq_sextToU64 rfl v hv
                      let stMid1 := pushVal st (.i32 24)
                      let stMid2 := ExecState.mk (.i32 (v.toUInt32 <<< (24 &&& 31)) :: rest) st.locals st.mem st.ctrlDepth (max stMid1.peakStack (WasmVal.i32 24 :: WasmVal.i32 v.toUInt32 :: rest).length) st.peakCtrl (st.steps + 1 + 1) st.effects
                      let stMid3 := pushVal stMid2 (.i32 24)
                      let stOut := ExecState.mk (.i32 (i32ShrSVal (v.toUInt32 <<< (24 &&& 31)) 24) :: rest) st.locals st.mem st.ctrlDepth (max stMid3.peakStack (WasmVal.i32 24 :: stMid2.stack).length) st.peakCtrl (stMid2.steps + 1 + 1) st.effects
                      refine ⟨[.i32Const 24, .i32Shl, .i32Const 24, .i32ShrS], hm,
                        by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp [IsPlain],
                        stOut, ?_, ?_, rfl, rfl, rfl, rfl⟩
                      · change execSInstrs funcs 5 st [.plain (.i32Const 24), .plain .i32Shl, .plain (.i32Const 24), .plain .i32ShrS] = _
                        rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, pushVal]
                        rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execI32Bin, pushVal]
                        rw [hs]; dsimp only
                        rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, pushVal]
                        rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execI32Bin, pushVal, stOut, stMid3, stMid2, stMid1]
                        rw [execSInstrs]; congr 1; apply congrArg (fun pk => ExecState.mk _ _ _ _ pk _ _ _); simp only [hs, List.length_cons]; omega
                      · have hsh' := hsh
                        simp only [IntTy.bitWidth] at hsh'
                        have h24 : (24 : UInt32) &&& 31 = 24 := by decide
                        dsimp only [stOut]; rw [h24]
                        first
                        | (exact congrArg (fun x => .i32 x :: rest) (by simpa using hsh' : i32ShrSVal (v.toUInt32 <<< 24) 24 = (sextToU64 .i8 v).toUInt32))
                        | (exact congrArg (fun x => .i32 x :: rest) (by simpa using hsh' : i32ShrSVal (v.toUInt32 <<< 24) 24 = (sextToU64 .u8 v).toUInt32))



/-! ### `exec_narrow_binop` and `exec_binary_ops` -/

private theorem u32_and_shiftMask_lt32 {opTy : IntTy} (h32 : opTy.is64 = false) (hwn : opTy.bitWidth < 32)
    (b : UInt64) : (b.toUInt32 &&& opTy.shiftMask) &&& 31 = b.toUInt32 &&& opTy.shiftMask := by
  have hsh : opTy.shiftMask = 7 ∨ opTy.shiftMask = 15 := by
    cases opTy <;> simp [IntTy.is64, IntTy.bitWidth, IntTy.shiftMask] at h32 hwn ⊢
  apply u32_ext_lsb; intro i hi
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
  by_cases h5 : i < 5
  · have h31 : ∀ k : Fin 5, (31 : UInt32).toBitVec.getLsbD k.val = true := by decide
    rw [h31 ⟨i, h5⟩, Bool.and_true]
  · have h0 : opTy.shiftMask.toBitVec.getLsbD i = false := by
      rcases hsh with hs | hs
      · rw [hs]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (7 : Nat) < 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega)))
      · rw [hs]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (15 : Nat) < 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, h0, Bool.and_false, Bool.false_and]

private theorem u32_and_shiftMask_lt32_nat {opTy : IntTy} (h32 : opTy.is64 = false) (hwn : opTy.bitWidth < 32)
    (b : UInt64) : (b.toUInt32 &&& opTy.shiftMask).toNat < 32 := by
  have hsh : opTy.shiftMask = 7 ∨ opTy.shiftMask = 15 := by
    cases opTy <;> simp [IntTy.is64, IntTy.bitWidth, IntTy.shiftMask] at h32 hwn ⊢
  rcases hsh with hs | hs <;> rw [hs, UInt32.toNat_and]
  · change b.toUInt32.toNat &&& (2 ^ 3 - 1) < 32
    rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.mod_lt b.toUInt32.toNat (by decide : 0 < 2 ^ 3); omega
  · change b.toUInt32.toNat &&& (2 ^ 4 - 1) < 32
    rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.mod_lt b.toUInt32.toNat (by decide : 0 < 2 ^ 4); omega

private theorem exec_narrow_binop {funcs : List FuncInstance} {body : List Instr}
    {pos np : Nat} {lLoc rLoc : UInt32} {op : BinOpV2} {opTy : IntTy}
    {a b : UInt64} {rest : List WasmVal} {st : ExecState}
    (h32 : opTy.is64 = false) (hwn : opTy.bitWidth < 32)
    (ha : maskVal opTy a = a) (hb : maskVal opTy b = b)
    (hll : st.locals[lLoc.toNat]? = some (.i32 a.toUInt32))
    (hrl : st.locals[rLoc.toNat]? = some (.i32 b.toUInt32))
    (hst : st.stack = rest)
    (h : checkNarrowBinaryOps body pos lLoc rLoc op opTy = some np) :
    ∃ seg f, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ st', execSInstrs funcs f st (seg.map .plain) = .next st' ∧
        st'.stack = encodeWasmVal (op.resultTy opTy) (evalBinOpV2 op opTy a b) :: rest ∧
        st'.locals = st.locals ∧ st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧
        st'.effects = st.effects := by
  have hma : a.toUInt32.toUInt64 = a := toUInt32_toUInt64_of_masked32 h32 ha
  have hmb : b.toUInt32.toUInt64 = b := toUInt32_toUInt64_of_masked32 h32 hb
  have hlt_a : a.toNat < 2 ^ opTy.bitWidth := ha ▸ maskVal_toNat_lt a
  have hlt_b : b.toNat < 2 ^ opTy.bitWidth := hb ▸ maskVal_toNat_lt b
  have h232 : 2 ^ opTy.bitWidth < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hwn
  have haNat : a.toUInt32.toNat = a.toNat := by simp [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 32)]
  have hbNat : b.toUInt32.toNat = b.toNat := by simp [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
  have hres32 : (op.resultTy opTy).is64 = false := by
    cases op <;> cases opTy <;> simp [BinOpV2.resultTy, BinOpV2.isComparison, IntTy.is64] at h32 ⊢
  have hshEq := u32_and_shiftMask_lt32 h32 hwn b
  have hshLt := u32_and_shiftMask_lt32_nat h32 hwn b
  have hshNat : (b.toUInt32 &&& opTy.shiftMask).toNat = (b.toUInt32 &&& opTy.shiftMask).toUInt64.toNat :=
    (UInt32.toNat_toUInt64 _).symm
  have hgetL : execSInstrs funcs 2 st [.plain (.localGet lLoc)] = .next (pushVal st (.i32 a.toUInt32)) := by
    rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp]; rw [hll]; rfl
  have hgetLR : execSInstrs funcs 4 st [.plain (.localGet lLoc), .plain (.localGet rLoc)] =
      .next (pushVal (pushVal st (.i32 a.toUInt32)) (.i32 b.toUInt32)) := by
    simpa using execSInstrs_append_next hgetL
      (by rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, pushVal]; rw [hrl]; rfl : execSInstrs funcs 2 (pushVal st (.i32 a.toUInt32)) [.plain (.localGet rLoc)] = .next _)
      (by simp)
  unfold checkNarrowBinaryOps at h
  cases op with
  | add | sub =>
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectLocalGet body p1 rLoc with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectInstr body p2 with
              | none => simp [h3] at h
              | some pr3 =>
                  rcases pr3 with ⟨ins, p3⟩; simp only [h3] at h
                  split at h
                  · rename_i hm
                    have hm12 := (MatchesAt_of_expectLocalGet h1).trans (MatchesAt_of_expectLocalGet h2)
                    have hm3 := MatchesAt_of_expectInstr h3
                    have hstep : ∃ st3, execSInstrs funcs 2
                        (pushVal (pushVal st (.i32 a.toUInt32)) (.i32 b.toUInt32)) [.plain ins] = .next st3 ∧
                        st3.stack = .i32 (if ins = .i32Add then a.toUInt32 + b.toUInt32 else a.toUInt32 - b.toUInt32) :: rest ∧
                        st3.locals = st.locals ∧ st3.mem = st.mem ∧ st3.ctrlDepth = st.ctrlDepth ∧ st3.effects = st.effects := by
                      have hadd_or_sub : ins = .i32Add ∨ ins = .i32Sub := by
                        cases ins <;> simp [matchesI32BinOp] at hm ⊢
                      rcases hadd_or_sub with rfl | rfl
                      · refine ⟨ExecState.mk (.i32 (a.toUInt32 + b.toUInt32) :: rest)
                            st.locals st.mem st.ctrlDepth
                            (max (max st.peakStack (WasmVal.i32 a.toUInt32 :: rest).length) (WasmVal.i32 b.toUInt32 :: WasmVal.i32 a.toUInt32 :: rest).length)
                            st.peakCtrl (st.steps + 1 + 1 + 1) st.effects, ?_, by simp, rfl, rfl, rfl, rfl⟩
                        rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp]
                        rw [execI32Bin_cons (pushVal (pushVal st (.i32 a.toUInt32)) (.i32 b.toUInt32)) _ a.toUInt32 b.toUInt32 rest (by dsimp only [pushVal]; rw [hst])]
                        simp only [execSInstrs, pushVal, hst, List.length_cons]
                      · refine ⟨ExecState.mk (.i32 (a.toUInt32 - b.toUInt32) :: rest)
                            st.locals st.mem st.ctrlDepth
                            (max (max st.peakStack (WasmVal.i32 a.toUInt32 :: rest).length) (WasmVal.i32 b.toUInt32 :: WasmVal.i32 a.toUInt32 :: rest).length)
                            st.peakCtrl (st.steps + 1 + 1 + 1) st.effects, ?_, by simp, rfl, rfl, rfl, rfl⟩
                        rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp]
                        rw [execI32Bin_cons (pushVal (pushVal st (.i32 a.toUInt32)) (.i32 b.toUInt32)) _ a.toUInt32 b.toUInt32 rest (by dsimp only [pushVal]; rw [hst])]
                        simp only [execSInstrs, pushVal, hst, List.length_cons]
                    obtain ⟨st3, he3, hs3, hlo3, hme3, hcd3, hef3⟩ := hstep
                    obtain ⟨sM, hmM, hpM, st4, heM, hs4, hlo4, hme4, hcd4, hef4⟩ :=
                      exec_i32Mask (funcs := funcs) hs3 h
                    have he123 := execSInstrs_append_next hgetLR he3 (by simp)
                    have heAll := execSInstrs_append_next he123 heM (by simp)
                    have hplIns : IsPlain ins := by cases ins <;> simp [matchesI32BinOp] at hm <;> trivial
                    refine ⟨[.localGet lLoc, .localGet rLoc, ins] ++ sM, _, (hm12.trans hm3).trans hmM,
                      IsPlain_append (fun i hi => by simp at hi; rcases hi with rfl | rfl | rfl; exact trivial; exact trivial; exact hplIns) hpM,
                      st4, by simpa [List.map_append, List.append_assoc] using heAll, ?_,
                      hlo4.trans hlo3, hme4.trans hme3, hcd4.trans hcd3, hef4.trans hef3⟩
                    rw [hs4]
                    cases ins <;> simp [matchesI32BinOp] at hm
                    all_goals
                      simp only [reduceCtorEq, ↓reduceIte, encodeWasmVal, hres32, Bool.false_eq_true, evalBinOpV2, ha, hb]
                      rw [← toUInt32_mask_eq h32]
                      congr 2; congr 1
                      apply u32_eq_of_toNat
                      first
                      | (simp [UInt32.toNat_add, haNat, hbNat])
                      | (simp [UInt32.toNat_sub, haNat, hbNat]; have h264 : (2 ^ 64 : Nat) = 4294967296 * 4294967296 := by decide; omega)
                  · cases h
  | and | or | xor | eq | ne | ltU | leU | gtU | geU =>
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectLocalGet body p1 rLoc with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectInstr body p2 with
              | none => simp [h3] at h
              | some pr3 =>
                  rcases pr3 with ⟨ins, p3⟩; simp only [h3] at h
                  split at h
                  · rename_i hm; cases h
                    have hm123 := ((MatchesAt_of_expectLocalGet h1).trans (MatchesAt_of_expectLocalGet h2)).trans
                      (MatchesAt_of_expectInstr h3)
                    cases ins <;> simp [matchesI32BinOp] at hm
                    all_goals (
                      refine ⟨[.localGet lLoc, .localGet rLoc, _], 4 + 2, hm123,
                        by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> simp [IsPlain],
                        _, execSInstrs_append_next hgetLR (by rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execI32Bin, pushVal]; rw [hst, List.map_nil]; simp only [execSInstrs]; rfl) (by simp), ?_, by rfl, by rfl, by rfl, by rfl⟩
                      simp only [encodeWasmVal, hres32, Bool.false_eq_true, ↓reduceIte, evalBinOpV2, ha, hb])
                    first
                    | (apply congrArg (· :: rest); apply congrArg WasmVal.i32
                       apply u32_ext_lsb; intro i hi; simp [UInt32.toBitVec_and, UInt64.toBitVec_toUInt32, hi]; done)
                    | (apply congrArg (· :: rest); apply congrArg WasmVal.i32
                       apply u32_ext_lsb; intro i hi; simp [UInt64.toBitVec_toUInt32, hi]; done)
                    | (apply congrArg (· :: rest); apply congrArg WasmVal.i32
                       apply u32_ext_lsb; intro i hi; simp [UInt64.toBitVec_toUInt32, hi]; done)
                    | (have hiff : (a.toUInt32 = b.toUInt32) ↔ (a = b) := ⟨fun h => by rw [← hma, ← hmb, h], fun h => by rw [h]⟩
                       by_cases he : a = b
                       · simp [he]
                       · simp [he, show ¬(a.toUInt32 = b.toUInt32) from fun h' => he (hiff.mp h')])
                    | (have hiff : (a.toUInt32 = b.toUInt32) ↔ (a = b) := ⟨fun h => by rw [← hma, ← hmb, h], fun h => by rw [h]⟩
                       by_cases he : a = b
                       · simp [he]
                       · simp)
                    | (have hiff : (a.toUInt32 < b.toUInt32) ↔ (a < b) := by
                         simp only [UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, haNat, hbNat]
                       by_cases hlt : a < b
                       · simp [hlt, hiff.mpr hlt]
                       · simp [hlt, show ¬(a.toUInt32 < b.toUInt32) from fun h' => hlt (hiff.mp h')])
                    | (have hiff : (a.toUInt32 ≤ b.toUInt32) ↔ (a ≤ b) := by
                         simp only [UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le, haNat, hbNat]
                       by_cases hle : a ≤ b
                       · simp [hle, hiff.mpr hle]
                       · simp [hle, show ¬(a.toUInt32 ≤ b.toUInt32) from fun h' => hle (hiff.mp h')])
                    | (have hiff : (b.toUInt32 < a.toUInt32) ↔ (b < a) := by
                         simp only [UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, haNat, hbNat]
                       by_cases hlt : b < a
                       · simp [hlt, hiff.mpr hlt]
                       · simp [hlt, show ¬(b.toUInt32 < a.toUInt32) from fun h' => hlt (hiff.mp h')])
                    | (have hiff : (b.toUInt32 ≤ a.toUInt32) ↔ (b ≤ a) := by
                         simp only [UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le, haNat, hbNat]
                       by_cases hle : b ≤ a
                       · simp [hle, hiff.mpr hle]
                       · simp [hle, show ¬(b.toUInt32 ≤ a.toUInt32) from fun h' => hle (hiff.mp h')])
                  · cases h
  | shl =>
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectLocalGet body p1 rLoc with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectI32Mask body p2 opTy.shiftMask with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  cases h4 : expectInstr body p3 with
                  | none => simp [h4] at h
                  | some pr4 =>
                      rcases pr4 with ⟨ins4, p4⟩; simp only [h4] at h
                      cases ins4 <;> simp at h
                      obtain ⟨sSm, hmSm, hpSm, st3, heSm, hs3, hlo3, hme3, hcd3, hef3⟩ :=
                        exec_i32Mask (funcs := funcs) (by simp [pushVal, hst] : (pushVal (pushVal st (.i32 a.toUInt32)) (.i32 b.toUInt32)).stack = .i32 b.toUInt32 :: .i32 a.toUInt32 :: rest) h3
                      let st4 : ExecState := ExecState.mk (.i32 (a.toUInt32 <<< (b.toUInt32 &&& opTy.shiftMask &&& 31)) :: rest) st3.locals st3.mem st3.ctrlDepth st3.peakStack st3.peakCtrl (st3.steps + 1) st3.effects
                      have he4 : execSInstrs funcs 2 st3 [.plain .i32Shl] = .next st4 := by
                        rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execI32Bin]; rw [hs3]; rfl
                      obtain ⟨sM, hmM, hpM, st5, heM, hs5, hlo5, hme5, hcd5, hef5⟩ :=
                        exec_i32Mask (funcs := funcs) (st := st4) rfl h
                      have heAll := execSInstrs_append_next (execSInstrs_append_next (execSInstrs_append_next hgetLR heSm (by simp)) he4 (by simp)) heM (by simp)
                      refine ⟨[.localGet lLoc, .localGet rLoc] ++ sSm ++ [.i32Shl] ++ sM, _,
                        by simpa [List.append_assoc] using
                          (((MatchesAt_of_expectLocalGet h1).trans (MatchesAt_of_expectLocalGet h2)).trans hmSm).trans
                            ((MatchesAt_of_expectInstr h4).trans hmM),
                        IsPlain_append (IsPlain_append (IsPlain_append (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IsPlain]) hpSm) (by simp [IsPlain])) hpM,
                        st5, by simpa [List.map_append, List.append_assoc] using heAll, ?_,
                        hlo5.trans hlo3, hme5.trans hme3, hcd5.trans hcd3, hef5.trans hef3⟩
                      rw [hs5, hshEq]
                      simp only [encodeWasmVal, hres32, Bool.false_eq_true, ↓reduceIte, evalBinOpV2, ha, hb]
                      apply congrArg (· :: rest); apply congrArg WasmVal.i32
                      rw [← toUInt32_mask_eq h32]
                      apply u32_ext_lsb; intro i hi
                      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_and, BitVec.getLsbD_and]
                      congr 1
                      rw [u32_shl_getLsbD _ _ i hi, UInt64.toBitVec_toUInt32 (a <<< _), BitVec.getLsbD_setWidth,
                        decide_eq_true hi, Bool.true_and, u64_shl_getLsbD _ _ i (by omega),
                        Nat.mod_eq_of_lt hshLt, ← hshNat, Nat.mod_eq_of_lt (by omega : (b.toUInt32 &&& opTy.shiftMask).toNat < 64),
                        UInt64.toBitVec_toUInt32 a, BitVec.getLsbD_setWidth]
                      have : i - (b.toUInt32 &&& opTy.shiftMask).toNat < 32 := by omega
                      rw [decide_eq_true this, Bool.true_and]
  | shrU =>
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectLocalGet body p1 rLoc with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectI32Mask body p2 opTy.shiftMask with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  cases h4 : expectInstr body p3 with
                  | none => simp [h4] at h
                  | some pr4 =>
                      rcases pr4 with ⟨ins4, p4⟩; simp only [h4] at h
                      cases ins4 <;> simp at h; subst h
                      obtain ⟨sSm, hmSm, hpSm, st3, heSm, hs3, hlo3, hme3, hcd3, hef3⟩ :=
                        exec_i32Mask (funcs := funcs) (by simp [pushVal, hst] : (pushVal (pushVal st (.i32 a.toUInt32)) (.i32 b.toUInt32)).stack = .i32 b.toUInt32 :: .i32 a.toUInt32 :: rest) h3
                      let st4 : ExecState := ExecState.mk (.i32 (a.toUInt32 >>> (b.toUInt32 &&& opTy.shiftMask &&& 31)) :: rest) st3.locals st3.mem st3.ctrlDepth st3.peakStack st3.peakCtrl (st3.steps + 1) st3.effects
                      have he4 : execSInstrs funcs 2 st3 [.plain .i32ShrU] = .next st4 := by
                        rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execI32Bin]; rw [hs3]; rfl
                      have heAll := execSInstrs_append_next (execSInstrs_append_next hgetLR heSm (by simp)) he4 (by simp)
                      refine ⟨[.localGet lLoc, .localGet rLoc] ++ sSm ++ [.i32ShrU], _,
                        by simpa [List.append_assoc] using
                          (((MatchesAt_of_expectLocalGet h1).trans (MatchesAt_of_expectLocalGet h2)).trans hmSm).trans
                            (MatchesAt_of_expectInstr h4),
                        IsPlain_append (IsPlain_append (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IsPlain]) hpSm) (by simp [IsPlain]),
                        st4, by simpa [List.map_append, List.append_assoc] using heAll, ?_,
                        hlo3, hme3, hcd3, hef3⟩
                      dsimp only [st4]
                      rw [hshEq]
                      simp only [encodeWasmVal, hres32, Bool.false_eq_true, ↓reduceIte, evalBinOpV2, ha, hb]
                      apply congrArg (· :: rest); apply congrArg WasmVal.i32
                      apply u32_ext_lsb; intro i hi
                      rw [u32_shr_getLsbD, UInt64.toBitVec_toUInt32 (maskVal opTy _), BitVec.getLsbD_setWidth,
                        decide_eq_true hi, Bool.true_and, maskVal_bit_lt opTy _ i (by omega),
                        u64_shr_getLsbD, Nat.mod_eq_of_lt hshLt, ← hshNat,
                        Nat.mod_eq_of_lt (by omega : (b.toUInt32 &&& opTy.shiftMask).toNat < 64),
                        UInt64.toBitVec_toUInt32 a, BitVec.getLsbD_setWidth]
                      let shN := (b.toUInt32 &&& opTy.shiftMask).toNat
                      by_cases hiw : i < opTy.bitWidth
                      · simp only [hiw, decide_true, Bool.and_true]
                        by_cases hlt32 : shN + i < 32
                        · rw [decide_eq_true (show (b.toUInt32 &&& opTy.shiftMask).toNat + i < 32 from hlt32), Bool.true_and]
                        · rw [decide_eq_false (show ¬((b.toUInt32 &&& opTy.shiftMask).toNat + i < 32) from hlt32), Bool.false_and]
                          by_cases hlt64 : shN + i < 64
                          · have hmaskA := maskVal_bit_lt opTy a (shN + i) hlt64
                            rw [ha] at hmaskA
                            have hgeW : ¬(shN + i < opTy.bitWidth) := by omega
                            change false = a.toBitVec.getLsbD (shN + i)
                            rw [hmaskA, decide_eq_false hgeW, Bool.and_false]
                          · change false = a.toBitVec.getLsbD (shN + i)
                            rw [BitVec.getLsbD_of_ge _ _ (by omega)]
                      · simp only [hiw, decide_false, Bool.and_false]
                        by_cases hlt32 : shN + i < 32
                        · have hmaskA := maskVal_bit_lt opTy a (shN + i) (by omega)
                          rw [ha] at hmaskA
                          have hgeW : ¬(shN + i < opTy.bitWidth) := by omega
                          rw [decide_eq_true (show (b.toUInt32 &&& opTy.shiftMask).toNat + i < 32 from hlt32), Bool.true_and]
                          change a.toBitVec.getLsbD (shN + i) = false
                          rw [hmaskA, decide_eq_false hgeW, Bool.and_false]
                        · rw [decide_eq_false (show ¬((b.toUInt32 &&& opTy.shiftMask).toNat + i < 32) from hlt32), Bool.false_and]
  | shrS =>
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectI32SextFromBits body p1 opTy.bitWidth with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectLocalGet body p2 rLoc with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  cases h4 : expectI32Mask body p3 opTy.shiftMask with
                  | none => simp [h4] at h
                  | some p4 =>
                      simp only [h4] at h
                      cases h5 : expectInstr body p4 with
                      | none => simp [h5] at h
                      | some pr5 =>
                          rcases pr5 with ⟨ins5, p5⟩; simp only [h5] at h
                          cases ins5 <;> simp at h
                          have hm1 := MatchesAt_of_expectLocalGet h1
                          obtain ⟨sS, hmS, hpS, st2, heS, hs2, hlo2, hme2, hcd2, hef2⟩ :=
                            exec_i32SextFromBits (funcs := funcs) h32 hm1.2.1 ha (show (pushVal st (.i32 a.toUInt32)).stack = .i32 a.toUInt32 :: rest by simp [pushVal, hst]) h2
                          obtain ⟨sR, hmR, hpR, st3, heR, hs3, hlo3, hme3, hcd3, hef3⟩ :=
                            exec_localGet (funcs := funcs) (by rw [hlo2]; exact hrl) h3
                          obtain ⟨sSm, hmSm, hpSm, st4, heSm, hs4, hlo4, hme4, hcd4, hef4⟩ :=
                            exec_i32Mask (funcs := funcs) (by rw [hs3, hs2]) h4
                          let st5 : ExecState := ExecState.mk (.i32 (i32ShrSVal (sextToU64 opTy a).toUInt32 (b.toUInt32 &&& opTy.shiftMask)) :: rest) st4.locals st4.mem st4.ctrlDepth st4.peakStack st4.peakCtrl (st4.steps + 1) st4.effects
                          have he5 : execSInstrs funcs 2 st4 [.plain .i32ShrS] = .next st5 := by
                            rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execI32Bin]; rw [hs4]; rfl
                          obtain ⟨sM, hmM, hpM, st6, heM, hs6, hlo6, hme6, hcd6, hef6⟩ :=
                            exec_i32Mask (funcs := funcs) (st := st5) rfl h
                          have heAll := execSInstrs_append_next
                            (execSInstrs_append_next
                              (execSInstrs_append_next
                                (execSInstrs_append_next
                                  (execSInstrs_append_next hgetL heS (by simp))
                                  heR (by simp))
                                heSm (by simp))
                              he5 (by simp))
                            heM (by simp)
                          refine ⟨[.localGet lLoc] ++ sS ++ sR ++ sSm ++ [.i32ShrS] ++ sM, _,
                            by simpa [List.append_assoc] using
                              ((((hm1.trans hmS).trans hmR).trans hmSm).trans (MatchesAt_of_expectInstr h5)).trans hmM,
                            IsPlain_append (IsPlain_append (IsPlain_append (IsPlain_append (IsPlain_append (by simp [IsPlain]) hpS) hpR) hpSm) (by simp [IsPlain])) hpM,
                            st6, by simpa [List.map_append, List.append_assoc] using heAll, ?_,
                            (((hlo6.trans hlo4).trans hlo3).trans hlo2),
                            (((hme6.trans hme4).trans hme3).trans hme2),
                            (((hcd6.trans hcd4).trans hcd3).trans hcd2),
                            (((hef6.trans hef4).trans hef3).trans hef2)⟩
                          rw [hs6]
                          simp only [encodeWasmVal, hres32, Bool.false_eq_true, ↓reduceIte, evalBinOpV2, ha, hb]
                          apply congrArg (· :: rest); apply congrArg WasmVal.i32
                          have hshrMask : maskVal opTy (shrSVal opTy a b) = shrSVal opTy a b := by
                            unfold shrSVal; dsimp only
                            split
                            · exact maskVal_idemp opTy _
                            · split
                              · exact maskVal_idemp opTy _
                              · exact maskVal_idemp opTy _
                          rw [show (shrSVal opTy a b).toUInt32 = (maskVal opTy (shrSVal opTy a b)).toUInt32 from congrArg UInt64.toUInt32 hshrMask.symm, ← toUInt32_mask_eq h32]
                          apply u32_ext_lsb; intro i hi
                          rw [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_and, BitVec.getLsbD_and]
                          have hmaskBit : opTy.mask.toUInt32.toBitVec.getLsbD i = decide (i < opTy.bitWidth) := by
                            rw [UInt64.toBitVec_toUInt32 opTy.mask, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
                            cases opTy <;> simp [IntTy.is64, IntTy.bitWidth] at h32 hwn
                            · change ((BitVec.allOnes 8).setWidth 64).getLsbD i = decide (i < 8); exact u64_allOnes_mask_bit 8 i (by omega)
                            · change ((BitVec.allOnes 8).setWidth 64).getLsbD i = decide (i < 8); exact u64_allOnes_mask_bit 8 i (by omega)
                            · change ((BitVec.allOnes 16).setWidth 64).getLsbD i = decide (i < 16); exact u64_allOnes_mask_bit 16 i (by omega)
                            · change ((BitVec.allOnes 16).setWidth 64).getLsbD i = decide (i < 16); exact u64_allOnes_mask_bit 16 i (by omega)
                          rw [hmaskBit]
                          by_cases hiw : i < opTy.bitWidth
                          · simp only [hiw, decide_true, Bool.and_true]
                            rw [i32ShrSVal_bit _ _ i hi, hshEq, UInt64.toBitVec_toUInt32 (shrSVal opTy a b), BitVec.getLsbD_setWidth,
                              decide_eq_true hi, Bool.true_and, shrSVal_bit opTy a b i (by omega)]
                            simp only [hiw, ↓reduceIte]
                            have hbit31 : (sextToU64 opTy a).toBitVec.getLsbD 31 = a.toBitVec.getLsbD (opTy.bitWidth - 1) := by
                              rw [sextToU64_bit opTy a 31 (by decide)]
                              simp [show ¬(31 < opTy.bitWidth) by omega]
                            by_cases hadd : i + (b.toUInt32 &&& opTy.shiftMask).toNat < opTy.bitWidth
                            · have hadd32 : i + (b.toUInt32 &&& opTy.shiftMask).toNat < 32 := by omega
                              simp only [hadd, hadd32, ↓reduceIte, UInt64.toBitVec_toUInt32 (sextToU64 opTy a), BitVec.getLsbD_setWidth,
                                decide_true, Bool.true_and]
                              rw [sextToU64_bit opTy a (i + (b.toUInt32 &&& opTy.shiftMask).toNat) (by omega), ite_eq_left hadd]
                            · simp only [hadd, ↓reduceIte]
                              by_cases hadd32 : i + (b.toUInt32 &&& opTy.shiftMask).toNat < 32
                              · simp only [hadd32, ↓reduceIte, UInt64.toBitVec_toUInt32 (sextToU64 opTy a), BitVec.getLsbD_setWidth,
                                  decide_true, Bool.true_and]
                                rw [sextToU64_bit opTy a (i + (b.toUInt32 &&& opTy.shiftMask).toNat) (by omega), ite_eq_right hadd]
                              · simp only [hadd32, ↓reduceIte, UInt64.toBitVec_toUInt32 (sextToU64 opTy a), BitVec.getLsbD_setWidth,
                                  decide_eq_true (by decide : 31 < 32), Bool.true_and, hbit31]
                          · simp only [hiw, decide_false, Bool.and_false]
  | ltS | leS | gtS | geS =>
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectI32SextFromBits body p1 opTy.bitWidth with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectLocalGet body p2 rLoc with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  cases h4 : expectI32SextFromBits body p3 opTy.bitWidth with
                  | none => simp [h4] at h
                  | some p4 =>
                      simp only [h4] at h
                      cases h5 : expectInstr body p4 with
                      | none => simp [h5] at h
                      | some pr5 =>
                          rcases pr5 with ⟨ins5, p5⟩; simp only [h5] at h
                          split at h
                          · rename_i hm; cases h
                            have hm1 := MatchesAt_of_expectLocalGet h1
                            obtain ⟨sS1, hmS1, hpS1, st2, heS1, hs2, hlo2, hme2, hcd2, hef2⟩ :=
                              exec_i32SextFromBits (funcs := funcs) h32 hm1.2.1 ha (show (pushVal st (.i32 a.toUInt32)).stack = .i32 a.toUInt32 :: rest by simp [pushVal, hst]) h2
                            obtain ⟨sR, hmR, hpR, st3, heR, hs3, hlo3, hme3, hcd3, hef3⟩ :=
                              exec_localGet (funcs := funcs) (by rw [hlo2]; exact hrl) h3
                            obtain ⟨sS2, hmS2, hpS2, st4, heS2, hs4, hlo4, hme4, hcd4, hef4⟩ :=
                              exec_i32SextFromBits (funcs := funcs) h32 hmR.2.1 hb (by rw [hs3, hs2]) h4
                            have he14 := execSInstrs_append_next
                              (execSInstrs_append_next
                                (execSInstrs_append_next hgetL heS1 (by simp))
                                heR (by simp))
                              heS2 (by simp)
                            cases ins5 <;> simp [matchesI32BinOp] at hm
                            first
                            | (let st5 : ExecState := { st4 with stack := .i32 (if i32LtSVal (sextToU64 opTy a).toUInt32 (sextToU64 opTy b).toUInt32 then 1 else 0) :: rest, steps := st4.steps + 1 }
                               have he5 : execSInstrs funcs 2 st4 [.plain .i32LtS] = .next st5 := by
                                 rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execI32Bin]; rw [hs4]; rfl
                               refine ⟨[.localGet lLoc] ++ sS1 ++ sR ++ sS2 ++ [.i32LtS], (2 + 5 + 2 + 5) + 2,
                                 by simpa [List.append_assoc] using (((hm1.trans hmS1).trans hmR).trans hmS2).trans (MatchesAt_of_expectInstr h5),
                                 IsPlain_append (IsPlain_append (IsPlain_append (IsPlain_append (by simp [IsPlain]) hpS1) hpR) hpS2) (by simp [IsPlain]),
                                 st5, by simpa [List.map_append, List.append_assoc] using execSInstrs_append_next he14 he5 (by simp),
                                 ?_, (hlo4.trans hlo3).trans hlo2, (hme4.trans hme3).trans hme2, (hcd4.trans hcd3).trans hcd2, (hef4.trans hef3).trans hef2⟩
                               simp only [st5, encodeWasmVal, hres32, Bool.false_eq_true, ↓reduceIte, evalBinOpV2, ha, hb]
                               rw [signedLt_eq_i32LtS h32 ha hb]; cases i32LtSVal (sextToU64 opTy a).toUInt32 (sextToU64 opTy b).toUInt32 <;> rfl)
                            | (let st5 : ExecState := { st4 with stack := .i32 (if !i32LtSVal (sextToU64 opTy b).toUInt32 (sextToU64 opTy a).toUInt32 then 1 else 0) :: rest, steps := st4.steps + 1 }
                               have he5 : execSInstrs funcs 2 st4 [.plain .i32LeS] = .next st5 := by
                                 rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execI32Bin]; rw [hs4]; rfl
                               refine ⟨[.localGet lLoc] ++ sS1 ++ sR ++ sS2 ++ [.i32LeS], (2 + 5 + 2 + 5) + 2,
                                 by simpa [List.append_assoc] using (((hm1.trans hmS1).trans hmR).trans hmS2).trans (MatchesAt_of_expectInstr h5),
                                 IsPlain_append (IsPlain_append (IsPlain_append (IsPlain_append (by simp [IsPlain]) hpS1) hpR) hpS2) (by simp [IsPlain]),
                                 st5, by simpa [List.map_append, List.append_assoc] using execSInstrs_append_next he14 he5 (by simp),
                                 ?_, (hlo4.trans hlo3).trans hlo2, (hme4.trans hme3).trans hme2, (hcd4.trans hcd3).trans hcd2, (hef4.trans hef3).trans hef2⟩
                               simp only [st5, encodeWasmVal, hres32, Bool.false_eq_true, ↓reduceIte, evalBinOpV2, ha, hb]
                               rw [signedLt_eq_i32LtS h32 hb ha]; cases i32LtSVal (sextToU64 opTy b).toUInt32 (sextToU64 opTy a).toUInt32 <;> rfl)
                            | (let st5 : ExecState := { st4 with stack := .i32 (if i32LtSVal (sextToU64 opTy b).toUInt32 (sextToU64 opTy a).toUInt32 then 1 else 0) :: rest, steps := st4.steps + 1 }
                               have he5 : execSInstrs funcs 2 st4 [.plain .i32GtS] = .next st5 := by
                                 rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execI32Bin]; rw [hs4]; rfl
                               refine ⟨[.localGet lLoc] ++ sS1 ++ sR ++ sS2 ++ [.i32GtS], (2 + 5 + 2 + 5) + 2,
                                 by simpa [List.append_assoc] using (((hm1.trans hmS1).trans hmR).trans hmS2).trans (MatchesAt_of_expectInstr h5),
                                 IsPlain_append (IsPlain_append (IsPlain_append (IsPlain_append (by simp [IsPlain]) hpS1) hpR) hpS2) (by simp [IsPlain]),
                                 st5, by simpa [List.map_append, List.append_assoc] using execSInstrs_append_next he14 he5 (by simp),
                                 ?_, (hlo4.trans hlo3).trans hlo2, (hme4.trans hme3).trans hme2, (hcd4.trans hcd3).trans hcd2, (hef4.trans hef3).trans hef2⟩
                               simp only [st5, encodeWasmVal, hres32, Bool.false_eq_true, ↓reduceIte, evalBinOpV2, ha, hb]
                               rw [signedLt_eq_i32LtS h32 hb ha]; cases i32LtSVal (sextToU64 opTy b).toUInt32 (sextToU64 opTy a).toUInt32 <;> rfl)
                            | (let st5 : ExecState := { st4 with stack := .i32 (if !i32LtSVal (sextToU64 opTy a).toUInt32 (sextToU64 opTy b).toUInt32 then 1 else 0) :: rest, steps := st4.steps + 1 }
                               have he5 : execSInstrs funcs 2 st4 [.plain .i32GeS] = .next st5 := by
                                 rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execI32Bin]; rw [hs4]; rfl
                               refine ⟨[.localGet lLoc] ++ sS1 ++ sR ++ sS2 ++ [.i32GeS], (2 + 5 + 2 + 5) + 2,
                                 by simpa [List.append_assoc] using (((hm1.trans hmS1).trans hmR).trans hmS2).trans (MatchesAt_of_expectInstr h5),
                                 IsPlain_append (IsPlain_append (IsPlain_append (IsPlain_append (by simp [IsPlain]) hpS1) hpR) hpS2) (by simp [IsPlain]),
                                 st5, by simpa [List.map_append, List.append_assoc] using execSInstrs_append_next he14 he5 (by simp),
                                 ?_, (hlo4.trans hlo3).trans hlo2, (hme4.trans hme3).trans hme2, (hcd4.trans hcd3).trans hcd2, (hef4.trans hef3).trans hef2⟩
                               simp only [st5, encodeWasmVal, hres32, Bool.false_eq_true, ↓reduceIte, evalBinOpV2, ha, hb]
                               rw [signedLt_eq_i32LtS h32 ha hb]; cases i32LtSVal (sextToU64 opTy a).toUInt32 (sextToU64 opTy b).toUInt32 <;> rfl)
                          · cases h

private theorem exec_binary_ops {funcs : List FuncInstance} {body : List Instr}
    {pos np : Nat} {lLoc rLoc : UInt32} {op : BinOpV2} {opTy : IntTy}
    {a b : UInt64} {rest : List WasmVal} {st : ExecState}
    (ha : maskVal opTy a = a) (hb : maskVal opTy b = b)
    (hll : st.locals[lLoc.toNat]? = some (encodeWasmVal opTy a))
    (hrl : st.locals[rLoc.toNat]? = some (encodeWasmVal opTy b))
    (hst : st.stack = rest)
    (h : checkBinaryOps body pos lLoc rLoc op opTy = some np) :
    ∃ seg f, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ st', execSInstrs funcs f st (seg.map .plain) = .next st' ∧
        st'.stack = encodeWasmVal (op.resultTy opTy) (evalBinOpV2 op opTy a b) :: rest ∧
        st'.locals = st.locals ∧ st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧
        st'.effects = st.effects := by
  unfold checkBinaryOps at h
  by_cases h64 : opTy.is64 = true
  · simp only [h64, ↓reduceIte] at h
    cases h1 : expectLocalGet body pos lLoc with
    | none => simp [h1] at h
    | some p1 =>
        simp only [h1] at h
        cases h2 : expectLocalGet body p1 rLoc with
        | none => simp [h2] at h
        | some p2 =>
            simp only [h2] at h
            cases h3 : expectInstr body p2 with
            | none => simp [h3] at h
            | some pr3 =>
                rcases pr3 with ⟨ins, p3⟩; simp only [h3] at h
                by_cases hm : matchesI64BinOp ins op = true
                · simp only [hm, ↓reduceIte] at h; cases h
                  simp only [encodeWasmVal, h64, ↓reduceIte] at hll hrl
                  have he1 : execSInstrs funcs 2 st [.plain (.localGet lLoc)] = .next (pushVal st (.i64 a)) := by
                    rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp]; rw [hll]; rfl
                  have he2 : execSInstrs funcs 2 (pushVal st (.i64 a)) [.plain (.localGet rLoc)] =
                      .next (pushVal (pushVal st (.i64 a)) (.i64 b)) := by
                    rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, pushVal]; rw [hrl]; rfl
                  obtain ⟨st3, hp3, hs3, hlo3, hme3, hcd3, hef3⟩ :=
                    execPlainOp_i64_binop (st := pushVal (pushVal st (.i64 a)) (.i64 b)) (rest := rest) h64 (by dsimp only [pushVal]; rw [hst]) hm
                  have he3 : execSInstrs funcs 2 (pushVal (pushVal st (.i64 a)) (.i64 b)) [.plain ins] = .next st3 := by
                    rw [execSInstrs_plain_eq (by intro c hc; subst hc; cases op <;> simp [matchesI64BinOp] at hm), hp3]; rfl
                  have heAll := execSInstrs_append_next (execSInstrs_append_next he1 he2 (by simp)) he3 (by simp)
                  have hplIns : IsPlain ins := by cases op <;> cases ins <;> simp [matchesI64BinOp] at hm; all_goals trivial
                  refine ⟨[.localGet lLoc, .localGet rLoc, ins], _,
                    ((MatchesAt_of_expectLocalGet h1).trans (MatchesAt_of_expectLocalGet h2)).trans (MatchesAt_of_expectInstr h3),
                    fun i hi => by simp at hi; rcases hi with rfl | rfl | rfl; exact trivial; exact trivial; exact hplIns,
                    st3, by simpa [List.map_cons, List.map_nil] using heAll, hs3, hlo3, hme3, hcd3, hef3⟩
                · simp [hm] at h
  · have h32 : opTy.is64 = false := by cases h' : opTy.is64 <;> simp_all
    simp only [h32, Bool.false_eq_true, ↓reduceIte] at h
    simp only [encodeWasmVal, h32, Bool.false_eq_true, ↓reduceIte] at hll hrl
    by_cases hw32 : (opTy.bitWidth == 32) = true
    · simp only [hw32, ↓reduceIte] at h
      have hwEq : opTy.bitWidth = 32 := beq_iff_eq.mp hw32
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectLocalGet body p1 rLoc with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectInstr body p2 with
              | none => simp [h3] at h
              | some pr3 =>
                  rcases pr3 with ⟨ins, p3⟩; simp only [h3] at h
                  by_cases hm : matchesI32BinOp ins op = true
                  · simp only [hm, ↓reduceIte] at h; cases h
                    have he1 : execSInstrs funcs 2 st [.plain (.localGet lLoc)] = .next (pushVal st (.i32 a.toUInt32)) := by
                      rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp]; rw [hll]; rfl
                    have he2 : execSInstrs funcs 2 (pushVal st (.i32 a.toUInt32)) [.plain (.localGet rLoc)] =
                        .next (pushVal (pushVal st (.i32 a.toUInt32)) (.i32 b.toUInt32)) := by
                      rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, pushVal]; rw [hrl]; rfl
                    obtain ⟨st3, hp3, hs3, hlo3, hme3, hcd3, hef3⟩ :=
                      execPlainOp_i32_binop (st := pushVal (pushVal st (.i32 a.toUInt32)) (.i32 b.toUInt32)) (rest := rest) h32 hwEq ha hb (by dsimp only [pushVal]; rw [hst]) hm
                    have he3 : execSInstrs funcs 2 (pushVal (pushVal st (.i32 a.toUInt32)) (.i32 b.toUInt32)) [.plain ins] = .next st3 := by
                      rw [execSInstrs_plain_eq (by intro c hc; subst hc; cases op <;> simp [matchesI32BinOp] at hm), hp3]; rfl
                    have heAll := execSInstrs_append_next (execSInstrs_append_next he1 he2 (by simp)) he3 (by simp)
                    have hplIns : IsPlain ins := by cases op <;> cases ins <;> simp [matchesI32BinOp] at hm; all_goals trivial
                    refine ⟨[.localGet lLoc, .localGet rLoc, ins], _,
                      ((MatchesAt_of_expectLocalGet h1).trans (MatchesAt_of_expectLocalGet h2)).trans (MatchesAt_of_expectInstr h3),
                      fun i hi => by simp at hi; rcases hi with rfl | rfl | rfl; exact trivial; exact trivial; exact hplIns,
                      st3, by simpa [List.map_cons, List.map_nil] using heAll, hs3, hlo3, hme3, hcd3, hef3⟩
                  · simp [hm] at h
    · simp only [hw32, Bool.false_eq_true, ↓reduceIte] at h
      have hwn : opTy.bitWidth < 32 := by cases opTy <;> simp [IntTy.is64, IntTy.bitWidth] at h32 hw32 ⊢
      exact exec_narrow_binop h32 hwn ha hb hll hrl hst h


/-! ### `exec_cast_ops`, `exec_callArgsGet`, `exec_edgeSetsRev`, `exec_edgeTransfer`, `exec_entryParamMasks` -/

private theorem exec_cast_ops {funcs : List FuncInstance} {body : List Instr}
    {pos np : Nat} {sLoc : UInt32} {op : CastOp} {srcTy dstTy : IntTy}
    {v : UInt64} {rest : List WasmVal} {st : ExecState}
    (hv : maskVal srcTy v = v)
    (hloc : st.locals[sLoc.toNat]? = some (encodeWasmVal srcTy v))
    (hst : st.stack = rest)
    (h : checkCastOps body pos sLoc op srcTy dstTy = some np) :
    ∃ seg f, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ st', execSInstrs funcs f st (seg.map .plain) = .next st' ∧
        st'.stack = encodeWasmVal dstTy (evalCastV2 op srcTy dstTy v) :: rest ∧
        st'.locals = st.locals ∧ st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧
        st'.effects = st.effects := by
  unfold checkCastOps at h
  cases h1 : expectLocalGet body pos sLoc with
  | none => simp [h1] at h
  | some p1 =>
      simp only [h1] at h
      have hm1 := MatchesAt_of_expectLocalGet h1
      have hget : execSInstrs funcs 2 st [.plain (.localGet sLoc)] = .next (pushVal st (encodeWasmVal srcTy v)) := by
        rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp]; rw [hloc]; rfl
      cases op with
      | bitcast =>
          by_cases hbw : (srcTy.bitWidth != dstTy.bitWidth) = true
          · simp [hbw] at h
          · simp only [hbw, Bool.false_eq_true, ↓reduceIte] at h; cases h
            have hwEq : srcTy.bitWidth = dstTy.bitWidth := by simpa [bne_eq_false_iff_eq] using hbw
            have h64Eq : srcTy.is64 = dstTy.is64 := by
              cases srcTy <;> cases dstTy <;> simp [IntTy.bitWidth, IntTy.is64] at hwEq ⊢
            have hmaskEq : maskVal dstTy v = v := by
              apply u64_ext_lsb; intro i hi
              rw [maskVal_bit_lt dstTy v i hi, ← hwEq, ← maskVal_bit_lt srcTy v i hi, hv]
            refine ⟨[.localGet sLoc], 2, hm1, by simp [IsPlain], _, hget, ?_, rfl, rfl, rfl, rfl⟩
            simp [pushVal, hst, evalCastV2, hmaskEq, encodeWasmVal, h64Eq]
      | trunc =>
          by_cases hle : srcTy.bitWidth ≤ dstTy.bitWidth
          · simp [hle] at h
          · simp only [hle, ↓reduceIte] at h
            have hlt : dstTy.bitWidth < srcTy.bitWidth := by omega
            have hd32 : dstTy.is64 = false := by cases srcTy <;> cases dstTy <;> simp [IntTy.bitWidth, IntTy.is64] at hlt ⊢
            have hp2 : ∃ sW p2, MatchesAt body p1 p2 sW ∧ (∀ i ∈ sW, IsPlain i) ∧
                ∃ st2, execSInstrs funcs 2 (pushVal st (encodeWasmVal srcTy v)) (sW.map .plain) = .next st2 ∧
                  st2.stack = .i32 v.toUInt32 :: rest ∧ st2.locals = st.locals ∧
                  st2.mem = st.mem ∧ st2.ctrlDepth = st.ctrlDepth ∧ st2.effects = st.effects ∧
                  (if dstTy.bitWidth < 32 then expectI32Mask body p2 dstTy.mask.toUInt32 else some p2) = some np := by
              by_cases h64 : (srcTy.bitWidth == 64) = true
              · have hs64 : srcTy.is64 = true := by cases srcTy <;> simp [IntTy.bitWidth, IntTy.is64] at h64 ⊢
                simp only [h64, ↓reduceIte] at h
                cases h2 : expectInstr body p1 with
                | none => simp [h2] at h
                | some pr2 =>
                    rcases pr2 with ⟨ins2, p2⟩; simp only [h2] at h
                    cases ins2 <;> simp at h
                    refine ⟨[.i32WrapI64], p2, MatchesAt_of_expectInstr h2, by simp [IsPlain],
                      { st with stack := .i32 v.toUInt32 :: rest, peakStack := max st.peakStack (WasmVal.i64 v :: rest).length, steps := st.steps + 1 + 1 }, ?_, rfl, rfl, rfl, rfl, rfl, h⟩
                    change execSInstrs funcs 2 (pushVal st (encodeWasmVal srcTy v)) [.plain .i32WrapI64] = _
                    rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, pushVal]
                    rw [hst, show encodeWasmVal srcTy v = .i64 v by simp [encodeWasmVal, hs64]]; rfl
              · have hs32 : srcTy.is64 = false := by cases srcTy <;> simp [IntTy.bitWidth, IntTy.is64] at h64 ⊢
                simp only [h64, Bool.false_eq_true, ↓reduceIte] at h
                exact ⟨[], p1, MatchesAt.refl body p1 hm1.2.1, by simp,
                  pushVal st (encodeWasmVal srcTy v), by simp [execSInstrs],
                  by dsimp only [pushVal]; rw [hst]; simp [encodeWasmVal, hs32], rfl, rfl, rfl, rfl, h⟩
            obtain ⟨sW, p2, hmW, hpW, st2, heW, hs2, hlo2, hme2, hcd2, hef2, htail⟩ := hp2
            have h12 := execSInstrs_append_next hget heW (by simp)
            by_cases hdw : dstTy.bitWidth < 32
            · simp only [hdw, ↓reduceIte] at htail
              obtain ⟨sM, hmM, hpM, st3, heM, hs3, hlo3, hme3, hcd3, hef3⟩ :=
                exec_i32Mask (funcs := funcs) hs2 htail
              have h123 := execSInstrs_append_next h12 heM (by simp)
              refine ⟨[.localGet sLoc] ++ sW ++ sM, _, (hm1.trans hmW).trans hmM,
                IsPlain_append (IsPlain_append (by simp [IsPlain]) hpW) hpM,
                st3, by simpa [List.map_append, List.append_assoc] using h123, ?_,
                hlo3.trans hlo2, hme3.trans hme2, hcd3.trans hcd2, hef3.trans hef2⟩
              rw [hs3, toUInt32_mask_eq hd32 v]; simp [encodeWasmVal, hd32, evalCastV2]
            · simp only [hdw, ↓reduceIte] at htail; cases htail
              have hdEq32 : dstTy.bitWidth = 32 := by cases dstTy <;> simp [IntTy.is64, IntTy.bitWidth] at hd32 hdw ⊢
              have hmEq : (maskVal dstTy v).toUInt32 = v.toUInt32 := by
                apply u32_ext_lsb; intro i hi
                rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
                  maskVal_bit_lt dstTy v i (by omega), hdEq32, decide_eq_true hi, Bool.and_true,
                  UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
              refine ⟨[.localGet sLoc] ++ sW, _, hm1.trans hmW,
                IsPlain_append (by simp [IsPlain]) hpW,
                st2, by simpa [List.map_append] using h12, ?_, hlo2, hme2, hcd2, hef2⟩
              rw [hs2, ← hmEq]; simp [encodeWasmVal, hd32, evalCastV2]
      | zext =>
          by_cases hge : srcTy.bitWidth ≥ dstTy.bitWidth
          · simp [hge] at h
          · simp only [hge, ↓reduceIte] at h
            have hlt : srcTy.bitWidth < dstTy.bitWidth := by omega
            have hs32 : srcTy.is64 = false := by cases srcTy <;> cases dstTy <;> simp [IntTy.bitWidth, IntTy.is64] at hlt ⊢
            have hmaskZ : maskVal dstTy v = v := by
              apply u64_ext_lsb; intro i hi
              rw [maskVal_bit_lt dstTy v i hi]
              by_cases hsi : i < srcTy.bitWidth
              · simp [show i < dstTy.bitWidth by omega]
              · have := maskVal_bit_lt srcTy v i hi; rw [hv] at this; simp [hsi] at this; simp [this]
            by_cases hd64 : (dstTy.bitWidth == 64) = true
            · have hdst64 : dstTy.is64 = true := by cases dstTy <;> simp [IntTy.bitWidth, IntTy.is64] at hd64 ⊢
              simp only [hd64, ↓reduceIte] at h
              cases h2 : expectInstr body p1 with
              | none => simp [h2] at h
              | some pr2 =>
                  rcases pr2 with ⟨ins2, p2⟩; simp only [h2] at h
                  cases ins2 <;> simp at h; subst h
                  have he2 : execSInstrs funcs 2 (pushVal st (encodeWasmVal srcTy v)) [.plain .i64ExtendI32U] =
                      .next { st with stack := .i64 v.toUInt32.toUInt64 :: rest,
                                      peakStack := max st.peakStack (WasmVal.i32 v.toUInt32 :: rest).length,
                                      steps := st.steps + 1 + 1 } := by
                    rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, pushVal]
                    rw [hst, show encodeWasmVal srcTy v = .i32 v.toUInt32 by simp [encodeWasmVal, hs32]]; rfl
                  have h12 := execSInstrs_append_next hget he2 (by simp)
                  refine ⟨[.localGet sLoc, .i64ExtendI32U], _, hm1.trans (MatchesAt_of_expectInstr h2),
                    by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IsPlain],
                    _, h12, ?_, rfl, rfl, rfl, rfl⟩
                  simp [encodeWasmVal, hdst64, evalCastV2, hv, hmaskZ, toUInt32_toUInt64_of_masked32 hs32 hv]
            · have hdst32 : dstTy.is64 = false := by cases dstTy <;> simp [IntTy.bitWidth, IntTy.is64] at hd64 ⊢
              simp only [hd64, Bool.false_eq_true, ↓reduceIte] at h; cases h
              refine ⟨[.localGet sLoc], 2, hm1, by simp [IsPlain], _, hget, ?_, rfl, rfl, rfl, rfl⟩
              simp [pushVal, hst, encodeWasmVal, hs32, hdst32, evalCastV2, hv, hmaskZ]
      | sext =>
          by_cases hge : srcTy.bitWidth ≥ dstTy.bitWidth
          · simp [hge] at h
          · simp only [hge, ↓reduceIte] at h
            have hlt : srcTy.bitWidth < dstTy.bitWidth := by omega
            have hs32 : srcTy.is64 = false := by cases srcTy <;> cases dstTy <;> simp [IntTy.bitWidth, IntTy.is64] at hlt ⊢
            have hp2 : ∃ sS p2, MatchesAt body p1 p2 sS ∧ (∀ i ∈ sS, IsPlain i) ∧
                ∃ st2, execSInstrs funcs 5 (pushVal st (encodeWasmVal srcTy v)) (sS.map .plain) = .next st2 ∧
                  st2.stack = .i32 (sextToU64 srcTy v).toUInt32 :: rest ∧ st2.locals = st.locals ∧
                  st2.mem = st.mem ∧ st2.ctrlDepth = st.ctrlDepth ∧ st2.effects = st.effects ∧
                  (if dstTy.bitWidth == 64 then
                    match expectInstr body p2 with
                    | some (.i64ExtendI32S, np') => some np'
                    | _ => none
                   else if dstTy.bitWidth < 32 then expectI32Mask body p2 dstTy.mask.toUInt32
                   else some p2) = some np := by
              by_cases hsw : srcTy.bitWidth < 32
              · simp only [hsw, ↓reduceIte] at h
                cases h2 : expectI32SextFromBits body p1 srcTy.bitWidth with
                | none => simp [h2] at h
                | some p2 =>
                    simp only [h2] at h
                    obtain ⟨sS, hmS, hpS, st2, heS, hs2, hlo2, hme2, hcd2, hef2⟩ :=
                      exec_i32SextFromBits (funcs := funcs) hs32 hm1.2.1 hv
                        (show (pushVal st (encodeWasmVal srcTy v)).stack = .i32 v.toUInt32 :: rest by simp [pushVal, hst, encodeWasmVal, hs32]) h2
                    exact ⟨sS, p2, hmS, hpS, st2, heS, hs2, hlo2, hme2, hcd2, hef2, h⟩
              · simp only [hsw, ↓reduceIte] at h
                have hswEq : srcTy.bitWidth = 32 := by cases srcTy <;> simp [IntTy.is64, IntTy.bitWidth] at hs32 hsw ⊢
                have hsextId : (sextToU64 srcTy v).toUInt32 = v.toUInt32 := by
                  apply u32_ext_lsb; intro i hi
                  rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, UInt64.toBitVec_toUInt32,
                    BitVec.getLsbD_setWidth, sextToU64_bit srcTy v i (by omega)]
                  simp [hswEq, hi]
                exact ⟨[], p1, MatchesAt.refl body p1 hm1.2.1, by simp,
                  pushVal st (encodeWasmVal srcTy v), by simp [execSInstrs],
                  by simp [pushVal, hst, encodeWasmVal, hs32, hsextId], rfl, rfl, rfl, rfl, h⟩
            obtain ⟨sS, p2, hmS, hpS, st2, heS, hs2, hlo2, hme2, hcd2, hef2, htail⟩ := hp2
            have h12 := execSInstrs_append_next hget heS (by simp)
            by_cases hd64 : (dstTy.bitWidth == 64) = true
            · have hdst64 : dstTy.is64 = true := by cases dstTy <;> simp [IntTy.bitWidth, IntTy.is64] at hd64 ⊢
              simp only [hd64, ↓reduceIte] at htail
              cases h3 : expectInstr body p2 with
              | none => simp [h3] at htail
              | some pr3 =>
                  rcases pr3 with ⟨ins3, p3⟩; simp only [h3] at htail
                  cases ins3 <;> simp at htail; subst htail
                  have he3 : execSInstrs funcs 2 st2 [.plain .i64ExtendI32S] =
                      .next { st2 with stack := .i64 (sext64From32 (sextToU64 srcTy v).toUInt32.toUInt64) :: rest,
                                       steps := st2.steps + 1 } := by
                    rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp]; rw [hs2]; rfl
                  have h123 := execSInstrs_append_next h12 he3 (by simp)
                  have hmask64 : maskVal dstTy (sextToU64 srcTy v) = sextToU64 srcTy v := by
                    apply u64_ext_lsb; intro i hi
                    have hw64 : dstTy.bitWidth = 64 := by cases dstTy <;> simp [IntTy.bitWidth] at hd64 ⊢
                    rw [maskVal_bit_lt dstTy _ i hi]; simp [hw64, hi]
                  refine ⟨[.localGet sLoc] ++ sS ++ [.i64ExtendI32S], _,
                    (hm1.trans hmS).trans (MatchesAt_of_expectInstr h3),
                    IsPlain_append (IsPlain_append (by simp [IsPlain]) hpS) (by simp [IsPlain]),
                    { st2 with stack := .i64 (sext64From32 (sextToU64 srcTy v).toUInt32.toUInt64) :: rest,
                               steps := st2.steps + 1 },
                    by simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using h123,
                    ?_, hlo2, hme2, hcd2, hef2⟩
                  simp only [encodeWasmVal, hdst64, ↓reduceIte, evalCastV2, hmask64, sext64From32_toUInt32_eq hs32]
            · have hdst32 : dstTy.is64 = false := by cases dstTy <;> simp [IntTy.bitWidth, IntTy.is64] at hd64 ⊢
              simp only [hd64, Bool.false_eq_true, ↓reduceIte] at htail
              by_cases hdw : dstTy.bitWidth < 32
              · simp only [hdw, ↓reduceIte] at htail
                obtain ⟨sM, hmM, hpM, st3, heM, hs3, hlo3, hme3, hcd3, hef3⟩ :=
                  exec_i32Mask (funcs := funcs) hs2 htail
                have h123 := execSInstrs_append_next h12 heM (by simp)
                refine ⟨[.localGet sLoc] ++ sS ++ sM, _, (hm1.trans hmS).trans hmM,
                  IsPlain_append (IsPlain_append (by simp [IsPlain]) hpS) hpM,
                  st3, by simpa [List.map_append, List.append_assoc] using h123, ?_,
                  hlo3.trans hlo2, hme3.trans hme2, hcd3.trans hcd2, hef3.trans hef2⟩
                rw [hs3, toUInt32_mask_eq hdst32 (sextToU64 srcTy v)]
                simp [encodeWasmVal, hdst32, evalCastV2]
              · simp only [hdw, ↓reduceIte] at htail; cases htail
                have hdEq32 : dstTy.bitWidth = 32 := by cases dstTy <;> simp [IntTy.is64, IntTy.bitWidth] at hdst32 hdw ⊢
                have hmEq : (maskVal dstTy (sextToU64 srcTy v)).toUInt32 = (sextToU64 srcTy v).toUInt32 := by
                  apply u32_ext_lsb; intro i hi
                  rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
                    maskVal_bit_lt dstTy _ i (by omega), hdEq32, decide_eq_true hi, Bool.and_true,
                    UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
                refine ⟨[.localGet sLoc] ++ sS, _, hm1.trans hmS,
                  IsPlain_append (by simp [IsPlain]) hpS,
                  st2, by simpa [List.map_append] using h12, ?_, hlo2, hme2, hcd2, hef2⟩
                rw [hs2, ← hmEq]; simp [encodeWasmVal, hdst32, evalCastV2]

private theorem exec_callArgsGet {funcs : List FuncInstance} {f : FunctionV2} {fp : WasmV2FuncPlan}
    {defB : List Bool} {hold : List UInt32} {env : List UInt64} {body : List Instr}
    {pos np : Nat} {args : List Nat} {ai : Nat} {st : ExecState}
    (hnoVal : f.valueTypes.length < noVal.toNat)
    (hpos : pos ≤ body.length)
    (hlm : LocalsMatch f fp defB hold env st.locals)
    (hvals : ∀ (k a : Nat), ai ≤ k → args[k]? = some a →
      ∃ ty v, f.valueTypes[a]? = some ty ∧ env[a]? = some v ∧ maskVal ty v = v)
    (h : checkCallArgsGet body pos fp hold args ai = some np) :
    ∃ seg fuel, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ vals st',
        gatherArgs env (args.drop ai) = .ok vals ∧
        (∀ k a v, args[ai + k]? = some a → vals[k]? = some v →
          ∃ ty, f.valueTypes[a]? = some ty ∧ maskVal ty v = v) ∧
        execSInstrs funcs fuel st (seg.map .plain) = .next st' ∧
        st'.stack = (List.zipWith (fun a v =>
            match f.valueTypes[a]? with
            | some ty => encodeWasmVal ty v
            | none => .i32 0) (args.drop ai) vals).reverse ++ st.stack ∧
        st'.locals = st.locals ∧ st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧
        st'.effects = st.effects := by
  cases ha : args[ai]? with
  | none =>
      rw [checkCallArgsGet_step_none ha] at h; cases h
      have hge : args.length ≤ ai := List.getElem?_eq_none_iff.mp ha
      refine ⟨[], 1, MatchesAt.refl body pos hpos, by simp, [], st, ?_, ?_,
        by simp [execSInstrs], by simp [List.drop_eq_nil_of_le hge], rfl, rfl, rfl, rfl⟩
      · simp [List.drop_eq_nil_of_le hge, gatherArgs]
      · intro k a v hak _; have := (List.getElem?_eq_some_iff.mp hak).1; omega
  | some a =>
      rw [checkCallArgsGet_step_some ha] at h
      cases hch : checkHolding hold fp a with
      | none => simp [hch] at h
      | some aLoc =>
          simp only [hch] at h
          cases hget : expectLocalGet body pos aLoc with
          | none => simp [hget] at h
          | some p1 =>
              simp only [hget] at h
              obtain ⟨ty, v, hty, henv, hmask⟩ := hvals ai a (Nat.le_refl _) ha
              obtain ⟨v', henv', _, haLoc⟩ := LocalsMatch_lookup hnoVal hlm hch hty
              rw [henv] at henv'; cases henv'
              obtain ⟨s1, hm1, hp1, st1, he1, hs1, hlo1, hme1, hcd1, hef1⟩ :=
                exec_localGet (funcs := funcs) haLoc hget
              have hlm1 : LocalsMatch f fp defB hold env st1.locals := by rw [hlo1]; exact hlm
              obtain ⟨s2, f2, hm2, hp2, vals2, st2, hg2, hv2, he2, hs2, hlo2, hme2, hcd2, hef2⟩ :=
                exec_callArgsGet hnoVal hm1.2.1 hlm1 (fun k a' hk ha' => hvals k a' (by omega) ha') h
              have hdrop : args.drop ai = a :: args.drop (ai + 1) := by
                have ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp ha
                rw [List.drop_eq_getElem_cons hlt]; simp [List.getElem?_eq_getElem hlt] at ha; simp [ha]
              refine ⟨s1 ++ s2, 2 + f2, hm1.trans hm2, IsPlain_append hp1 hp2, v :: vals2, st2,
                ?_, ?_, by simpa [List.map_append] using execSInstrs_append_next he1 he2 (by simp), ?_,
                hlo2.trans hlo1, hme2.trans hme1, hcd2.trans hcd1, hef2.trans hef1⟩
              · rw [hdrop]; simp [gatherArgs, henv, hg2]
              · intro k a' v' hak hvk
                cases k with
                | zero =>
                    simp only [Nat.add_zero] at hak; rw [ha] at hak; cases hak; simp at hvk; cases hvk
                    exact ⟨ty, hty, hmask⟩
                | succ k' =>
                    exact hv2 k' a' v' (by rw [show ai + 1 + k' = ai + (k' + 1) by omega]; exact hak) (by simpa using hvk)
              · rw [hs2, hs1, hdrop]; simp [hty, List.append_assoc]
termination_by args.length - ai
decreasing_by
  have := (List.getElem?_eq_some_iff.mp ha).1; omega


/-! ### `bindParams` / `gatherArgs` Specs and `exec_entryParamMasks` -/

private theorem bindParams_go_spec {vts : List IntTy} {params : List Nat} {vals env out : List UInt64}
    (h : bindParams.go vts params vals env = .ok out) :
    out.length = env.length ∧
    params.length = vals.length ∧
    (∀ p, p ∉ params → out[p]? = env[p]?) ∧
    (params.Nodup → ∀ (k p : Nat) (v : UInt64) (ty : IntTy),
      params[k]? = some p → vals[k]? = some v → vts[p]? = some ty →
      out[p]? = some (maskVal ty v)) := by
  induction params generalizing vals env with
  | nil =>
      cases vals with
      | cons _ _ => simp [bindParams.go] at h
      | nil =>
          simp only [bindParams.go] at h; cases h
          exact ⟨rfl, rfl, fun _ _ => rfl, fun _ k _ _ _ hk => by simp at hk⟩
  | cons p ps ih =>
      cases vals with
      | nil => simp [bindParams.go] at h
      | cons v vs =>
          simp only [bindParams.go] at h
          by_cases hlt : p < env.length
          · simp only [hlt, ↓reduceIte] at h
            cases hty : vts[p]? with
            | none => simp [hty] at h
            | some ty =>
                simp only [hty] at h
                obtain ⟨hl, hlen, hkeep, hset⟩ := ih h
                refine ⟨by rw [hl, List.length_set], congrArg (· + 1) hlen, ?_, ?_⟩
                · intro q hq
                  have hne : q ≠ p := fun hc => hq (by simp [hc])
                  have hnot : q ∉ ps := fun hm => hq (List.mem_cons_of_mem _ hm)
                  rw [hkeep q hnot, List.getElem?_set_ne (Ne.symm hne)]
                · intro hnd k q v' ty' hk hv' hty'
                  rw [List.nodup_cons] at hnd
                  cases k with
                  | zero =>
                      simp at hk hv'; subst hk; subst hv'; rw [hty] at hty'; cases hty'
                      rw [hkeep p hnd.1, List.getElem?_set_self hlt]
                  | succ k' =>
                      exact hset hnd.2 k' q v' ty' (by simpa using hk) (by simpa using hv') hty'
          · simp [hlt] at h

private theorem bindParams_spec {numVals : Nat} {vts : List IntTy} {params : List Nat}
    {vals out : List UInt64} (h : bindParams numVals vts params vals = .ok out) :
    out.length = numVals ∧
    params.length = vals.length ∧
    (params.Nodup → ∀ (k p : Nat) (v : UInt64) (ty : IntTy),
      params[k]? = some p → vals[k]? = some v → vts[p]? = some ty →
      out[p]? = some (maskVal ty v)) := by
  unfold bindParams at h
  by_cases hne : (params.length != vals.length) = true
  · simp [hne] at h
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hl, hlen, _, hset⟩ := bindParams_go_spec h
    exact ⟨by simpa using hl, hlen, hset⟩

private theorem params_nodup_of_distinct_valLocs {fp : WasmV2FuncPlan} {params : List Nat}
    (h : ∀ (i j pi pj : Nat) (li lj : UInt32),
      i < j → j < params.length → params[i]? = some pi → params[j]? = some pj →
      valLoc fp pi = some li → valLoc fp pj = some lj → li ≠ lj)
    (hvl : ∀ p ∈ params, ∃ loc, valLoc fp p = some loc) :
    params.Nodup := by
  induction params with
  | nil => simp
  | cons p ps ih =>
      rw [List.nodup_cons]
      refine ⟨?_, ih (fun i j pi pj li lj hij hj hi hj' hli hlj =>
          h (i + 1) (j + 1) pi pj li lj (by omega) (by simpa using hj) (by simpa using hi)
            (by simpa using hj') hli hlj) (fun q hq => hvl q (List.mem_cons_of_mem _ hq))⟩
      intro hmem
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      obtain ⟨loc, hloc⟩ := hvl p (by simp)
      have := h 0 (j + 1) p ps[j] loc loc (by omega) (by simp; omega) (by simp)
        (by simp [List.getElem?_eq_getElem hj]) hloc (by rw [hjeq]; exact hloc)
      exact this rfl

private theorem gatherArgs_eq_zipWith {env : List UInt64} {args : List Nat} {vals : List UInt64}
    (h : gatherArgs env args = .ok vals) :
    vals.length = args.length ∧
    ∀ (k a : Nat) (v : UInt64), args[k]? = some a → vals[k]? = some v → env[a]? = some v := by
  induction args generalizing vals with
  | nil => simp [gatherArgs] at h; subst h; exact ⟨rfl, fun _ _ _ ha => by simp at ha⟩
  | cons a rest ih =>
      simp only [gatherArgs] at h
      cases hea : env[a]? with
      | none => simp [hea] at h
      | some v =>
          simp only [hea] at h
          cases hg : gatherArgs env rest with
          | error e => simp [hg] at h
          | ok vs =>
              simp only [hg] at h; cases h
              obtain ⟨hl, hget⟩ := ih hg
              refine ⟨congrArg (· + 1) hl, ?_⟩
              intro k a' v' ha hv
              cases k with
              | zero => simp at ha hv; subst ha; subst hv; exact hea
              | succ k' => exact hget k' a' v' (by simpa [List.getElem?_cons_succ] using ha) (by simpa [List.getElem?_cons_succ] using hv)

private theorem exec_entryParamMasks {funcs : List FuncInstance} {f : FunctionV2}
    {b0 : BlockV2} {body : List Instr} {pos np : Nat}
    {k : Nat} {args : List UInt64} {st : ExecState}
    (hpos : pos ≤ body.length)
    (hb0 : f.blocks[0]? = some b0)
    (hb0Len : b0.params.length = f.paramCount)
    (hargsLen : args.length = f.paramCount)
    (hvalLen : k ≤ f.paramCount)
    (hkLt : f.paramCount ≤ 2 ^ 32)
    (hlocs : ∀ i, i < f.paramCount →
      ∃ pid ty, b0.params[i]? = some pid ∧ f.valueTypes[pid]? = some ty ∧
        ∃ av, args[i]? = some av ∧
          st.locals[i]? = some (if i < k then encodeWasmVal ty (maskVal ty av) else encodeWasmVal ty av))
    (hst : st.stack = [])
    (h : checkEntryParamMasksAt f body pos k f.paramCount = some np) :
    ∃ seg fuel, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ st', execSInstrs funcs fuel st (seg.map .plain) = .next st' ∧
        st'.stack = [] ∧ st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧
        st'.effects = st.effects ∧ st'.locals.length = st.locals.length ∧
        (∀ i, i < f.paramCount →
          ∃ pid ty av, b0.params[i]? = some pid ∧ f.valueTypes[pid]? = some ty ∧
            args[i]? = some av ∧ st'.locals[i]? = some (encodeWasmVal ty (maskVal ty av))) ∧
        (∀ i, f.paramCount ≤ i → st'.locals[i]? = st.locals[i]?) := by
  by_cases hge : k ≥ f.paramCount
  · rw [checkEntryParamMasksAt_unfold] at h; simp only [hge, ↓reduceIte] at h; cases h
    refine ⟨[], 1, MatchesAt.refl body pos hpos, by simp, st, by simp [execSInstrs],
      hst, rfl, rfl, rfl, rfl, ?_, fun _ _ => rfl⟩
    intro i hi
    obtain ⟨pid, ty, hp, hty, av, hav, hloc⟩ := hlocs i hi
    refine ⟨pid, ty, av, hp, hty, hav, ?_⟩
    simpa [show i < k by omega] using hloc
  · have hlt : k < f.paramCount := by omega
    rw [checkEntryParamMasksAt_unfold] at h
    simp only [hge, ↓reduceIte, hb0] at h
    obtain ⟨pid, pTy, hp, hty, av, hav, hloc⟩ := hlocs k hlt
    simp only [hp, hty] at h
    have hk32 : k < 2 ^ 32 := by omega
    have hkNat : (UInt32.ofNat k).toNat = k := Nat.mod_eq_of_lt hk32
    have hlocK : st.locals[k]? = some (encodeWasmVal pTy av) := by
      simpa [Nat.lt_irrefl] using hloc
    by_cases hnarrow : (!pTy.is64 && pTy.bitWidth < 32) = true
    · simp only [hnarrow, ↓reduceIte] at h
      have h32 : pTy.is64 = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnarrow; exact hnarrow.1
      cases h1 : expectLocalGet body pos (UInt32.ofNat k) with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectI32Mask body p1 pTy.mask.toUInt32 with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectLocalSet body p2 (UInt32.ofNat k) with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  obtain ⟨s1, hm1, hp1, st1, he1, hs1, hlo1, hme1, hcd1, hef1⟩ :=
                    exec_localGet (funcs := funcs) (by rw [hkNat]; exact hlocK) h1
                  have hs1' : st1.stack = .i32 av.toUInt32 :: [] := by
                    rw [hs1, hst]; simp [encodeWasmVal, h32]
                  obtain ⟨s2, hm2, hp2, st2, he2, hs2, hlo2, hme2, hcd2, hef2⟩ :=
                    exec_i32Mask (funcs := funcs) hs1' h2
                  have hcur2 : st2.locals[(UInt32.ofNat k).toNat]? = some (encodeWasmVal pTy av) := by
                    rw [hlo2, hlo1, hkNat]; exact hlocK
                  obtain ⟨s3, hm3, hp3, st3, he3, hs3, hlo3, hme3, hcd3, hef3⟩ :=
                    exec_localSet (funcs := funcs) hs2 hcur2
                      (by simp [encodeWasmVal, h32, WasmVal.ty]) h3
                  have hlen3 : st3.locals.length = st.locals.length := by
                    rw [hlo3, List.length_set, hlo2, hlo1]
                  have hlocs3 : ∀ i, i < f.paramCount →
                      ∃ pid' ty', b0.params[i]? = some pid' ∧ f.valueTypes[pid']? = some ty' ∧
                        ∃ av', args[i]? = some av' ∧
                          st3.locals[i]? = some (if i < k + 1 then encodeWasmVal ty' (maskVal ty' av') else encodeWasmVal ty' av') := by
                    intro i hi
                    by_cases heq : i = k
                    · subst heq
                      refine ⟨pid, pTy, hp, hty, av, hav, ?_⟩
                      have hkLtLen : i < st.locals.length := (List.getElem?_eq_some_iff.mp hlocK).1
                      rw [hlo3, hlo2, hlo1, hkNat, List.getElem?_set_self hkLtLen,
                        toUInt32_mask_eq h32 av]
                      simp [encodeWasmVal, h32]
                    · obtain ⟨pid', ty', hp', hty', av', hav', hloc'⟩ := hlocs i hi
                      refine ⟨pid', ty', hp', hty', av', hav', ?_⟩
                      rw [hlo3, hlo2, hlo1, hkNat, List.getElem?_set_ne (Ne.symm heq), hloc']
                      have hiff : (i < k + 1) ↔ (i < k) := by omega
                      simp [hiff]
                  obtain ⟨sRest, fRest, hmRest, hpRest, st', heRest, hs', hme', hcd', hef', hlen', hdone, hkeep⟩ :=
                    exec_entryParamMasks hm3.2.1 hb0 hb0Len hargsLen (by omega) hkLt hlocs3 hs3 h
                  have he123 := execSInstrs_append_next (execSInstrs_append_next he1 he2 (by simp)) he3 (by simp)
                  refine ⟨(s1 ++ s2 ++ s3) ++ sRest, _, ((hm1.trans hm2).trans hm3).trans hmRest,
                    IsPlain_append (IsPlain_append (IsPlain_append hp1 hp2) hp3) hpRest,
                    st', by simpa [List.map_append, List.append_assoc] using execSInstrs_append_next he123 heRest (by simp),
                    hs', ((hme'.trans hme3).trans hme2).trans hme1,
                    ((hcd'.trans hcd3).trans hcd2).trans hcd1,
                    ((hef'.trans hef3).trans hef2).trans hef1,
                    hlen'.trans hlen3, hdone, ?_⟩
                  intro i hi
                  rw [hkeep i hi, hlo3, hlo2, hlo1, hkNat, List.getElem?_set_ne (by omega)]
    · simp only [hnarrow, Bool.false_eq_true, ↓reduceIte] at h
      have hEncEq : encodeWasmVal pTy (maskVal pTy av) = encodeWasmVal pTy av := by
        cases pTy <;> simp [IntTy.is64, IntTy.bitWidth] at hnarrow
        all_goals simp only [encodeWasmVal, IntTy.is64, ↓reduceIte, Bool.false_eq_true]
        all_goals first
          | (congr 1; apply u32_ext_lsb; intro i hi;
             rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, UInt64.toBitVec_toUInt32,
               BitVec.getLsbD_setWidth, maskVal_bit_lt _ av i (by omega)]; simp [IntTy.bitWidth, hi])
          | (congr 1; apply u64_ext_lsb; intro i hi;
             rw [maskVal_bit_lt _ av i hi]; simp [IntTy.bitWidth, hi])
      have hlocsNext : ∀ i, i < f.paramCount →
          ∃ pid' ty', b0.params[i]? = some pid' ∧ f.valueTypes[pid']? = some ty' ∧
            ∃ av', args[i]? = some av' ∧
              st.locals[i]? = some (if i < k + 1 then encodeWasmVal ty' (maskVal ty' av') else encodeWasmVal ty' av') := by
        intro i hi
        by_cases heq : i = k
        · subst heq; exact ⟨pid, pTy, hp, hty, av, hav, by simpa [hEncEq] using hlocK⟩
        · obtain ⟨pid', ty', hp', hty', av', hav', hloc'⟩ := hlocs i hi
          refine ⟨pid', ty', hp', hty', av', hav', ?_⟩
          have hiff : (i < k + 1) ↔ (i < k) := by omega
          simpa [hiff] using hloc'
      exact exec_entryParamMasks hpos hb0 hb0Len hargsLen (by omega) hkLt hlocsNext hst h


/-! ### `exec_edgeSetsRev`, `exec_edgeTransfer`, `exec_entryParamMasks` -/

private theorem exec_edgeSetsRev {funcs : List FuncInstance} {f : FunctionV2} {fp : WasmV2FuncPlan}
    {body : List Instr} {pos np : Nat} {params : List Nat} {vals : List UInt64}
    {rem : Nat} {stackRest : List WasmVal} {st : ExecState}
    (_hnoVal : f.valueTypes.length < noVal.toNat)
    (hpcLt : fp.pcLocal.toNat < st.locals.length)
    (hpos : pos ≤ body.length)
    (hdistinct : ∀ (i j : Nat) (pi pj : Nat) (li lj : UInt32),
      i < j → j < params.length → params[i]? = some pi → params[j]? = some pj →
      valLoc fp pi = some li → valLoc fp pj = some lj → li ≠ lj)
    (hptys : ∀ (k p : Nat), k < rem → params[k]? = some p →
      ∃ ty loc, f.valueTypes[p]? = some ty ∧ fp.valLocals[p]? = some loc ∧
        loc.toNat < fp.pcLocal.toNat ∧ ∃ cur, st.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty)
    (hvalsLen : vals.length = rem)
    (hvalsMask : ∀ (k p : Nat) (v : UInt64), k < rem → params[k]? = some p → vals[k]? = some v →
      ∃ ty, f.valueTypes[p]? = some ty ∧ maskVal ty v = v)
    (hremLe : rem ≤ params.length)
    (hs : st.stack = (List.zipWith (fun p v =>
        match f.valueTypes[p]? with
        | some ty => encodeWasmVal ty v
        | none => .i32 0) (params.take rem) vals).reverse ++ stackRest)
    (h : checkEdgeSetsRev body pos fp params rem = some np) :
    ∃ seg fuel, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ st', execSInstrs funcs fuel st (seg.map .plain) = .next st' ∧
        st'.stack = stackRest ∧
        st'.locals.length = st.locals.length ∧
        st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧ st'.effects = st.effects ∧
        (∀ (k p : Nat) (ty : IntTy) (v : UInt64) (loc : UInt32),
          k < rem → params[k]? = some p → f.valueTypes[p]? = some ty → vals[k]? = some v →
          fp.valLocals[p]? = some loc → st'.locals[loc.toNat]? = some (encodeWasmVal ty v)) ∧
        (∀ (loc : Nat), (∀ k p l, k < rem → params[k]? = some p → fp.valLocals[p]? = some l → l.toNat ≠ loc) →
          st'.locals[loc]? = st.locals[loc]?) := by
  induction rem generalizing pos vals st with
  | zero =>
      simp [checkEdgeSetsRev] at h; subst h
      have hv : vals = [] := List.eq_nil_of_length_eq_zero hvalsLen
      subst hv
      refine ⟨[], 1, MatchesAt.refl body pos hpos, by simp, st, by simp [execSInstrs],
        by simpa using hs, rfl, rfl, rfl, rfl, fun k _ _ _ _ hk => by omega, fun _ _ => rfl⟩
  | succ idx ih =>
      simp only [checkEdgeSetsRev] at h
      cases hp : params[idx]? with
      | none => simp [hp] at h
      | some p =>
          simp only [hp] at h
          cases hvl : valLoc fp p with
          | none => simp [hvl] at h
          | some pLoc =>
              simp only [hvl] at h
              cases hset : expectLocalSet body pos pLoc with
              | none => simp [hset] at h
              | some p1 =>
                  simp only [hset] at h
                  have hsplit : ∃ pref last, vals = pref ++ [last] ∧ pref.length = idx := by
                    cases hrev : vals.reverse with
                    | nil => have := congrArg List.length hrev; simp [hvalsLen] at this
                    | cons last revPref =>
                        have hveq : vals = revPref.reverse ++ [last] := by
                          have := congrArg List.reverse hrev; simpa using this
                        refine ⟨revPref.reverse, last, hveq, ?_⟩
                        have hl := congrArg List.length hveq
                        rw [List.length_append, List.length_singleton, hvalsLen] at hl; omega
                  obtain ⟨pref, last, hvalsEq, hprefLen⟩ := hsplit
                  have hlastGet : vals[idx]? = some last := by
                    rw [hvalsEq, List.getElem?_append_right (by omega), hprefLen]; simp
                  obtain ⟨ty, pLoc', hty, hvl', hpLocLt, cur, hcur, hcurTy⟩ := hptys idx p (by omega) hp
                  unfold valLoc at hvl; rw [hvl] at hvl'; cases hvl'
                  have htake : params.take (idx + 1) = params.take idx ++ [p] := by
                    have hlt : idx < params.length := by omega
                    rw [List.take_succ_eq_append_getElem hlt]
                    simp [List.getElem?_eq_getElem hlt] at hp; simp [hp]
                  have hstackEq : st.stack = encodeWasmVal ty last ::
                      ((List.zipWith (fun q v =>
                        match f.valueTypes[q]? with
                        | some ty' => encodeWasmVal ty' v
                        | none => .i32 0) (params.take idx) pref).reverse ++ stackRest) := by
                    rw [hs, htake, hvalsEq, List.zipWith_append (by simp [List.length_take, hprefLen]; omega)]
                    simp [hty]
                  have heTy : (encodeWasmVal ty last).ty = cur.ty := by
                    rw [hcurTy]; cases ty <;> rfl
                  obtain ⟨s1, hm1, hp1, st1, he1, hs1, hlo1, hme1, hcd1, hef1⟩ :=
                    exec_localSet (funcs := funcs) hstackEq hcur heTy hset
                  have hlocLen1 : st1.locals.length = st.locals.length := by rw [hlo1, List.length_set]
                  have hneIdx : ∀ (k q : Nat) (ql : UInt32), k < idx → params[k]? = some q →
                      fp.valLocals[q]? = some ql → ql.toNat ≠ pLoc.toNat := by
                    intro k q ql hk hq hql heq
                    have hne := hdistinct k idx q p ql pLoc hk (by omega) hq hp hql hvl
                    exact hne (u32_eq_of_toNat heq)
                  have hptys' : ∀ (k q : Nat), k < idx → params[k]? = some q →
                      ∃ ty' loc', f.valueTypes[q]? = some ty' ∧ fp.valLocals[q]? = some loc' ∧
                        loc'.toNat < fp.pcLocal.toNat ∧ ∃ cur', st1.locals[loc'.toNat]? = some cur' ∧ cur'.ty = wasmValType ty' := by
                    intro k q hk hq
                    obtain ⟨ty', loc', hty', hql', hlt', cur', hcur', hcurTy'⟩ := hptys k q (by omega) hq
                    refine ⟨ty', loc', hty', hql', hlt', cur', ?_, hcurTy'⟩
                    rw [hlo1, List.getElem?_set_ne (Ne.symm (hneIdx k q loc' hk hq hql'))]; exact hcur'
                  have hvalsMask' : ∀ (k q : Nat) (v : UInt64), k < idx → params[k]? = some q → pref[k]? = some v →
                      ∃ ty', f.valueTypes[q]? = some ty' ∧ maskVal ty' v = v := by
                    intro k q v hk hq hv
                    exact hvalsMask k q v (by omega) hq (by rw [hvalsEq, List.getElem?_append_left (by omega)]; exact hv)
                  obtain ⟨s2, f2, hm2, hp2, st2, he2, hs2, hlen2, hme2, hcd2, hef2, hset2, hkeep2⟩ :=
                    ih (by omega) hm1.2.1 hptys' hprefLen hvalsMask' (by omega) hs1 h
                  refine ⟨s1 ++ s2, 2 + f2, hm1.trans hm2, IsPlain_append hp1 hp2, st2,
                    by simpa [List.map_append] using execSInstrs_append_next he1 he2 (by simp), hs2, hlen2.trans hlocLen1,
                    hme2.trans hme1, hcd2.trans hcd1, hef2.trans hef1, ?_, ?_⟩
                  · intro k q ty' v' loc' hk hq hty' hv' hql'
                    by_cases heq : k = idx
                    · subst heq; rw [hp] at hq; cases hq; rw [hty] at hty'; cases hty'
                      rw [hlastGet] at hv'; cases hv'; rw [hvl] at hql'; cases hql'
                      rw [hkeep2 pLoc.toNat (fun k' q' l' hk' hq' hl' => hneIdx k' q' l' hk' hq' hl'),
                        hlo1, List.getElem?_set_self (by omega)]
                    · exact hset2 k q ty' v' loc' (by omega) hq hty'
                        (by rw [hvalsEq, List.getElem?_append_left (by omega)] at hv'; exact hv') hql'
                  · intro loc hnot
                    rw [hkeep2 loc (fun k q l hk hq hl => hnot k q l (by omega) hq hl),
                      hlo1, List.getElem?_set_ne (hnot idx p pLoc (by omega) hp hvl)]



private theorem popArgs_append_acc (ys acc rest : List WasmVal) :
    popArgs ys.length (ys ++ rest) acc = some (ys.reverse ++ acc, rest) := by
  induction ys generalizing acc with
  | nil => simp [popArgs]
  | cons y ys ih => simp [popArgs, ih, List.reverse_cons, List.append_assoc]

private theorem popArgs_reverse_append (xs rest : List WasmVal) :
    popArgs xs.length (xs.reverse ++ rest) [] = some (xs, rest) := by
  simpa using popArgs_append_acc xs.reverse [] rest

private theorem maskVal_eq_of_le_bitWidth {wTy dstTy : IntTy} {v : UInt64}
    (hmask : maskVal wTy v = v) (hle : wTy.bitWidth ≤ dstTy.bitWidth) :
    maskVal dstTy v = v := by
  apply u64_ext_lsb; intro i hi
  rw [maskVal_bit_lt dstTy v i hi]
  by_cases hw : i < wTy.bitWidth
  · simp [show i < dstTy.bitWidth by omega]
  · have := maskVal_bit_lt wTy v i hi; rw [hmask] at this; simp [hw] at this; simp [this]


private theorem memLoadLE_go_lt {mem : List UInt8} {a n i : Nat} {acc : UInt64}
    (hn : n ≤ 8) (hiLe : i ≤ n) (hacc : acc.toNat < 2 ^ (i * 8)) :
    (memLoadLE.go mem n a i acc).toNat < 2 ^ (n * 8) := by
  unfold memLoadLE.go
  by_cases hi : i < n
  · simp only [hi, ↓reduceIte]
    apply memLoadLE_go_lt hn (by omega)
    have hbyte : (mem.getD (a + i) 0).toUInt64.toNat < 256 := by
      rw [UInt8.toNat_toUInt64]; exact (mem.getD (a + i) 0).toBitVec.isLt
    have hshLt : i * 8 < 64 := by omega
    have hsh : ((mem.getD (a + i) 0).toUInt64 <<< UInt64.ofNat (i * 8)).toNat < 2 ^ ((i + 1) * 8) := by
      rw [UInt64.toNat_shiftLeft, show (UInt64.ofNat (i * 8)).toNat % 64 = i * 8 by
        rw [show (UInt64.ofNat (i * 8)).toNat = i * 8 from Nat.mod_eq_of_lt (by omega : i * 8 < 2 ^ 64),
          Nat.mod_eq_of_lt hshLt]]
      rw [Nat.shiftLeft_eq]
      have hmul : (mem.getD (a + i) 0).toUInt64.toNat * 2 ^ (i * 8) < 2 ^ ((i + 1) * 8) := by
        rw [show (i + 1) * 8 = 8 + i * 8 by omega, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right hbyte (Nat.two_pow_pos _)
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hmul
    rw [UInt64.toNat_or]
    exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by omega) (by omega))) hsh
  · simp only [hi, ↓reduceIte]
    exact Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by omega) (by omega))
termination_by n - i

private theorem memLoadLE_ok_mask {mem : List UInt8} {addr : UInt32} {width : MemWidth} {raw : UInt64}
    (hok : memLoadLE mem addr width = .ok raw) :
    maskVal width.asIntTy raw = raw := by
  unfold memLoadLE at hok; dsimp only at hok
  split at hok; · cases hok
  split at hok; · cases hok
  cases hok
  have hlt : (memLoadLE.go mem width.bytes addr.toNat 0 0).toNat < 2 ^ (width.bytes * 8) :=
    memLoadLE_go_lt (by cases width <;> decide) (Nat.zero_le _) (by decide)
  have hbw : width.asIntTy.bitWidth = width.bytes * 8 := by
    cases width <;> rfl
  apply u64_ext_lsb; intro i hi
  rw [maskVal_bit_lt width.asIntTy _ i hi]
  by_cases hw : i < width.asIntTy.bitWidth
  · rw [decide_eq_true hw, Bool.and_true]
  · rw [decide_eq_false hw, Bool.and_false]
    rw [hbw] at hw
    symm
    have : (memLoadLE.go mem width.bytes addr.toNat 0 0).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.testBit_lt_two_pow this

private theorem maskVal_64_id {ty : IntTy} (h64 : ty.is64 = true) (x : UInt64) :
    maskVal ty x = x := by
  apply u64_ext_lsb; intro i hi
  have hw64 : ty.bitWidth = 64 := by cases ty <;> simp [IntTy.is64, IntTy.bitWidth] at h64 ⊢
  rw [maskVal_bit_lt ty x i hi]; simp [hw64, hi]

private theorem maskVal_32_toUInt32_eq {ty : IntTy} (h32 : ty.is64 = false) (v : UInt64) :
    (maskVal ty v).toUInt32 = v.toUInt32 &&& ty.mask.toUInt32 :=
  (toUInt32_mask_eq h32 v).symm

private theorem sextToU64_dword (raw : UInt64) : sextToU64 MemWidth.dword.asIntTy raw = raw :=
  u64_ext_lsb fun i hi => by rw [sextToU64_bit MemWidth.dword.asIntTy raw i hi]; simp [MemWidth.asIntTy, IntTy.bitWidth, hi]

private theorem sext64From8_eq (raw : UInt64) : sext64From8 raw = sextToU64 MemWidth.byte.asIntTy raw := by
  apply u64_ext_lsb; intro i hi
  have hm : (raw &&& 0xFF) &&& 0x80 = raw &&& 0x80 := UInt64.eq_of_toBitVec_eq (by
    rw [UInt64.toBitVec_and, UInt64.toBitVec_and, UInt64.toBitVec_and, BitVec.and_assoc,
      show UInt64.toBitVec 0xFF &&& UInt64.toBitVec 0x80 = UInt64.toBitVec 0x80 by decide])
  rw [sextToU64_bit MemWidth.byte.asIntTy raw i hi]
  dsimp only [sext64From8, MemWidth.asIntTy, IntTy.bitWidth]; rw [hm]
  have hf : ∀ j : Fin 64, (0xFFFFFFFFFFFFFF00 : UInt64).toBitVec.getLsbD j.val = decide (8 ≤ j.val) := by decide
  have hg : ∀ j : Fin 64, (0xFF : UInt64).toBitVec.getLsbD j.val = decide (j.val < 8) := by decide
  by_cases hsign : (raw &&& 0x80 != 0) = true
  · have hlow : raw.toBitVec.getLsbD 7 = true := by
      cases hb : (raw &&& 0x80).toBitVec.getLsbD 7
      · exfalso
        have hz : raw &&& 0x80 = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun k hk => by
          by_cases hk7 : k = 7
          · subst hk7; exact hb
          · have h80 : ∀ j : Fin 64, (0x80 : UInt64).toBitVec.getLsbD j.val = decide (j.val = 7) := by decide
            rw [UInt64.toBitVec_and, BitVec.getLsbD_and, show (0x80 : UInt64).toBitVec.getLsbD k = false by simpa [hk7] using h80 ⟨k, hk⟩, Bool.and_false]; simp)
        simp [hz] at hsign
      · rw [UInt64.toBitVec_and, BitVec.getLsbD_and] at hb; exact (Bool.and_eq_true _ _ |>.mp hb).1
    simp only [hsign, ↓reduceIte, UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and, hf ⟨i, hi⟩, hg ⟨i, hi⟩]
    by_cases h8 : i < 8
    · simp [h8, show ¬(8 ≤ i) by omega]
    · simp [h8, show 8 ≤ i by omega, hlow]
  · have hz : raw &&& 0x80 = 0 := by simpa [bne_eq_false_iff_eq] using hsign
    have hlow : raw.toBitVec.getLsbD 7 = false := by
      have hb := congrArg (fun x => x.toBitVec.getLsbD 7) hz
      rw [UInt64.toBitVec_and, BitVec.getLsbD_and, show (0x80 : UInt64).toBitVec.getLsbD 7 = true by decide, Bool.and_true] at hb
      simpa using hb
    simp only [hsign, Bool.false_eq_true, ↓reduceIte, UInt64.toBitVec_and, BitVec.getLsbD_and, hg ⟨i, hi⟩]
    by_cases h8 : i < 8
    · simp [h8]
    · simp [h8]; simpa [BitVec.getLsbD_eq_getElem (by omega : 7 < 64)] using hlow

private theorem sext64From16_eq (raw : UInt64) : sext64From16 raw = sextToU64 MemWidth.half.asIntTy raw := by
  apply u64_ext_lsb; intro i hi
  have hm : (raw &&& 0xFFFF) &&& 0x8000 = raw &&& 0x8000 := UInt64.eq_of_toBitVec_eq (by
    rw [UInt64.toBitVec_and, UInt64.toBitVec_and, UInt64.toBitVec_and, BitVec.and_assoc,
      show UInt64.toBitVec 0xFFFF &&& UInt64.toBitVec 0x8000 = UInt64.toBitVec 0x8000 by decide])
  rw [sextToU64_bit MemWidth.half.asIntTy raw i hi]
  dsimp only [sext64From16, MemWidth.asIntTy, IntTy.bitWidth]; rw [hm]
  have hf : ∀ j : Fin 64, (0xFFFFFFFFFFFF0000 : UInt64).toBitVec.getLsbD j.val = decide (16 ≤ j.val) := by decide
  have hg : ∀ j : Fin 64, (0xFFFF : UInt64).toBitVec.getLsbD j.val = decide (j.val < 16) := by decide
  by_cases hsign : (raw &&& 0x8000 != 0) = true
  · have hlow : raw.toBitVec.getLsbD 15 = true := by
      cases hb : (raw &&& 0x8000).toBitVec.getLsbD 15
      · exfalso
        have hz : raw &&& 0x8000 = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun k hk => by
          by_cases hk15 : k = 15
          · subst hk15; exact hb
          · have h80 : ∀ j : Fin 64, (0x8000 : UInt64).toBitVec.getLsbD j.val = decide (j.val = 15) := by decide
            rw [UInt64.toBitVec_and, BitVec.getLsbD_and, show (0x8000 : UInt64).toBitVec.getLsbD k = false by simpa [hk15] using h80 ⟨k, hk⟩, Bool.and_false]; simp)
        simp [hz] at hsign
      · rw [UInt64.toBitVec_and, BitVec.getLsbD_and] at hb; exact (Bool.and_eq_true _ _ |>.mp hb).1
    simp only [hsign, ↓reduceIte, UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and, hf ⟨i, hi⟩, hg ⟨i, hi⟩]
    by_cases h16 : i < 16
    · simp [h16, show ¬(16 ≤ i) by omega]
    · simp [h16, show 16 ≤ i by omega, hlow]
  · have hz : raw &&& 0x8000 = 0 := by simpa [bne_eq_false_iff_eq] using hsign
    have hlow : raw.toBitVec.getLsbD 15 = false := by
      have hb := congrArg (fun x => x.toBitVec.getLsbD 15) hz
      rw [UInt64.toBitVec_and, BitVec.getLsbD_and, show (0x8000 : UInt64).toBitVec.getLsbD 15 = true by decide, Bool.and_true] at hb
      simpa using hb
    simp only [hsign, Bool.false_eq_true, ↓reduceIte, UInt64.toBitVec_and, BitVec.getLsbD_and, hg ⟨i, hi⟩]
    by_cases h16 : i < 16
    · simp [h16]
    · simp [h16]; simpa [BitVec.getLsbD_eq_getElem (by omega : 15 < 64)] using hlow

private theorem sext64From32_eq (raw : UInt64) : sext64From32 raw = sextToU64 MemWidth.word.asIntTy raw := by
  apply u64_ext_lsb; intro i hi
  have hm : (raw &&& 0xFFFFFFFF) &&& 0x80000000 = raw &&& 0x80000000 := UInt64.eq_of_toBitVec_eq (by
    rw [UInt64.toBitVec_and, UInt64.toBitVec_and, UInt64.toBitVec_and, BitVec.and_assoc,
      show UInt64.toBitVec 0xFFFFFFFF &&& UInt64.toBitVec 0x80000000 = UInt64.toBitVec 0x80000000 by decide])
  rw [sextToU64_bit MemWidth.word.asIntTy raw i hi]
  dsimp only [sext64From32, MemWidth.asIntTy, IntTy.bitWidth]; rw [hm]
  have hf : ∀ j : Fin 64, (0xFFFFFFFF00000000 : UInt64).toBitVec.getLsbD j.val = decide (32 ≤ j.val) := by decide
  have hg : ∀ j : Fin 64, (0xFFFFFFFF : UInt64).toBitVec.getLsbD j.val = decide (j.val < 32) := by decide
  by_cases hsign : (raw &&& 0x80000000 != 0) = true
  · have hlow : raw.toBitVec.getLsbD 31 = true := by
      cases hb : (raw &&& 0x80000000).toBitVec.getLsbD 31
      · exfalso
        have hz : raw &&& 0x80000000 = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun k hk => by
          by_cases hk31 : k = 31
          · subst hk31; exact hb
          · have h80 : ∀ j : Fin 64, (0x80000000 : UInt64).toBitVec.getLsbD j.val = decide (j.val = 31) := by decide
            rw [UInt64.toBitVec_and, BitVec.getLsbD_and, show (0x80000000 : UInt64).toBitVec.getLsbD k = false by simpa [hk31] using h80 ⟨k, hk⟩, Bool.and_false]; simp)
        simp [hz] at hsign
      · rw [UInt64.toBitVec_and, BitVec.getLsbD_and] at hb; exact (Bool.and_eq_true _ _ |>.mp hb).1
    simp only [hsign, ↓reduceIte, UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and, hf ⟨i, hi⟩, hg ⟨i, hi⟩]
    by_cases h32 : i < 32
    · simp [h32, show ¬(32 ≤ i) by omega]
    · simp [h32, show 32 ≤ i by omega, hlow]
  · have hz : raw &&& 0x80000000 = 0 := by simpa [bne_eq_false_iff_eq] using hsign
    have hlow : raw.toBitVec.getLsbD 31 = false := by
      have hb := congrArg (fun x => x.toBitVec.getLsbD 31) hz
      rw [UInt64.toBitVec_and, BitVec.getLsbD_and, show (0x80000000 : UInt64).toBitVec.getLsbD 31 = true by decide, Bool.and_true] at hb
      simpa using hb
    simp only [hsign, Bool.false_eq_true, ↓reduceIte, UInt64.toBitVec_and, BitVec.getLsbD_and, hg ⟨i, hi⟩]
    by_cases h32 : i < 32
    · simp [h32]
    · simp [h32]; simpa [BitVec.getLsbD_eq_getElem (by omega : 31 < 64)] using hlow

private theorem exec_load_instr {funcs : List FuncInstance} {opt : ModuleV2}
    {mem : List UInt8} {body : List Instr} {pos pos1 pos2 pos3 np : Nat}
    {aLoc dLoc : UInt32} {wIns : Instr} {width : MemWidth} {signed : Bool} {dstTy : IntTy}
    {addr raw : UInt64} {dCur : WasmVal} {st : ExecState}
    (hmemLe : opt.memSize ≤ 4294967296)
    (hmemLen : mem.length = opt.memSize)
    (hpad : st.mem = some (padMem opt.memSize mem))
    (hloadOk : memLoadLE mem addr.toUInt32 width = .ok raw)
    (hvalW : width.bits ≤ dstTy.bitWidth)
    (haLoc : st.locals[aLoc.toNat]? = some (.i32 addr.toUInt32))
    (hdLoc : st.locals[dLoc.toNat]? = some dCur)
    (hdCurTy : dCur.ty = wasmValType dstTy)
    (hst : st.stack = [])
    (hget1 : expectLocalGet body pos aLoc = some pos1)
    (hins : expectInstr body pos1 = some (wIns, pos2))
    (hmLoad : matchesLoadInstr wIns width signed dstTy.is64 = true)
    (hmaskOpt : (if signed && !dstTy.is64 && dstTy.bitWidth < 32 then
        expectI32Mask body pos2 dstTy.mask.toUInt32 else some pos2) = some pos3)
    (hset : expectLocalSet body pos3 dLoc = some np) :
    let loaded := if signed then maskVal dstTy (sextToU64 width.asIntTy raw) else maskVal dstTy raw
    ∃ seg fuel, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ st', execSInstrs funcs fuel st (seg.map .plain) = .next st' ∧
        st'.stack = [] ∧ st'.locals = st.locals.set dLoc.toNat (encodeWasmVal dstTy loaded) ∧
        st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧ st'.effects = st.effects := by
  have ⟨_, hread⟩ := memLoadLE_ok_readBytesLE_padMem hmemLen hmemLe hloadOk
  have hrawMasked : maskVal width.asIntTy raw = raw := memLoadLE_ok_mask hloadOk
  have hm1 := MatchesAt_of_expectLocalGet hget1
  have hm2 := MatchesAt_of_expectInstr hins
  obtain ⟨sG1, hmG1, hpG1, st1, he1, hs1, hlo1, hme1, hcd1, hef1⟩ :=
    exec_localGet (funcs := funcs) haLoc hget1
  have hs1' : st1.stack = .i32 addr.toUInt32 :: [] := by rw [hs1, hst]
  have hloadStep : ∃ vLoad : WasmVal,
      IsPlain wIns ∧
      ∃ st2, execSInstrs funcs 2 st1 [.plain wIns] = .next st2 ∧
        st2.stack = [vLoad] ∧ st2.locals = st1.locals ∧
        st2.mem = st1.mem ∧ st2.ctrlDepth = st1.ctrlDepth ∧ st2.effects = st1.effects ∧
        (if signed && !dstTy.is64 && dstTy.bitWidth < 32 then
          ∃ w : UInt32, vLoad = .i32 w ∧
            w &&& dstTy.mask.toUInt32 =
              (maskVal dstTy (sextToU64 width.asIntTy raw)).toUInt32
         else
          vLoad = encodeWasmVal dstTy
            (if signed then maskVal dstTy (sextToU64 width.asIntTy raw) else maskVal dstTy raw)) := by
    by_cases h64 : dstTy.is64 = true
    · simp only [matchesLoadInstr, h64, ↓reduceIte] at hmLoad
      have hmaskBit : ∀ (k : Nat) (m : UInt64),
          (∀ i, i < 64 → (m.toBitVec.getLsbD i = true ↔ i < k)) →
          k = width.asIntTy.bitWidth → raw &&& m = raw := fun k m hm hk =>
        u64_ext_lsb fun i hi => by
          rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
          have := maskVal_bit_lt width.asIntTy raw i hi; rw [hrawMasked] at this
          by_cases hw : i < k
          · simp [(hm i hi).mpr hw]
          · have hfalse : raw.toBitVec.getLsbD i = false := by
              rw [← hk] at this; rw [this]; simp [hw]
            simp [hfalse]
      cases width <;> cases signed <;> cases wIns <;> simp [memargMatches] at hmLoad
      all_goals (
        rcases hmLoad with ⟨_, hoff⟩
        dsimp only [MemWidth.bytes] at hread
        first
        | exact ⟨.i64 (raw &&& 0xFF), by simp [IsPlain], ExecState.mk [.i64 (raw &&& 0xFF)] st1.locals st1.mem st1.ctrlDepth st1.peakStack st1.peakCtrl (st1.steps + 1) st1.effects, by rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execLoad]; rw [hme1, hpad, hs1', hoff, UInt32.toNat_zero]; dsimp only; rw [Nat.add_zero, hread]; rfl, rfl, rfl, rfl, rfl, rfl, by simp only [h64, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, encodeWasmVal, maskVal_64_id h64]; exact congrArg WasmVal.i64 (hmaskBit 8 0xFF (fun i hi => by change (255 : Nat).testBit i = true ↔ _; rw [show (255 : Nat) = 2 ^ 8 - 2 ^ 0 by rfl, nat_testBit_two_pow_sub_two_pow (by omega : 0 ≤ 8)]; simp) rfl)⟩
        | exact ⟨.i64 (raw &&& 0xFFFF), by simp [IsPlain], ExecState.mk [.i64 (raw &&& 0xFFFF)] st1.locals st1.mem st1.ctrlDepth st1.peakStack st1.peakCtrl (st1.steps + 1) st1.effects, by rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execLoad]; rw [hme1, hpad, hs1', hoff, UInt32.toNat_zero]; dsimp only; rw [Nat.add_zero, hread]; rfl, rfl, rfl, rfl, rfl, rfl, by simp only [h64, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, encodeWasmVal, maskVal_64_id h64]; exact congrArg WasmVal.i64 (hmaskBit 16 0xFFFF (fun i hi => by change (65535 : Nat).testBit i = true ↔ _; rw [show (65535 : Nat) = 2 ^ 16 - 2 ^ 0 by rfl, nat_testBit_two_pow_sub_two_pow (by omega : 0 ≤ 16)]; simp) rfl)⟩
        | exact ⟨.i64 (raw &&& 0xFFFFFFFF), by simp [IsPlain], ExecState.mk [.i64 (raw &&& 0xFFFFFFFF)] st1.locals st1.mem st1.ctrlDepth st1.peakStack st1.peakCtrl (st1.steps + 1) st1.effects, by rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execLoad]; rw [hme1, hpad, hs1', hoff, UInt32.toNat_zero]; dsimp only; rw [Nat.add_zero, hread]; rfl, rfl, rfl, rfl, rfl, rfl, by simp only [h64, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, encodeWasmVal, maskVal_64_id h64]; exact congrArg WasmVal.i64 (hmaskBit 32 0xFFFFFFFF (fun i hi => by change (4294967295 : Nat).testBit i = true ↔ _; rw [show (4294967295 : Nat) = 2 ^ 32 - 2 ^ 0 by rfl, nat_testBit_two_pow_sub_two_pow (by omega : 0 ≤ 32)]; simp) rfl)⟩
        | exact ⟨.i64 raw, by simp [IsPlain], ExecState.mk [.i64 raw] st1.locals st1.mem st1.ctrlDepth st1.peakStack st1.peakCtrl (st1.steps + 1) st1.effects, by rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execLoad]; rw [hme1, hpad, hs1', hoff, UInt32.toNat_zero]; dsimp only; rw [Nat.add_zero, hread]; rfl, rfl, rfl, rfl, rfl, rfl, by simp [h64, encodeWasmVal, maskVal_64_id h64, sextToU64_dword]⟩
        | exact ⟨.i64 (sext64From8 raw), by simp [IsPlain], ExecState.mk [.i64 (sext64From8 raw)] st1.locals st1.mem st1.ctrlDepth st1.peakStack st1.peakCtrl (st1.steps + 1) st1.effects, by rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execLoad]; rw [hme1, hpad, hs1', hoff, UInt32.toNat_zero]; dsimp only; rw [Nat.add_zero, hread]; rfl, rfl, rfl, rfl, rfl, rfl, by simp only [h64, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, encodeWasmVal, maskVal_64_id h64]; exact congrArg WasmVal.i64 (sext64From8_eq raw)⟩
        | exact ⟨.i64 (sext64From16 raw), by simp [IsPlain], ExecState.mk [.i64 (sext64From16 raw)] st1.locals st1.mem st1.ctrlDepth st1.peakStack st1.peakCtrl (st1.steps + 1) st1.effects, by rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execLoad]; rw [hme1, hpad, hs1', hoff, UInt32.toNat_zero]; dsimp only; rw [Nat.add_zero, hread]; rfl, rfl, rfl, rfl, rfl, rfl, by simp only [h64, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, encodeWasmVal, maskVal_64_id h64]; exact congrArg WasmVal.i64 (sext64From16_eq raw)⟩
        | exact ⟨.i64 (sext64From32 raw), by simp [IsPlain], ExecState.mk [.i64 (sext64From32 raw)] st1.locals st1.mem st1.ctrlDepth st1.peakStack st1.peakCtrl (st1.steps + 1) st1.effects, by rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp, execPlainOp.execLoad]; rw [hme1, hpad, hs1', hoff, UInt32.toNat_zero]; dsimp only; rw [Nat.add_zero, hread]; rfl, rfl, rfl, rfl, rfl, rfl, by simp only [h64, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, encodeWasmVal, maskVal_64_id h64]; exact congrArg WasmVal.i64 (sext64From32_eq raw)⟩)
    · have h32 : dstTy.is64 = false := by cases h' : dstTy.is64 <;> simp_all
      have hnotDw : width ≠ .dword := by
        intro hc; subst hc; cases dstTy <;> simp [MemWidth.bits, IntTy.bitWidth, IntTy.is64] at hvalW h32
      have hleDst : width.asIntTy.bitWidth ≤ dstTy.bitWidth := by
        cases width <;> cases dstTy <;> simp [MemWidth.bits, MemWidth.asIntTy, IntTy.bitWidth, IntTy.is64] at hvalW h32 ⊢
      have hmaskRawEq : maskVal dstTy raw = raw := maskVal_eq_of_le_bitWidth hrawMasked hleDst
      simp only [matchesLoadInstr, h32, Bool.false_eq_true, ↓reduceIte] at hmLoad
      cases width
      · -- byte
        cases signed <;> cases wIns <;> simp [memargMatches] at hmLoad
        · -- unsigned byte
          rcases hmLoad with ⟨_, hoff⟩
          refine ⟨.i32 (raw &&& 0xFF).toUInt32, by simp [IsPlain], ExecState.mk [.i32 (raw &&& 0xFF).toUInt32] st1.locals st1.mem st1.ctrlDepth st1.peakStack st1.peakCtrl (st1.steps + 1) st1.effects, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
          · rw [execSInstrs_plain_eq (by intro c hc; cases hc)]
            dsimp only [execPlainOp, execPlainOp.execLoad]
            rw [hme1, hpad, hs1', hoff, UInt32.toNat_zero]; dsimp only; dsimp only [MemWidth.bytes] at hread; rw [Nat.add_zero, hread]; rfl
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, encodeWasmVal, h32, hmaskRawEq]
            congr 1; apply u32_ext_lsb; intro i hi
            rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, UInt64.toBitVec_and, BitVec.getLsbD_and,
              UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth]
            have := maskVal_bit_lt MemWidth.byte.asIntTy raw i (by omega); rw [hrawMasked] at this
            by_cases hw : i < 8
            · have hff : (0xFF : UInt64).toBitVec.getLsbD i = true := by
                change (255 : Nat).testBit i = true
                rw [show (255 : Nat) = 2 ^ 8 - 2 ^ 0 by rfl, nat_testBit_two_pow_sub_two_pow (by omega : 0 ≤ 8)]
                simp [hw]
              rw [decide_eq_true hi, Bool.true_and, hff, Bool.and_true]; rfl
            · simp only [hi, decide_true, Bool.true_and]
              have hff : (0xFF : UInt64).toBitVec.getLsbD i = false := by
                change (255 : Nat).testBit i = false
                rw [show (255 : Nat) = 2 ^ 8 - 2 ^ 0 by rfl, nat_testBit_two_pow_sub_two_pow (by omega : 0 ≤ 8)]
                simp [hw]
              rw [hff, Bool.and_false, this]; simp [MemWidth.asIntTy, IntTy.bitWidth, hw]
        · -- signed byte
          rcases hmLoad with ⟨_, hoff⟩
          refine ⟨.i32 (sext32From8 raw), by simp [IsPlain], ExecState.mk [.i32 (sext32From8 raw)] st1.locals st1.mem st1.ctrlDepth st1.peakStack st1.peakCtrl (st1.steps + 1) st1.effects, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
          · rw [execSInstrs_plain_eq (by intro c hc; cases hc)]
            dsimp only [execPlainOp, execPlainOp.execLoad]
            rw [hme1, hpad, hs1', hoff, UInt32.toNat_zero]; dsimp only; dsimp only [MemWidth.bytes] at hread; rw [Nat.add_zero, hread]; rfl
          · simp only [Bool.true_and, h32, Bool.not_false]
            by_cases hnar : dstTy.bitWidth < 32
            · simp only [hnar, decide_true, ↓reduceIte]
              refine ⟨sext32From8 raw, rfl, ?_⟩
              rw [show sext32From8 raw = (sextToU64 MemWidth.byte.asIntTy raw).toUInt32 from u32_ext_lsb fun i hi => by have h0 := congrArg (fun x => x.toBitVec.getLsbD i) (sext32From8_toUInt64 raw); rw [UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth, decide_eq_true (by omega : i < 64), Bool.true_and, maskVal_bit_lt .u32 _ i (by omega), decide_eq_true (show i < IntTy.u32.bitWidth from hi), Bool.and_true] at h0; simpa [MemWidth.asIntTy, UInt64.toBitVec_toUInt32, hi] using h0, ← toUInt32_mask_eq h32]
            · simp only [hnar, decide_false, ↓reduceIte, encodeWasmVal, h32]
              have hw32 : dstTy.bitWidth = 32 := by cases dstTy <;> simp [IntTy.is64, IntTy.bitWidth] at h32 hnar ⊢
              rw [show sext32From8 raw = (sextToU64 MemWidth.byte.asIntTy raw).toUInt32 from u32_ext_lsb fun i hi => by have h0 := congrArg (fun x => x.toBitVec.getLsbD i) (sext32From8_toUInt64 raw); rw [UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth, decide_eq_true (by omega : i < 64), Bool.true_and, maskVal_bit_lt .u32 _ i (by omega), decide_eq_true (show i < IntTy.u32.bitWidth from hi), Bool.and_true] at h0; simpa [MemWidth.asIntTy, UInt64.toBitVec_toUInt32, hi] using h0, ← toUInt32_mask_eq h32]
              congr 1; apply u32_ext_lsb; intro i hi
              have hm1' : dstTy.mask.toUInt32.toBitVec.getLsbD i = true := by
                cases dstTy <;> simp [IntTy.is64, IntTy.bitWidth, IntTy.mask] at h32 hw32 ⊢
                all_goals (change (0xFFFFFFFF : Nat).testBit i = true; rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 2 ^ 0 by rfl, nat_testBit_two_pow_sub_two_pow (by omega : 0 ≤ 32)]; simp [hi])
              rw [UInt32.toBitVec_and, BitVec.getLsbD_and, hm1', Bool.and_true]
      · -- hword
        cases signed <;> cases wIns <;> simp [memargMatches] at hmLoad
        · -- unsigned hword
          rcases hmLoad with ⟨_, hoff⟩
          refine ⟨.i32 (raw &&& 0xFFFF).toUInt32, by simp [IsPlain], ExecState.mk [.i32 (raw &&& 0xFFFF).toUInt32] st1.locals st1.mem st1.ctrlDepth st1.peakStack st1.peakCtrl (st1.steps + 1) st1.effects, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
          · rw [execSInstrs_plain_eq (by intro c hc; cases hc)]
            dsimp only [execPlainOp, execPlainOp.execLoad]
            rw [hme1, hpad, hs1', hoff, UInt32.toNat_zero]; dsimp only; dsimp only [MemWidth.bytes] at hread; rw [Nat.add_zero, hread]; rfl
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, encodeWasmVal, h32, hmaskRawEq]
            congr 1; apply u32_ext_lsb; intro i hi
            rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, UInt64.toBitVec_and, BitVec.getLsbD_and,
              UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth]
            have := maskVal_bit_lt MemWidth.half.asIntTy raw i (by omega); rw [hrawMasked] at this
            by_cases hw : i < 16
            · have hff : (0xFFFF : UInt64).toBitVec.getLsbD i = true := by
                change (65535 : Nat).testBit i = true
                rw [show (65535 : Nat) = 2 ^ 16 - 2 ^ 0 by rfl, nat_testBit_two_pow_sub_two_pow (by omega : 0 ≤ 16)]
                simp [hw]
              rw [decide_eq_true hi, Bool.true_and, hff, Bool.and_true]; rfl
            · simp only [hi, decide_true, Bool.true_and]
              have hff : (0xFFFF : UInt64).toBitVec.getLsbD i = false := by
                change (65535 : Nat).testBit i = false
                rw [show (65535 : Nat) = 2 ^ 16 - 2 ^ 0 by rfl, nat_testBit_two_pow_sub_two_pow (by omega : 0 ≤ 16)]
                simp [hw]
              rw [hff, Bool.and_false, this]; simp [MemWidth.asIntTy, IntTy.bitWidth, hw]
        · -- signed hword
          rcases hmLoad with ⟨_, hoff⟩
          refine ⟨.i32 (sext32From16 raw), by simp [IsPlain], ExecState.mk [.i32 (sext32From16 raw)] st1.locals st1.mem st1.ctrlDepth st1.peakStack st1.peakCtrl (st1.steps + 1) st1.effects, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
          · rw [execSInstrs_plain_eq (by intro c hc; cases hc)]
            dsimp only [execPlainOp, execPlainOp.execLoad]
            rw [hme1, hpad, hs1', hoff, UInt32.toNat_zero]; dsimp only; dsimp only [MemWidth.bytes] at hread; rw [Nat.add_zero, hread]; rfl
          · simp only [Bool.true_and, h32, Bool.not_false]
            by_cases hnar : dstTy.bitWidth < 32
            · simp only [hnar, decide_true, ↓reduceIte]
              refine ⟨sext32From16 raw, rfl, ?_⟩
              rw [show sext32From16 raw = (sextToU64 MemWidth.half.asIntTy raw).toUInt32 from u32_ext_lsb fun i hi => by have h0 := congrArg (fun x => x.toBitVec.getLsbD i) (sext32From16_toUInt64 raw); rw [UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth, decide_eq_true (by omega : i < 64), Bool.true_and, maskVal_bit_lt .u32 _ i (by omega), decide_eq_true (show i < IntTy.u32.bitWidth from hi), Bool.and_true] at h0; simpa [MemWidth.asIntTy, UInt64.toBitVec_toUInt32, hi] using h0, ← toUInt32_mask_eq h32]
            · simp only [hnar, decide_false, ↓reduceIte, encodeWasmVal, h32]
              have hw32 : dstTy.bitWidth = 32 := by cases dstTy <;> simp [IntTy.is64, IntTy.bitWidth] at h32 hnar ⊢
              rw [show sext32From16 raw = (sextToU64 MemWidth.half.asIntTy raw).toUInt32 from u32_ext_lsb fun i hi => by have h0 := congrArg (fun x => x.toBitVec.getLsbD i) (sext32From16_toUInt64 raw); rw [UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth, decide_eq_true (by omega : i < 64), Bool.true_and, maskVal_bit_lt .u32 _ i (by omega), decide_eq_true (show i < IntTy.u32.bitWidth from hi), Bool.and_true] at h0; simpa [MemWidth.asIntTy, UInt64.toBitVec_toUInt32, hi] using h0, ← toUInt32_mask_eq h32]
              congr 1; apply u32_ext_lsb; intro i hi
              have hm1' : dstTy.mask.toUInt32.toBitVec.getLsbD i = true := by
                cases dstTy <;> simp [IntTy.is64, IntTy.bitWidth, IntTy.mask] at h32 hw32 ⊢
                all_goals (change (0xFFFFFFFF : Nat).testBit i = true; rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 2 ^ 0 by rfl, nat_testBit_two_pow_sub_two_pow (by omega : 0 ≤ 32)]; simp [hi])
              rw [UInt32.toBitVec_and, BitVec.getLsbD_and, hm1', Bool.and_true]
      · -- word
        have hw32 : dstTy.bitWidth = 32 := by cases dstTy <;> simp [MemWidth.bits, IntTy.bitWidth, IntTy.is64] at hvalW h32 ⊢
        cases signed <;> cases wIns <;> simp [memargMatches] at hmLoad
        all_goals (
          rcases hmLoad with ⟨_, hoff⟩
          refine ⟨.i32 raw.toUInt32, by simp [IsPlain], ExecState.mk [.i32 raw.toUInt32] st1.locals st1.mem st1.ctrlDepth st1.peakStack st1.peakCtrl (st1.steps + 1) st1.effects, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
          · rw [execSInstrs_plain_eq (by intro c hc; cases hc)]
            dsimp only [execPlainOp, execPlainOp.execLoad]
            rw [hme1, hpad, hs1', hoff, UInt32.toNat_zero]; dsimp only; dsimp only [MemWidth.bytes] at hread; rw [Nat.add_zero, hread]; rfl
          · simp only [h32, Bool.not_false, Bool.and_true, Bool.true_and, Bool.false_and,
              show ¬(dstTy.bitWidth < 32) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
              encodeWasmVal]
            congr 1; apply u32_ext_lsb; intro i hi
            rw [UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
              UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
              maskVal_bit_lt dstTy _ i (by omega), hw32, decide_eq_true hi, Bool.and_true]
            try (rw [sextToU64_bit MemWidth.word.asIntTy raw i (by omega)]; simp [MemWidth.asIntTy, IntTy.bitWidth, hi]))
      · exact absurd rfl hnotDw
  obtain ⟨vLoad, hplLoad, st2, he2, hs2, hlo2, hme2, hcd2, hef2, hvLoad⟩ := hloadStep
  by_cases hnm : (signed && !dstTy.is64 && dstTy.bitWidth < 32) = true
  · simp only [hnm, ↓reduceIte] at hmaskOpt hvLoad
    obtain ⟨w, rfl, hwEq⟩ := hvLoad
    obtain ⟨sM, hmM, hpM, st3, he3, hs3, hlo3, hme3, hcd3, hef3⟩ :=
      exec_i32Mask (funcs := funcs) hs2 hmaskOpt
    have h32 : dstTy.is64 = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnm; exact hnm.1.2
    have hcur3 : st3.locals[dLoc.toNat]? = some dCur := by rw [hlo3, hlo2, hlo1]; exact hdLoc
    have hty3 : (WasmVal.i32 (w &&& dstTy.mask.toUInt32)).ty = dCur.ty := by
      rw [hdCurTy]; simp [WasmVal.ty, wasmValType, h32]
    obtain ⟨sS, hmS, hpS, st4, he4, hs4, hlo4, hme4, hcd4, hef4⟩ :=
      exec_localSet (funcs := funcs) hs3 hcur3 hty3 hset
    have hsig : signed = true := by simp only [Bool.and_eq_true] at hnm; exact hnm.1.1
    refine ⟨sG1 ++ [wIns] ++ sM ++ sS, _,
      ((hmG1.trans hm2).trans hmM).trans hmS,
      IsPlain_append (IsPlain_append (IsPlain_append hpG1 (by simp [hplLoad])) hpM) hpS,
      st4, by simpa [List.map_append, List.append_assoc] using execSInstrs_append_next (execSInstrs_append_next (execSInstrs_append_next he1 he2 (by simp)) he3 (by simp)) he4 (by simp),
      hs4, ?_, ((hme4.trans hme3).trans hme2).trans hme1,
      ((hcd4.trans hcd3).trans hcd2).trans hcd1, ((hef4.trans hef3).trans hef2).trans hef1⟩
    rw [hlo4, hlo3, hlo2, hlo1]; simp only [hsig, encodeWasmVal, h32, Bool.false_eq_true, ↓reduceIte]; exact congrArg (List.set st.locals dLoc.toNat) (congrArg WasmVal.i32 (by rw [hwEq, ← toUInt32_mask_eq h32]))
  · simp only [hnm, Bool.false_eq_true, ↓reduceIte] at hmaskOpt hvLoad
    cases hmaskOpt
    have hcur2 : st2.locals[dLoc.toNat]? = some dCur := by rw [hlo2, hlo1]; exact hdLoc
    have hty2 : vLoad.ty = dCur.ty := by
      rw [hvLoad, hdCurTy]; cases dstTy <;> rfl
    obtain ⟨sS, hmS, hpS, st3, he3, hs3, hlo3, hme3, hcd3, hef3⟩ :=
      exec_localSet (funcs := funcs) (by rw [hs2, hvLoad]) hcur2 hty2 hset
    refine ⟨sG1 ++ [wIns] ++ sS, _,
      (hmG1.trans hm2).trans hmS,
      IsPlain_append (IsPlain_append hpG1 (by simp [hplLoad])) hpS,
      st3, by simpa [List.map_append, List.append_assoc] using execSInstrs_append_next (execSInstrs_append_next he1 he2 (by simp)) he3 (by simp),
      hs3, ?_, (hme3.trans hme2).trans hme1,
      (hcd3.trans hcd2).trans hcd1, (hef3.trans hef2).trans hef1⟩
    rw [hlo3, hlo2, hlo1, hvLoad]

private theorem exec_store_instr {funcs : List FuncInstance} {opt : ModuleV2}
    {mem mem' : List UInt8} {body : List Instr} {pos pos1 pos2 np : Nat}
    {aLoc vLoc : UInt32} {wIns : Instr} {width : MemWidth} {vTy : IntTy}
    {addr val : UInt64} {st : ExecState}
    (hmemLe : opt.memSize ≤ 4294967296)
    (hmemLen : mem.length = opt.memSize)
    (hpad : st.mem = some (padMem opt.memSize mem))
    (hstoreOk : memStoreLE mem addr.toUInt32 width val = .ok mem')
    (hvMask : maskVal vTy val = val)
    (haLoc : st.locals[aLoc.toNat]? = some (.i32 addr.toUInt32))
    (hvLoc : st.locals[vLoc.toNat]? = some (encodeWasmVal vTy val))
    (hst : st.stack = [])
    (hget1 : expectLocalGet body pos aLoc = some pos1)
    (hget2 : expectLocalGet body pos1 vLoc = some pos2)
    (hins : expectInstr body pos2 = some (wIns, np))
    (hmStore : matchesStoreInstr wIns width vTy.is64 = true) :
    ∃ seg fuel, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ st', execSInstrs funcs fuel st (seg.map .plain) = .next st' ∧
        st'.stack = [] ∧ st'.locals = st.locals ∧
        st'.mem = some (padMem opt.memSize mem') ∧
        st'.ctrlDepth = st.ctrlDepth ∧ st'.effects = st.effects ∧
        mem'.length = opt.memSize := by
  have ⟨_, hlen', hwrite⟩ := memStoreLE_ok_writeBytesLE_padMem hmemLen hmemLe hstoreOk
  have hm1 := MatchesAt_of_expectLocalGet hget1
  have hm2 := MatchesAt_of_expectLocalGet hget2
  have hm3 := MatchesAt_of_expectInstr hins
  obtain ⟨sG1, hmG1, hpG1, st1, he1, hs1, hlo1, hme1, hcd1, hef1⟩ := exec_localGet (funcs := funcs) haLoc hget1
  obtain ⟨sG2, hmG2, hpG2, st2, he2, hs2, hlo2, hme2, hcd2, hef2⟩ :=
    exec_localGet (funcs := funcs) (by rw [hlo1]; exact hvLoc) hget2
  have hs2' : st2.stack = encodeWasmVal vTy val :: .i32 addr.toUInt32 :: [] := by
    rw [hs2, hs1, hst]
  have hplW : IsPlain wIns := by
    cases h64 : vTy.is64 <;> cases width <;> cases wIns <;> simp [matchesStoreInstr, h64] at hmStore <;> simp [IsPlain]
  let st3 : ExecState := ExecState.mk [] st2.locals (some (padMem opt.memSize mem')) st2.ctrlDepth
    st2.peakStack st2.peakCtrl (st2.steps + 1) st2.effects
  have he3 : execSInstrs funcs 2 st2 [.plain wIns] = .next st3 := by
    by_cases h64 : vTy.is64 = true
    · simp only [matchesStoreInstr, h64, ↓reduceIte] at hmStore
      cases width <;> cases wIns <;> simp [memargMatches] at hmStore
      all_goals (
        rcases hmStore with ⟨_, hoff⟩
        rw [execSInstrs_plain_eq (by intro c hc; cases hc)]
        dsimp only [execPlainOp, execPlainOp.execStoreI64]
        rw [hme2, hme1, hpad, hs2']; simp only [encodeWasmVal, h64, ↓reduceIte]
        rw [hoff, UInt32.toNat_zero]; dsimp only [MemWidth.bytes] at hwrite; rw [Nat.add_zero, hwrite]; rfl)
    · have h32 : vTy.is64 = false := by cases h' : vTy.is64 <;> simp_all
      have hval32 : val.toUInt32.toUInt64 = val := toUInt32_toUInt64_of_masked32 h32 hvMask
      simp only [matchesStoreInstr, h32, Bool.false_eq_true, ↓reduceIte] at hmStore
      cases width <;> cases wIns <;> simp [memargMatches] at hmStore
      all_goals (
        rcases hmStore with ⟨_, hoff⟩
        rw [execSInstrs_plain_eq (by intro c hc; cases hc)]
        dsimp only [execPlainOp, execPlainOp.execStoreI32]
        rw [hme2, hme1, hpad, hs2']; simp only [encodeWasmVal, h32, Bool.false_eq_true, ↓reduceIte]
        rw [hoff, UInt32.toNat_zero, hval32]; dsimp only [MemWidth.bytes] at hwrite; rw [Nat.add_zero, hwrite]; rfl)
  refine ⟨sG1 ++ sG2 ++ [wIns], 2 + 2 + 2,
    (hmG1.trans hmG2).trans hm3,
    IsPlain_append (IsPlain_append hpG1 hpG2) (by simp [hplW]),
    st3, ?_, rfl, hlo2.trans hlo1, rfl, hcd2.trans hcd1, hef2.trans hef1, hlen'⟩
  simpa [List.map_append, List.append_assoc] using execSInstrs_append_next (execSInstrs_append_next he1 he2 (by simp)) he3 (by simp)

/-! ### Section 7 (Rest): `validateBlockParams_spec`, `exec_edgeTransfer`, `exec_oneIrInstr`, `exec_blockInstrs`, `CompiledFunc`, `evalV2Core_sim_wasm`, and Gate 2 Soundness Theorems -/

private theorem validateBlockParams_spec {n : Nat} {ps : List Nat} {g0 b0 g1 b1 : List Bool}
    (hg0 : g0.length = n) (hb0 : b0.length = n)
    (hsub0 : SubDef b0 g0)
    (h : validateBlockParams n ps g0 b0 = some (g1, b1)) :
    g1.length = n ∧ b1.length = n ∧ SubDef b1 g1 ∧ ps.Nodup ∧
    (∀ p, p ∈ ps → p < n ∧ b1[p]? = some true ∧ g1[p]? = some true) ∧
    (∀ id, id ∉ ps → b1[id]? = b0[id]? ∧ g1[id]? = g0[id]?) := by
  induction ps generalizing g0 b0 with
  | nil =>
      simp only [validateBlockParams] at h; cases h
      exact ⟨hg0, hb0, hsub0, List.nodup_nil, (fun _ hm => by cases hm), (fun _ _ => ⟨rfl, rfl⟩)⟩
  | cons p ps ih =>
      simp only [validateBlockParams, hg0, hb0, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte] at h
      cases hgp : g0[p]? with
      | none => simp [hgp] at h
      | some gv =>
          cases gv with
          | true => simp [hgp] at h
          | false =>
              simp only [hgp] at h
              have hpLt : p < n := by have := (List.getElem?_eq_some_iff.mp hgp).1; omega
              have hsub' : SubDef (b0.set p true) (g0.set p true) := by
                intro id hid
                by_cases heq : id = p
                · subst heq; rw [List.getElem?_set_self (by omega)]
                · rw [List.getElem?_set_ne (Ne.symm heq)] at hid ⊢; exact hsub0 id hid
              obtain ⟨hg1, hb1, hsub1, hnd, hmem, hnot⟩ :=
                ih (by rw [List.length_set, hg0]) (by rw [List.length_set, hb0]) hsub' h
              have hpNotMem : p ∉ ps := by
                intro hm
                have : (validateBlockParams n ps (g0.set p true) (b0.set p true)) = none → False := fun hf => by rw [hf] at h; cases h
                have hnone : ∀ (qs : List Nat) (ga ba : List Bool), p ∈ qs → ga[p]? = some true →
                    validateBlockParams n qs ga ba = none := by
                  intro qs; induction qs with
                  | nil => intro _ _ hm; cases hm
                  | cons q qs ihq =>
                      intro ga ba hqm hgat
                      simp only [validateBlockParams]
                      split; · rfl
                      by_cases hqp : q = p
                      · subst hqp; simp [hgat]
                      · split
                        · exact ihq _ _ (by cases hqm with | head => exact absurd rfl hqp | tail _ ht => exact ht)
                            (by rw [List.getElem?_set_ne hqp]; exact hgat)
                        · rfl
                have := hnone ps (g0.set p true) (b0.set p true) hm (List.getElem?_set_self (by omega))
                rw [this] at h; cases h
              refine ⟨hg1, hb1, hsub1, List.nodup_cons.mpr ⟨hpNotMem, hnd⟩, ?_, ?_⟩
              · intro q hq
                cases hq with
                | head =>
                    have ⟨hbq, hgq⟩ := hnot p hpNotMem
                    exact ⟨hpLt, by rw [hbq, List.getElem?_set_self (by omega)],
                      by rw [hgq, List.getElem?_set_self (by omega)]⟩
                | tail _ ht => exact hmem q ht
              · intro id hid
                have hne : id ≠ p := fun hc => hid (by subst hc; simp)
                have hni : id ∉ ps := fun hm => hid (List.mem_cons_of_mem _ hm)
                have ⟨hbi, hgi⟩ := hnot id hni
                rw [hbi, hgi, List.getElem?_set_ne (Ne.symm hne), List.getElem?_set_ne (Ne.symm hne)]
                exact ⟨rfl, rfl⟩

private theorem exec_edgeTransfer {funcs : List FuncInstance} {f : FunctionV2} {fp : WasmV2FuncPlan}
    {defB : List Bool} {hold : List UInt32} {env : List UInt64}
    {body : List Instr} {pos np target : Nat} {args : List Nat} {tb : BlockV2}
    {expectedBrDepth : UInt32} {st : ExecState}
    (hnoVal : f.valueTypes.length < noVal.toNat)
    (_hnb32 : f.blocks.length < noVal.toNat)
    (hpos : pos ≤ body.length)
    (hst : st.stack = [])
    (htb : f.blocks[target]? = some tb)
    (hvalLocs : ∀ (id : Nat) (ty : IntTy), f.valueTypes[id]? = some ty →
      ∃ (loc : UInt32), fp.valLocals[id]? = some loc ∧ loc.toNat < fp.pcLocal.toNat)
    (hpcLt : fp.pcLocal.toNat < st.locals.length)
    (hpcCur : ∃ (cur : WasmVal), st.locals[fp.pcLocal.toNat]? = some cur ∧ cur.ty = .i32)
    (hlocalTys : ∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
      ∃ (cur : WasmVal), st.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty)
    (hlm : LocalsMatch f fp defB hold env st.locals)
    (henvT : EnvTyped f defB env)
    (hargsDef : ∀ (k a p : Nat), args[k]? = some a → tb.params[k]? = some p →
      defB[a]? = some true ∧ ∃ (ty : IntTy), f.valueTypes[a]? = some ty ∧ f.valueTypes[p]? = some ty)
    (htbNodup : tb.params.Nodup)
    (htbParamsLt : ∀ p ∈ tb.params, p < f.valueTypes.length)
    (h : checkEdgeTransfer f fp hold body pos target args expectedBrDepth = some np) :
    ∃ seg fuel, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ nextArgs nextEnv hold0 defB0 st',
        gatherArgs env args = .ok nextArgs ∧
        bindParams f.valueTypes.length f.valueTypes tb.params nextArgs = .ok nextEnv ∧
        initBlockHoldingAt fp tb.params 0 (List.replicate fp.pcLocal.toNat noVal) = some hold0 ∧
        (defB0.length = f.valueTypes.length ∧
          (∀ p, p ∈ tb.params → defB0[p]? = some true) ∧
          (defB0 = (List.range f.valueTypes.length).map (fun i => tb.params.contains i))) ∧
        EnvTyped f defB0 nextEnv ∧
        LocalsMatch f fp defB0 hold0 nextEnv st'.locals ∧
        (∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
          ∃ (cur : WasmVal), st'.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty) ∧
        st'.locals[fp.pcLocal.toNat]? = some (.i32 (UInt32.ofNat target)) ∧
        st'.stack = [] ∧ st'.mem = st.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧ st'.effects = st.effects ∧
        execSInstrs funcs fuel st (seg.map .plain) = .br expectedBrDepth.toNat st' := by
  unfold checkEdgeTransfer at h
  simp only [htb] at h
  by_cases hlen : (args.length != tb.params.length) = true
  · simp [hlen] at h
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
    have hargsLen : args.length = tb.params.length := by simpa [bne_eq_false_iff_eq] using hlen
    by_cases hdist : (!blockParamsDistinctLocalsAt fp tb.params 0) = true
    · simp [hdist] at h
    · simp only [hdist, Bool.false_eq_true, ↓reduceIte] at h
      have hdistOk : blockParamsDistinctLocalsAt fp tb.params 0 = true := by simpa using hdist
      cases h1 : checkCallArgsGet body pos fp hold args 0 with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : checkEdgeSetsRev body p1 fp tb.params tb.params.length with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectI32Const body p2 (UInt32.ofNat target) with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  cases h4 : expectLocalSet body p3 fp.pcLocal with
                  | none => simp [h4] at h
                  | some p4 =>
                      simp only [h4] at h
                      cases h5 : expectInstr body p4 with
                      | none => simp [h5] at h
                      | some pr5 =>
                          rcases pr5 with ⟨brIns, p5⟩; simp only [h5] at h
                          cases brIns <;> simp at h
                          rename_i d
                          rcases h with ⟨hdEq, hp5⟩
                          have hdEq' : d = expectedBrDepth := by simpa [beq_iff_eq] using hdEq
                          subst hp5; subst d
                          have hargVals : ∀ k a, 0 ≤ k → args[k]? = some a →
                              ∃ ty v, f.valueTypes[a]? = some ty ∧ env[a]? = some v ∧ maskVal ty v = v := by
                            intro k a _ ha
                            have hkLt : k < tb.params.length := by have := (List.getElem?_eq_some_iff.mp ha).1; omega
                            have hpr := hargsDef k a (tb.params[k]'hkLt) ha (List.getElem?_eq_getElem hkLt)
                            rcases hpr with ⟨hdef, ty, hta, _⟩
                            obtain ⟨v, hv, hm⟩ := henvT.2.2 a ty hdef hta
                            exact ⟨ty, v, hta, hv, hm⟩
                          obtain ⟨s1, f1, hm1, hp1, nextArgs, st1, hgather, hargsMask, he1, hs1, hlo1, hme1, hcd1, hef1⟩ :=
                            exec_callArgsGet (funcs := funcs) hnoVal hpos hlm hargVals h1
                          simp only [List.drop_zero] at hgather hs1
                          have ⟨hnextLen, _⟩ := gatherArgs_eq_zipWith hgather
                          have hnextLenP : nextArgs.length = tb.params.length := hnextLen.trans hargsLen
                          -- Match stack zipWith(args) with zipWith(tb.params)
                          have hzipEq : List.zipWith (fun a v => match f.valueTypes[a]? with | some ty => encodeWasmVal ty v | none => .i32 0) args nextArgs =
                              List.zipWith (fun p v => match f.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) tb.params nextArgs := by
                            apply List.ext_getElem?
                            intro k
                            by_cases hk : k < args.length
                            · have hkP : k < tb.params.length := by omega
                              have hkV : k < nextArgs.length := by omega
                              obtain ⟨_, ty, hta, htp⟩ := hargsDef k args[k] tb.params[k]
                                (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkP)
                              simp [List.getElem?_zipWith, List.getElem?_eq_getElem hk,
                                List.getElem?_eq_getElem hkP, List.getElem?_eq_getElem hkV, hta, htp]
                            · simp [List.getElem?_zipWith, List.getElem?_eq_none (by omega : args.length ≤ k),
                                List.getElem?_eq_none (by omega : tb.params.length ≤ k)]
                          have hs1' : st1.stack = (List.zipWith (fun p v => match f.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0)
                              (tb.params.take tb.params.length) nextArgs).reverse ++ [] := by
                            rw [hs1, hst, List.take_length, hzipEq]
                          have hptys : ∀ k p, k < tb.params.length → tb.params[k]? = some p →
                              ∃ ty loc, f.valueTypes[p]? = some ty ∧ fp.valLocals[p]? = some loc ∧
                                loc.toNat < fp.pcLocal.toNat ∧ ∃ cur, st1.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty := by
                            intro k p hk hp
                            have hkA : k < args.length := by omega
                            obtain ⟨_, ty, _, htp⟩ := hargsDef k args[k] p (List.getElem?_eq_getElem hkA) hp
                            obtain ⟨loc, hloc, hlocLt⟩ := hvalLocs p ty htp
                            obtain ⟨cur, hcur, hcurTy⟩ := hlocalTys loc ty p htp hloc
                            exact ⟨ty, loc, htp, hloc, hlocLt, cur, by rw [hlo1]; exact hcur, hcurTy⟩
                          have hvalsMaskP : ∀ k p v, k < tb.params.length → tb.params[k]? = some p → nextArgs[k]? = some v →
                              ∃ ty, f.valueTypes[p]? = some ty ∧ maskVal ty v = v := by
                            intro k p v hk hp hv
                            have hkA : k < args.length := by omega
                            obtain ⟨_, ty, hta, htp⟩ := hargsDef k args[k] p (List.getElem?_eq_getElem hkA) hp
                            obtain ⟨ty', hta', hvm⟩ := hargsMask k args[k] v (by simp [List.getElem?_eq_getElem hkA]) hv
                            rw [hta] at hta'; cases hta'; exact ⟨ty, htp, hvm⟩
                          have hdistinct : ∀ i j pi pj li lj, i < j → j < tb.params.length →
                              tb.params[i]? = some pi → tb.params[j]? = some pj →
                              valLoc fp pi = some li → valLoc fp pj = some lj → li ≠ lj :=
                            fun i j pi pj li lj hij _ hpi hpj hli hlj =>
                              blockParamsDistinctLocals_spec hdistOk i j (Nat.zero_le _) hij pi pj li lj hpi hpj hli hlj
                          obtain ⟨s2, f2, hm2, hp2, st2, he2, hs2, hlen2, hme2, hcd2, hef2, hset2, hkeep2⟩ :=
                            exec_edgeSetsRev (funcs := funcs) hnoVal (by rw [hlo1]; exact hpcLt) hm1.2.1
                              hdistinct hptys hnextLenP hvalsMaskP (Nat.le_refl _) hs1' h2
                          obtain ⟨s3, hm3, hp3, st3, he3, hs3, hlo3, hme3, hcd3, hef3⟩ :=
                            exec_i32Const (funcs := funcs) h3
                          obtain ⟨pcCur, hpcCurSome, hpcCurTy⟩ := hpcCur
                          have hpcCur3 : st3.locals[fp.pcLocal.toNat]? = some pcCur := by
                            rw [hlo3, hkeep2 fp.pcLocal.toNat (fun k p l hk hp hl => by
                              obtain ⟨_, loc', _, hvl', hlt', _⟩ := hptys k p hk hp
                              rw [hl] at hvl'; cases hvl'; omega), hlo1]
                            exact hpcCurSome
                          obtain ⟨s4, hm4, hp4, st4, he4, hs4, hlo4, hme4, hcd4, hef4⟩ :=
                            exec_localSet (funcs := funcs) (by rw [hs3, hs2]) hpcCur3 (by rw [hpcCurTy]; rfl) h4
                          have hbr : execSInstrs funcs 2 st4 [.plain (.br expectedBrDepth)] =
                              .br expectedBrDepth.toNat { st4 with steps := st4.steps + 1 } := by
                            rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; rfl
                          have he14 := execSInstrs_append_next
                            (execSInstrs_append_next
                              (execSInstrs_append_next he1 he2 (by simp)) he3 (by simp)) he4 (by simp)
                          have heAll := execSInstrs_append_next he14 hbr (by simp)
                          -- Wait: heAll needs execSInstrs_append_next for .next ++ .br! Use fuel_mono + append_next? No, inline via execSInstrs_append_br!
                          have hbind : ∃ nextEnv, bindParams f.valueTypes.length f.valueTypes tb.params nextArgs = .ok nextEnv := by
                            have hgoEx : ∀ (ps : List Nat) (vs : List UInt64) (acc : List UInt64),
                                ps.length = vs.length → acc.length = f.valueTypes.length →
                                (∀ p ∈ ps, p < f.valueTypes.length) →
                                ∃ out, bindParams.go f.valueTypes ps vs acc = .ok out := by
                              intro ps; induction ps with
                              | nil =>
                                  intro vs acc hlen _ _
                                  cases vs with | nil => exact ⟨acc, rfl⟩ | cons _ _ => simp at hlen
                              | cons p ps ih =>
                                  intro vs acc hlen hacc hlt
                                  cases vs with
                                  | nil => simp at hlen
                                  | cons v vs =>
                                      have hpLt := hlt p (by simp)
                                      have hty : ∃ ty, f.valueTypes[p]? = some ty :=
                                        ⟨f.valueTypes[p]'hpLt, List.getElem?_eq_getElem hpLt⟩
                                      obtain ⟨ty, hty⟩ := hty
                                      simp only [bindParams.go, show p < acc.length by omega, ↓reduceIte, hty]
                                      exact ih vs _ (by simpa using hlen) (by rw [List.length_set, hacc])
                                        (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
                            unfold bindParams
                            simp only [hnextLenP.symm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                            exact hgoEx tb.params nextArgs _ hnextLenP.symm (by simp) htbParamsLt
                          obtain ⟨nextEnv, hbindEq⟩ := hbind
                          obtain ⟨hnextEnvLen, _, hbindGet⟩ := bindParams_spec hbindEq
                          -- Construct hold0 from initBlockHoldingAt
                          have hhold0Ex : ∃ h0, initBlockHoldingAt fp tb.params 0 (List.replicate fp.pcLocal.toNat noVal) = some h0 := by
                            have hgen : ∀ (rem pi : Nat) (cur : List UInt32), rem = tb.params.length - pi → cur.length = fp.pcLocal.toNat →
                                (∀ loc, (∃ k p l, pi ≤ k ∧ k < tb.params.length ∧ tb.params[k]? = some p ∧
                                  valLoc fp p = some l ∧ l.toNat = loc) → cur[loc]? = some noVal) →
                                ∃ h0, initBlockHoldingAt fp tb.params pi cur = some h0 := by
                              intro rem; induction rem with
                              | zero =>
                                  intro pi cur hrem _ _
                                  exact ⟨cur, initBlockHoldingAt_step_none (List.getElem?_eq_none_iff.mpr (by omega))⟩
                              | succ rem ihr =>
                                  intro pi cur hrem hclen hfresh
                                  have hpiLt : pi < tb.params.length := by omega
                                  have hp := List.getElem?_eq_getElem hpiLt
                                  obtain ⟨ty, loc, _, hvl, hlt, _⟩ := hptys pi tb.params[pi] hpiLt hp
                                  have hno := hfresh loc.toNat ⟨pi, tb.params[pi], loc, Nat.le_refl _, hpiLt, hp, hvl, rfl⟩
                                  rw [initBlockHoldingAt_step_some hp]
                                  simp only [valLoc, hvl, hno, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                                  apply ihr (pi + 1) _ (by omega) (by rw [List.length_set, hclen])
                                  intro loc' ⟨k, p, l, hkge, hklt, hpk, hvlk, hlocEq⟩
                                  have hlocNe : loc.toNat ≠ loc' := fun hc => by
                                    have := hdistinct pi k tb.params[pi] p loc l (by omega) hklt hp hpk hvl hvlk
                                    exact this (u32_eq_of_toNat (by omega))
                                  rw [List.getElem?_set_ne hlocNe]
                                  exact hfresh loc' ⟨k, p, l, by omega, hklt, hpk, hvlk, hlocEq⟩
                            exact hgen tb.params.length 0 _ (by omega) (List.length_replicate) (fun loc ⟨k, p, l, _, hklt, hpk, hvlk, hlocEq⟩ => by
                              obtain ⟨_, loc', _, hvl', hlt', _⟩ := hptys k p hklt hpk
                              unfold valLoc at hvlk; rw [hvlk] at hvl'; cases hvl'
                              rw [List.getElem?_replicate]; simp [show loc < fp.pcLocal.toNat by omega])
                          obtain ⟨hold0, hhold0Eq⟩ := hhold0Ex
                          obtain ⟨hhold0Len, hhold0Spec⟩ := initBlockHolding_entry_spec hhold0Eq
                          let defB0 : List Bool := (List.range f.valueTypes.length).map (fun i => tb.params.contains i)
                          have hdefB0Len : defB0.length = f.valueTypes.length := by simp [defB0]
                          have hdefB0Mem : ∀ p, p ∈ tb.params → defB0[p]? = some true := fun p hp => by
                            have hplt := htbParamsLt p hp
                            simp [defB0, List.getElem?_map, List.getElem?_range hplt, List.contains_eq_mem, hp]
                          have hEnvT0 : EnvTyped f defB0 nextEnv := by
                            refine ⟨hnextEnvLen, hdefB0Len, fun id ty hdef hty => ?_⟩
                            have hidLt := (List.getElem?_eq_some_iff.mp hty).1
                            simp [defB0, List.getElem?_map, List.getElem?_range hidLt, List.contains_eq_mem] at hdef
                            obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hdef
                            have hkvLt : k < nextArgs.length := by omega
                            let v := nextArgs[k]'hkvLt
                            have hv : nextArgs[k]? = some v := List.getElem?_eq_getElem hkvLt
                            have ⟨_, hty', hvm⟩ := hvalsMaskP k id v hk (by rw [List.getElem?_eq_getElem hk, hkeq]) hv
                            rw [hty] at hty'; cases hty'
                            refine ⟨maskVal ty v, hbindGet htbNodup k id v ty (by rw [List.getElem?_eq_getElem hk, hkeq]) hv hty, ?_⟩
                            exact maskVal_idemp ty v
                          have hlm0 : LocalsMatch f fp defB0 hold0 nextEnv { st4 with steps := st4.steps + 1 }.locals := by
                            refine ⟨hhold0Len, by rw [hlo4, List.length_set, hlo3, hlen2, hlo1]; exact hpcLt, ?_⟩
                            intro loc hv hget hne
                            obtain ⟨k, pk, lk, hklt, hpk, hvlk, hlkEq, rfl⟩ := hhold0Spec loc hv hget hne
                            have hpkLt := htbParamsLt pk (List.mem_of_getElem? hpk)
                            have hpkNat : (UInt32.ofNat pk).toNat = pk :=
                              Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hpkLt hnoVal) noVal.toBitVec.isLt)
                            have hkV : k < nextArgs.length := by omega
                            let v := nextArgs[k]'hkV
                            have hv : nextArgs[k]? = some v := List.getElem?_eq_getElem hkV
                            obtain ⟨ty, _, hty, hvl', hlkLt, _⟩ := hptys k pk hklt hpk
                            unfold valLoc at hvlk; rw [hvlk] at hvl'; cases hvl'
                            obtain ⟨ty', hty', hvm⟩ := hvalsMaskP k pk v hklt hpk hv
                            rw [hty] at hty'; cases hty'
                            refine ⟨ty, v, by rw [hpkNat]; exact hty,
                              by rw [hpkNat]; exact hdefB0Mem pk (List.mem_of_getElem? hpk),
                              by rw [hpkNat]; rw [← hvm]; exact hbindGet htbNodup k pk v ty hpk hv hty,
                              hvm, ?_, ?_⟩
                            · dsimp only
                              rw [hlo4, List.getElem?_set_ne (by omega), hlo3, ← hlkEq]
                              exact hset2 k pk ty v lk hklt hpk hty hv hvlk
                            · rw [hpkNat, hvlk, ← hlkEq]
                              exact congrArg some (u32_eq_of_toNat (by exact Nat.mod_eq_of_lt lk.toBitVec.isLt)).symm
                          refine ⟨s1 ++ s2 ++ s3 ++ s4 ++ [.br expectedBrDepth], f1 + f2 + 2 + 2 + 2,
                            ((((hm1.trans hm2).trans hm3).trans hm4).trans (MatchesAt_of_expectInstr h5)),
                            IsPlain_append (IsPlain_append (IsPlain_append (IsPlain_append hp1 hp2) hp3) hp4) (by simp [IsPlain]),
                            nextArgs, nextEnv, hold0, defB0, { st4 with steps := st4.steps + 1 },
                            hgather, hbindEq, hhold0Eq,
                            ⟨hdefB0Len, hdefB0Mem, rfl⟩,
                            hEnvT0, hlm0, ?_, ?_, hs4, ((hme4.trans hme3).trans hme2).trans hme1,
                            ((hcd4.trans hcd3).trans hcd2).trans hcd1,
                            ((hef4.trans hef3).trans hef2).trans hef1, ?_⟩
                          · intro loc ty id hty hvl
                            obtain ⟨loc', hvl', hlocLt'⟩ := hvalLocs id ty hty
                            rw [hvl] at hvl'; cases hvl'
                            dsimp only; rw [hlo4, List.getElem?_set_ne (by omega), hlo3]
                            by_cases hmemP : ∃ k pk l, k < tb.params.length ∧ tb.params[k]? = some pk ∧ valLoc fp pk = some l ∧ l.toNat = loc.toNat
                            · obtain ⟨k, pk, lk, hklt, hpk, hvlk, hlkEq⟩ := hmemP
                              obtain ⟨pty, ploc, hpty, hploc, _, pcur, hpcur, hpcurTy⟩ := hptys k pk hklt hpk
                              unfold valLoc at hvlk; rw [hvlk] at hploc; cases hploc
                              have hkvLt : k < nextArgs.length := by omega
                              let v := nextArgs[k]'hkvLt
                              have hv : nextArgs[k]? = some v := List.getElem?_eq_getElem hkvLt
                              obtain ⟨cur0, hcur0, hcur0Ty⟩ := hlocalTys loc ty id hty hvl
                              rw [hlo1, hlkEq, hcur0] at hpcur; cases hpcur
                              have htyEq : wasmValType pty = wasmValType ty := hpcurTy.symm.trans hcur0Ty
                              refine ⟨encodeWasmVal pty v, ?_, ?_⟩
                              · rw [← hlkEq]; exact hset2 k pk pty v lk hklt hpk hpty hv hvlk
                              · rw [wasmVal_ty_encodeWasmVal, htyEq]
                            · obtain ⟨cur0, hcur0, hcur0Ty⟩ := hlocalTys loc ty id hty hvl
                              refine ⟨cur0, ?_, hcur0Ty⟩
                              rw [hkeep2 loc.toNat (fun k p l hk hp hl h => hmemP ⟨k, p, l, hk, hp, hl, h⟩), hlo1]
                              exact hcur0
                          · dsimp only; rw [hlo4, List.getElem?_set_self (by rw [hlo3, hlen2, hlo1]; exact hpcLt)]
                          · simpa [List.map_append, List.append_assoc] using heAll


/-! ### Section 7 (Tail): `exec_oneIrInstr`, `exec_blockInstrs`, `CompiledFunc`, `evalV2Core_sim_wasm`, and Gate 2 Soundness Theorems -/

private theorem exec_edgeTransfer_defB_eq {n : Nat} {ps : List Nat} {g0 g1 b1 : List Bool}
    (hg0 : g0.length = n)
    (h : validateBlockParams n ps g0 (List.replicate n false) = some (g1, b1)) :
    b1 = (List.range n).map (fun i => ps.contains i) := by
  obtain ⟨_, hb1, _, _, hmem, hnot⟩ := validateBlockParams_spec hg0 (by simp)
    (fun id hid => by rw [List.getElem?_replicate] at hid; split at hid <;> cases hid) h
  apply List.ext_getElem?; intro id
  by_cases hlt : id < n
  · simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some, List.contains_eq_mem]
    by_cases hm : id ∈ ps
    · simp [hm, (hmem id hm).2.1]
    · simp [hm, (hnot id hm).1, hlt]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

private theorem exec_call_step {funcs : List FuncInstance} {fidx : UInt32}
    {fn : FuncInstance} {callArgsEnc : List WasmVal} {srest : List WasmVal}
    {st calleeRetSt : ExecState} {rv : WasmVal} {rt : ValType} {fcallee : Nat}
    (hfn : funcs[fidx.toNat]? = some fn)
    (hargsLen : callArgsEnc.length = fn.funcType.params.length)
    (hargsTy : argsMatchTypes callArgsEnc fn.funcType.params = true)
    (hs : st.stack = callArgsEnc.reverse ++ srest)
    (hres : fn.funcType.results = [rt])
    (hrvTy : rv.ty = rt)
    (hcall : execSInstrs funcs fcallee
      { stack := [], locals := callArgsEnc ++ fn.extraLocalTypes.map WasmVal.zero,
        mem := st.mem, ctrlDepth := st.ctrlDepth + 1,
        peakStack := st.peakStack, peakCtrl := max st.peakCtrl (st.ctrlDepth + 1),
        steps := st.steps + 1, effects := st.effects }
      fn.body = .ret rv calleeRetSt) :
    ∃ st', execSInstrs funcs (fcallee + 1) st [.plain (.call fidx)] = .next st' ∧
      st'.stack = rv :: srest ∧ st'.locals = st.locals ∧
      st'.mem = calleeRetSt.mem ∧ st'.ctrlDepth = st.ctrlDepth ∧
      st'.effects = calleeRetSt.effects := by
  have hpop : popArgs fn.funcType.params.length st.stack [] = some (callArgsEnc, srest) := by
    rw [hs, ← hargsLen]; exact popArgs_reverse_append callArgsEnc srest
  let st' : ExecState := ExecState.mk (rv :: srest) st.locals calleeRetSt.mem st.ctrlDepth
    (max calleeRetSt.peakStack (rv :: srest).length) calleeRetSt.peakCtrl calleeRetSt.steps calleeRetSt.effects
  refine ⟨st', ?_, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [execSInstrs]
  rw [hfn]; dsimp only; rw [hpop]; simp only [hargsTy, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hcall, hres]; simp only [hrvTy, beq_self_eq_true, ↓reduceIte]
  cases fcallee with
  | zero => simp [execSInstrs] at hcall
  | succ _ => rfl

private theorem exec_call_step_trap {funcs : List FuncInstance} {fidx : UInt32}
    {fn : FuncInstance} {callArgsEnc : List WasmVal} {srest : List WasmVal}
    {st : ExecState} {reason : TrapReason} {fcallee : Nat}
    (hfn : funcs[fidx.toNat]? = some fn)
    (hargsLen : callArgsEnc.length = fn.funcType.params.length)
    (hargsTy : argsMatchTypes callArgsEnc fn.funcType.params = true)
    (hs : st.stack = callArgsEnc.reverse ++ srest)
    (hcall : execSInstrs funcs fcallee
      { stack := [], locals := callArgsEnc ++ fn.extraLocalTypes.map WasmVal.zero,
        mem := st.mem, ctrlDepth := st.ctrlDepth + 1,
        peakStack := st.peakStack, peakCtrl := max st.peakCtrl (st.ctrlDepth + 1),
        steps := st.steps + 1, effects := st.effects }
      fn.body = .trap reason) :
    execSInstrs funcs (fcallee + 1) st [.plain (.call fidx)] = .trap reason := by
  have hpop : popArgs fn.funcType.params.length st.stack [] = some (callArgsEnc, srest) := by
    rw [hs, ← hargsLen]; exact popArgs_reverse_append callArgsEnc srest
  rw [execSInstrs]; dsimp only
  rw [hfn]; dsimp only; rw [hpop]; simp only [hargsTy, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hcall]

private theorem exec_instrs_step_noncall {funcs : List FuncInstance} {opt : ModuleV2}
    {f : FunctionV2} {fp : WasmV2FuncPlan}
    {defG defB defG1 defB1 : List Bool} {hold hold1 : List UInt32} {env : List UInt64}
    {body : List Instr} {pos np : Nat} {ins : InstrV2} {rest : List InstrV2}
    {funcIdx blockIdx fuel : Nat} {mem : List UInt8} {st : ExecState}
    {res : Except EvalErrorV2 (UInt64 × List UInt8 × Nat)}
    (hmemLe : opt.memSize ≤ 4294967296)
    (hmemLen : mem.length = opt.memSize)
    (hpad : st.mem = if opt.memSize == 0 then none else some (padMem opt.memSize mem))
    (hnoVal : f.valueTypes.length < noVal.toNat)
    (_hpos : pos ≤ body.length)
    (hst : st.stack = [])
    (hsub : SubDef defB defG)
    (henvT : EnvTyped f defB env)
    (hlm : LocalsMatch f fp defB hold env st.locals)
    (hlocalTys : ∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
      ∃ (cur : WasmVal), st.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty)
    (hvalLocs : ∀ (id : Nat) (ty : IntTy), f.valueTypes[id]? = some ty →
      ∃ (loc : UInt32), fp.valLocals[id]? = some loc ∧ loc.toNat < fp.pcLocal.toNat)
    (hvalIns : validateBlockInstrs opt f [ins] defG defB = some (defG1, defB1))
    (hchkIns : checkOneIrInstr opt f fp hold body pos ins = some (np, hold1))
    (hnotCall : ∀ d c a, ins ≠ .call d c a)
    (heval : evalV2Core opt fuel mem (.instrs funcIdx blockIdx (ins :: rest) env) = res)
    (hnotMis : ∀ e, res = .error e → e = .trapped) :
    ∃ seg wfuel, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ∃ st' mem' env',
        mem'.length = opt.memSize ∧
        st'.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize mem')) ∧
        st'.stack = [] ∧ st'.ctrlDepth = st.ctrlDepth ∧ st'.effects = st.effects ∧
        SubDef defB1 defG1 ∧
        EnvTyped f defB1 env' ∧
        LocalsMatch f fp defB1 hold1 env' st'.locals ∧
        (∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
          ∃ (cur : WasmVal), st'.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty) ∧
        st'.locals[fp.pcLocal.toNat]? = st.locals[fp.pcLocal.toNat]? ∧
        execSInstrs funcs wfuel st (seg.map .plain) = .next st' ∧
        evalV2Core opt fuel mem' (.instrs funcIdx blockIdx rest env') = res := by
  have hn : defG.length = f.valueTypes.length ∧ defB.length = f.valueTypes.length := by
    unfold validateBlockInstrs at hvalIns; dsimp only at hvalIns
    split at hvalIns; · cases hvalIns
    rename_i hne
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hne
    exact hne
  have hsubSet : ∀ dst, dst < f.valueTypes.length → SubDef (defB.set dst true) (defG.set dst true) :=
    fun dst hlt id hid => by
      by_cases heq : id = dst
      · subst heq; rw [List.getElem?_set_self (by omega)]
      · rw [List.getElem?_set_ne (Ne.symm heq)] at hid ⊢; exact hsub id hid
  cases ins with
  | const dst ty val =>
      unfold validateBlockInstrs at hvalIns; simp only [hn.1, hn.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hvalIns
      cases hgd : defG[dst]? with
      | none => simp [hgd] at hvalIns
      | some gv =>
          cases gv with
          | true => simp [hgd] at hvalIns
          | false =>
              simp only [hgd] at hvalIns
              cases hdt : f.valueTypes[dst]? with
              | none => simp [hdt] at hvalIns
              | some dt =>
                  simp only [hdt] at hvalIns
                  by_cases htyEq : (dt == ty) = true
                  · simp only [htyEq, ↓reduceIte, validateBlockInstrs] at hvalIns; cases hvalIns
                    have hdtEq : dt = ty := beq_iff_eq.mp htyEq; subst hdtEq
                    unfold checkOneIrInstr at hchkIns
                    cases hvl : valLoc fp dst with
                    | none => simp [hvl] at hchkIns
                    | some dLoc =>
                        simp only [hvl] at hchkIns
                        obtain ⟨dCur, hdCur, hdCurTy⟩ := hlocalTys dLoc dt dst hdt hvl
                        have hdstLt : dst < f.valueTypes.length := (List.getElem?_eq_some_iff.mp hdt).1
                        have hmv := maskVal_idemp dt val
                        have hstep : ∃ s1 p1, MatchesAt body pos p1 s1 ∧ (∀ i ∈ s1, IsPlain i) ∧
                            ∃ st1, execSInstrs funcs 2 st (s1.map .plain) = .next st1 ∧
                              st1.stack = encodeWasmVal dt (maskVal dt val) :: [] ∧
                              st1.locals = st.locals ∧ st1.mem = st.mem ∧ st1.ctrlDepth = st.ctrlDepth ∧
                              st1.effects = st.effects ∧ expectLocalSet body p1 dLoc = some np ∧
                              setHolding hold dLoc (UInt32.ofNat dst) = some hold1 := by
                          by_cases h64 : dt.is64 = true
                          · simp only [h64, ↓reduceIte] at hchkIns
                            cases hc : expectI64Const body pos (maskVal dt val) with
                            | none => simp [hc] at hchkIns
                            | some p1 =>
                                simp only [hc] at hchkIns
                                cases hs : expectLocalSet body p1 dLoc with
                                | none => simp [hs] at hchkIns
                                | some p2 =>
                                    simp only [hs] at hchkIns
                                    cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                                    | none => simp [hsh] at hchkIns
                                    | some hh =>
                                        simp only [hsh] at hchkIns; cases hchkIns
                                        obtain ⟨s1, hm1, hp1, st1, he1, hs1, hlo1, hme1, hcd1, hef1⟩ :=
                                          exec_i64Const (funcs := funcs) hc
                                        exact ⟨s1, p1, hm1, hp1, st1, he1, by rw [hs1, hst]; simp [encodeWasmVal, h64],
                                          hlo1, hme1, hcd1, hef1, hs, rfl⟩
                          · have h32 : dt.is64 = false := by cases h' : dt.is64 <;> simp_all
                            simp only [h32, Bool.false_eq_true, ↓reduceIte] at hchkIns
                            cases hc : expectI32Const body pos (maskVal dt val).toUInt32 with
                            | none => simp [hc] at hchkIns
                            | some p1 =>
                                simp only [hc] at hchkIns
                                cases hs : expectLocalSet body p1 dLoc with
                                | none => simp [hs] at hchkIns
                                | some p2 =>
                                    simp only [hs] at hchkIns
                                    cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                                    | none => simp [hsh] at hchkIns
                                    | some hh =>
                                        simp only [hsh] at hchkIns; cases hchkIns
                                        obtain ⟨s1, hm1, hp1, st1, he1, hs1, hlo1, hme1, hcd1, hef1⟩ :=
                                          exec_i32Const (funcs := funcs) hc
                                        exact ⟨s1, p1, hm1, hp1, st1, he1, by rw [hs1, hst]; simp [encodeWasmVal, h32],
                                          hlo1, hme1, hcd1, hef1, hs, rfl⟩
                        obtain ⟨s1, p1, hm1, hp1, st1, he1, hs1, hlo1, hme1, hcd1, hef1, hset, hsh⟩ := hstep
                        obtain ⟨s2, hm2, hp2, st2, he2, hs2, hlo2, hme2, hcd2, hef2⟩ :=
                          exec_localSet (funcs := funcs) hs1 (by rw [hlo1]; exact hdCur)
                            (by rw [hdCurTy]; cases dt <;> rfl) hset
                        have heval' : evalV2Core opt fuel mem (.instrs funcIdx blockIdx rest (env.set dst (maskVal dt val))) = res := by
                          simpa [evalV2Core, show dst < env.length by rw [henvT.1]; exact hdstLt] using heval
                        refine ⟨s1 ++ s2, _, hm1.trans hm2, IsPlain_append hp1 hp2,
                          st2, mem, env.set dst (maskVal dt val), hmemLen,
                          by rw [hme2, hme1, hpad], hs2, hcd2.trans hcd1, hef2.trans hef1,
                          hsubSet dst hdstLt, EnvTyped_set henvT hdt hmv,
                          (by rw [hlo2, hlo1]; exact LocalsMatch_set hnoVal (by rw [henvT.1]; exact hdstLt) (by rw [hn.2]; exact hdstLt) hsub hgd hdt hvl hmv hsh hlm),
                          fun loc ty' id hty' hvl' => by
                            obtain ⟨c', hc', hct'⟩ := hlocalTys loc ty' id hty' hvl'
                            by_cases heq : loc.toNat = dLoc.toNat
                            · refine ⟨encodeWasmVal dt (maskVal dt val), ?_, ?_⟩
                              · rw [hlo2, hlo1, heq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hdCur).1]
                              · have hce : c' = dCur := by rw [heq, hdCur] at hc'; cases hc'; rfl
                                rw [← hct', hce, hdCurTy]; cases dt <;> rfl
                            · exact ⟨c', by rw [hlo2, hlo1, List.getElem?_set_ne (Ne.symm heq)]; exact hc', hct'⟩,
                          by obtain ⟨loc', hvl', hlt'⟩ := hvalLocs dst dt hdt; unfold valLoc at hvl; rw [hvl] at hvl'; cases hvl'; rw [hlo2, hlo1, List.getElem?_set_ne (by omega)],
                          by simpa [List.map_append] using execSInstrs_append_next he1 he2 (by simp), heval'⟩
                  · simp [htyEq] at hvalIns
  | copy dst src =>
      unfold validateBlockInstrs at hvalIns; simp only [hn.1, hn.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hvalIns
      cases hgd : defG[dst]? with
      | none => simp [hgd] at hvalIns
      | some gv =>
          cases gv with
          | true => simp [hgd] at hvalIns
          | false =>
              simp only [hgd] at hvalIns
              cases hbs : defB[src]? with
              | none => simp [hbs] at hvalIns
              | some bv =>
                  cases bv with
                  | false => simp [hbs] at hvalIns
                  | true =>
                      simp only [hbs] at hvalIns
                      cases hdt : f.valueTypes[dst]? with
                      | none => simp [hdt] at hvalIns
                      | some dt =>
                          simp only [hdt] at hvalIns
                          cases hstTy : f.valueTypes[src]? with
                          | none => simp [hstTy] at hvalIns
                          | some sTy =>
                              simp only [hstTy] at hvalIns
                              by_cases htyEq : (dt == sTy) = true
                              · simp only [htyEq, ↓reduceIte, validateBlockInstrs] at hvalIns; cases hvalIns
                                have : dt = sTy := beq_iff_eq.mp htyEq; subst this
                                unfold checkOneIrInstr at hchkIns
                                cases hch : checkHolding hold fp src with
                                | none => simp [hch] at hchkIns
                                | some sLoc =>
                                    simp only [hch] at hchkIns
                                    cases hvl : valLoc fp dst with
                                    | none => simp [hvl] at hchkIns
                                    | some dLoc =>
                                        simp only [hvl] at hchkIns
                                        cases hg : expectLocalGet body pos sLoc with
                                        | none => simp [hg] at hchkIns
                                        | some p1 =>
                                            simp only [hg] at hchkIns
                                            cases hs : expectLocalSet body p1 dLoc with
                                            | none => simp [hs] at hchkIns
                                            | some p2 =>
                                                simp only [hs] at hchkIns
                                                cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                                                | none => simp [hsh] at hchkIns
                                                | some hh =>
                                                    simp only [hsh] at hchkIns; cases hchkIns
                                                    obtain ⟨sv, hsv, hsmask, hsLoc⟩ := LocalsMatch_lookup hnoVal hlm hch hstTy
                                                    obtain ⟨dCur, hdCur, hdCurTy⟩ := hlocalTys dLoc dt dst hdt hvl
                                                    have hdstLt := (List.getElem?_eq_some_iff.mp hdt).1
                                                    obtain ⟨s1, hm1, hp1, st1, he1, hs1, hlo1, hme1, hcd1, hef1⟩ :=
                                                      exec_localGet (funcs := funcs) hsLoc hg
                                                    obtain ⟨s2, hm2, hp2, st2, he2, hs2, hlo2, hme2, hcd2, hef2⟩ :=
                                                      exec_localSet (funcs := funcs) (by rw [hs1, hst]) (by rw [hlo1]; exact hdCur)
                                                        (by rw [hdCurTy]; cases dt <;> rfl) hs
                                                    have heval' : evalV2Core opt fuel mem (.instrs funcIdx blockIdx rest (env.set dst sv)) = res := by
                                                      simpa [evalV2Core, hsv, show dst < env.length by rw [henvT.1]; exact hdstLt] using heval
                                                    refine ⟨s1 ++ s2, _, hm1.trans hm2, IsPlain_append hp1 hp2,
                                                      st2, mem, env.set dst sv, hmemLen,
                                                      by rw [hme2, hme1, hpad], hs2, hcd2.trans hcd1, hef2.trans hef1,
                                                      hsubSet dst hdstLt, EnvTyped_set henvT hdt hsmask,
                                                      (by rw [hlo2, hlo1]; exact LocalsMatch_set hnoVal (by rw [henvT.1]; exact hdstLt) (by rw [hn.2]; exact hdstLt) hsub hgd hdt hvl hsmask hsh hlm),
                                                      fun loc ty' id hty' hvl' => by
                                                        obtain ⟨c', hc', hct'⟩ := hlocalTys loc ty' id hty' hvl'
                                                        by_cases heq : loc.toNat = dLoc.toNat
                                                        · refine ⟨encodeWasmVal dt sv, ?_, ?_⟩
                                                          · rw [hlo2, hlo1, heq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hdCur).1]
                                                          · have hce : c' = dCur := by rw [heq, hdCur] at hc'; cases hc'; rfl
                                                            rw [← hct', hce, hdCurTy]; cases dt <;> rfl
                                                        · exact ⟨c', by rw [hlo2, hlo1, List.getElem?_set_ne (Ne.symm heq)]; exact hc', hct'⟩,
                                                      by obtain ⟨loc', hvl', hlt'⟩ := hvalLocs dst dt hdt; unfold valLoc at hvl; rw [hvl] at hvl'; cases hvl'; rw [hlo2, hlo1, List.getElem?_set_ne (by omega)],
                                                      by simpa [List.map_append] using execSInstrs_append_next he1 he2 (by simp), heval'⟩
                              · simp [htyEq] at hvalIns
  | binary dst op opTy lhs rhs =>
      unfold validateBlockInstrs at hvalIns; simp only [hn.1, hn.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hvalIns
      cases hgd : defG[dst]? with
      | none => simp [hgd] at hvalIns
      | some gv =>
          cases gv with
          | true => simp [hgd] at hvalIns
          | false =>
              simp only [hgd] at hvalIns
              cases hbl : defB[lhs]? with
              | none => simp [hbl] at hvalIns
              | some blv =>
                  cases blv with
                  | false => simp [hbl] at hvalIns
                  | true =>
                      simp only [hbl] at hvalIns
                      cases hbr : defB[rhs]? with
                      | none => simp [hbr] at hvalIns
                      | some brv =>
                          cases brv with
                          | false => simp [hbr] at hvalIns
                          | true =>
                              simp only [hbr] at hvalIns
                              cases hdt : f.valueTypes[dst]? with
                              | none => simp [hdt] at hvalIns
                              | some dt =>
                                  simp only [hdt] at hvalIns
                                  cases hlt : f.valueTypes[lhs]? with
                                  | none => simp [hlt] at hvalIns
                                  | some lt =>
                                      simp only [hlt] at hvalIns
                                      cases hrt : f.valueTypes[rhs]? with
                                      | none => simp [hrt] at hvalIns
                                      | some rt =>
                                          simp only [hrt] at hvalIns
                                          by_cases hok : (lt == opTy && rt == opTy && dt == op.resultTy opTy) = true
                                          · simp only [hok, ↓reduceIte, validateBlockInstrs] at hvalIns; cases hvalIns
                                            simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                            rcases hok with ⟨⟨rfl, rfl⟩, rfl⟩
                                            unfold checkOneIrInstr at hchkIns
                                            cases hcl : checkHolding hold fp lhs with
                                            | none => simp [hcl] at hchkIns
                                            | some lLoc =>
                                                simp only [hcl] at hchkIns
                                                cases hcr : checkHolding hold fp rhs with
                                                | none => simp [hcr] at hchkIns
                                                | some rLoc =>
                                                    simp only [hcr] at hchkIns
                                                    cases hvl : valLoc fp dst with
                                                    | none => simp [hvl] at hchkIns
                                                    | some dLoc =>
                                                        simp only [hvl] at hchkIns
                                                        cases hbo : checkBinaryOps body pos lLoc rLoc op rt with
                                                        | none => simp [hbo] at hchkIns
                                                        | some p1 =>
                                                            simp only [hbo] at hchkIns
                                                            cases hs : expectLocalSet body p1 dLoc with
                                                            | none => simp [hs] at hchkIns
                                                            | some p2 =>
                                                                simp only [hs] at hchkIns
                                                                cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                                                                | none => simp [hsh] at hchkIns
                                                                | some hh =>
                                                                    simp only [hsh] at hchkIns; cases hchkIns
                                                                    obtain ⟨lv, hlv, hlmask, hlLoc⟩ := LocalsMatch_lookup hnoVal hlm hcl hlt
                                                                    obtain ⟨rv, hrv, hrmask, hrLoc⟩ := LocalsMatch_lookup hnoVal hlm hcr hrt
                                                                    obtain ⟨dCur, hdCur, hdCurTy⟩ := hlocalTys dLoc (op.resultTy rt) dst hdt hvl
                                                                    have hdstLt := (List.getElem?_eq_some_iff.mp hdt).1
                                                                    obtain ⟨s1, f1, hm1, hp1, st1, he1, hs1, hlo1, hme1, hcd1, hef1⟩ :=
                                                                      exec_binary_ops (funcs := funcs) hlmask hrmask hlLoc hrLoc hst hbo
                                                                    obtain ⟨s2, hm2, hp2, st2, he2, hs2, hlo2, hme2, hcd2, hef2⟩ :=
                                                                      exec_localSet (funcs := funcs) hs1 (by rw [hlo1]; exact hdCur)
                                                                        (by rw [hdCurTy]; cases op.resultTy rt <;> rfl) hs
                                                                    have hresMask : maskVal (op.resultTy rt) (evalBinOpV2 op rt lv rv) = evalBinOpV2 op rt lv rv := by
                                                                      have h32_01 : ∀ (p : Prop) [Decidable p], maskVal .u32 (if p then (1 : UInt64) else 0) = if p then 1 else 0 := fun p _ => by by_cases hp : p <;> simp [hp] <;> decide
                                                                      have hfl_zero : ∀ i, i < 64 → ¬(i < rt.bitWidth) → lv.toBitVec.getLsbD i = false := fun i hi hw => by
                                                                        have h := maskVal_bit_lt rt lv i hi; rw [hlmask] at h; rw [h]; simp [hw]
                                                                      have hfr_zero : ∀ i, i < 64 → ¬(i < rt.bitWidth) → rv.toBitVec.getLsbD i = false := fun i hi hw => by
                                                                        have h := maskVal_bit_lt rt rv i hi; rw [hrmask] at h; rw [h]; simp [hw]
                                                                      have hAnd : maskVal rt (lv &&& rv) = lv &&& rv := u64_ext_lsb fun i hi => by
                                                                        rw [maskVal_bit_lt rt _ i hi, UInt64.toBitVec_and, BitVec.getLsbD_and]
                                                                        by_cases hw : i < rt.bitWidth
                                                                        · simp [hw]
                                                                        · simp [hw, hfl_zero i hi hw]
                                                                      have hOr : maskVal rt (lv ||| rv) = lv ||| rv := u64_ext_lsb fun i hi => by
                                                                        rw [maskVal_bit_lt rt _ i hi, UInt64.toBitVec_or, BitVec.getLsbD_or]
                                                                        by_cases hw : i < rt.bitWidth
                                                                        · simp [hw]
                                                                        · simp [hw, hfl_zero i hi hw, hfr_zero i hi hw]
                                                                      have hXor : maskVal rt (lv ^^^ rv) = lv ^^^ rv := u64_ext_lsb fun i hi => by
                                                                        rw [maskVal_bit_lt rt _ i hi, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
                                                                        by_cases hw : i < rt.bitWidth
                                                                        · simp [hw]
                                                                        · simp [hw, hfl_zero i hi hw, hfr_zero i hi hw]
                                                                      cases op with
                                                                      | add | sub | shl | shrU =>
                                                                          dsimp only [BinOpV2.resultTy, BinOpV2.isComparison, evalBinOpV2]
                                                                          exact maskVal_idemp _ _
                                                                      | shrS =>
                                                                          dsimp only [BinOpV2.resultTy, BinOpV2.isComparison, evalBinOpV2]
                                                                          have h32rt : (if rt.is64 = true then rt else rt) = rt := by cases rt.is64 <;> rfl
                                                                          unfold shrSVal; dsimp only
                                                                          change maskVal rt _ = _
                                                                          split
                                                                          · exact maskVal_idemp rt _
                                                                          · split
                                                                            · exact maskVal_idemp rt _
                                                                            · exact maskVal_idemp rt _
                                                                      | and =>
                                                                          dsimp only [BinOpV2.resultTy, BinOpV2.isComparison, evalBinOpV2]
                                                                          rw [hlmask, hrmask]; exact hAnd
                                                                      | or =>
                                                                          dsimp only [BinOpV2.resultTy, BinOpV2.isComparison, evalBinOpV2]
                                                                          rw [hlmask, hrmask]; exact hOr
                                                                      | xor =>
                                                                          dsimp only [BinOpV2.resultTy, BinOpV2.isComparison, evalBinOpV2]
                                                                          rw [hlmask, hrmask]; exact hXor
                                                                      | eq | ne | ltU | leU | gtU | geU | ltS | leS | gtS | geS =>
                                                                          dsimp only [BinOpV2.resultTy, BinOpV2.isComparison, evalBinOpV2]
                                                                          exact h32_01 _
                                                                    have heval' : evalV2Core opt fuel mem (.instrs funcIdx blockIdx rest (env.set dst (evalBinOpV2 op rt lv rv))) = res := by
                                                                      simpa [evalV2Core, hlv, hrv, show dst < env.length by rw [henvT.1]; exact hdstLt] using heval
                                                                    refine ⟨s1 ++ s2, _, hm1.trans hm2, IsPlain_append hp1 hp2,
                                                                      st2, mem, env.set dst (evalBinOpV2 op rt lv rv), hmemLen,
                                                                      by rw [hme2, hme1, hpad], hs2, hcd2.trans hcd1, hef2.trans hef1,
                                                                      hsubSet dst hdstLt, EnvTyped_set henvT hdt hresMask,
                                                                      (by rw [hlo2, hlo1]; exact LocalsMatch_set hnoVal (by rw [henvT.1]; exact hdstLt) (by rw [hn.2]; exact hdstLt) hsub hgd hdt hvl hresMask hsh hlm),
                                                                      fun loc ty' id hty' hvl' => by
                                                                        obtain ⟨c', hc', hct'⟩ := hlocalTys loc ty' id hty' hvl'
                                                                        by_cases heq : loc.toNat = dLoc.toNat
                                                                        · refine ⟨encodeWasmVal (op.resultTy rt) (evalBinOpV2 op rt lv rv), ?_, ?_⟩
                                                                          · rw [hlo2, hlo1, heq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hdCur).1]
                                                                          · have hce : c' = dCur := by rw [heq, hdCur] at hc'; cases hc'; rfl
                                                                            rw [← hct', hce, hdCurTy]; cases op.resultTy rt <;> rfl
                                                                        · exact ⟨c', by rw [hlo2, hlo1, List.getElem?_set_ne (Ne.symm heq)]; exact hc', hct'⟩,
                                                                      by obtain ⟨loc', hvl', hlt'⟩ := hvalLocs dst (op.resultTy rt) hdt; unfold valLoc at hvl; rw [hvl] at hvl'; cases hvl'; rw [hlo2, hlo1, List.getElem?_set_ne (by omega)],
                                                                      by simpa [List.map_append] using execSInstrs_append_next he1 he2 (by simp), heval'⟩
                                          · simp [hok] at hvalIns
  | cast dst op srcTy dstTy src =>
      unfold validateBlockInstrs at hvalIns; simp only [hn.1, hn.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hvalIns
      cases hgd : defG[dst]? with
      | none => simp [hgd] at hvalIns
      | some gv =>
          cases gv with
          | true => simp [hgd] at hvalIns
          | false =>
              simp only [hgd] at hvalIns
              cases hbs : defB[src]? with
              | none => simp [hbs] at hvalIns
              | some bv =>
                  cases bv with
                  | false => simp [hbs] at hvalIns
                  | true =>
                      simp only [hbs] at hvalIns
                      cases hdt : f.valueTypes[dst]? with
                      | none => simp [hdt] at hvalIns
                      | some dt =>
                          simp only [hdt] at hvalIns
                          cases hstTy : f.valueTypes[src]? with
                          | none => simp [hstTy] at hvalIns
                          | some sTy =>
                              simp only [hstTy] at hvalIns
                              by_cases hok : (castOpValid op srcTy dstTy && sTy == srcTy && dt == dstTy) = true
                              · simp only [hok, ↓reduceIte, validateBlockInstrs] at hvalIns; cases hvalIns
                                simp only [Bool.and_eq_true, beq_iff_eq] at hok
                                rcases hok with ⟨⟨_, rfl⟩, rfl⟩
                                unfold checkOneIrInstr at hchkIns
                                cases hcs : checkHolding hold fp src with
                                | none => simp [hcs] at hchkIns
                                | some sLoc =>
                                    simp only [hcs] at hchkIns
                                    cases hvl : valLoc fp dst with
                                    | none => simp [hvl] at hchkIns
                                    | some dLoc =>
                                        simp only [hvl] at hchkIns
                                        cases hco : checkCastOps body pos sLoc op sTy dt with
                                        | none => simp [hco] at hchkIns
                                        | some p1 =>
                                            simp only [hco] at hchkIns
                                            cases hs : expectLocalSet body p1 dLoc with
                                            | none => simp [hs] at hchkIns
                                            | some p2 =>
                                                simp only [hs] at hchkIns
                                                cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                                                | none => simp [hsh] at hchkIns
                                                | some hh =>
                                                    simp only [hsh] at hchkIns; cases hchkIns
                                                    obtain ⟨sv, hsv, hsmask, hsLoc⟩ := LocalsMatch_lookup hnoVal hlm hcs hstTy
                                                    obtain ⟨dCur, hdCur, hdCurTy⟩ := hlocalTys dLoc dt dst hdt hvl
                                                    have hdstLt := (List.getElem?_eq_some_iff.mp hdt).1
                                                    obtain ⟨s1, f1, hm1, hp1, st1, he1, hs1, hlo1, hme1, hcd1, hef1⟩ :=
                                                      exec_cast_ops (funcs := funcs) hsmask hsLoc hst hco
                                                    obtain ⟨s2, hm2, hp2, st2, he2, hs2, hlo2, hme2, hcd2, hef2⟩ :=
                                                      exec_localSet (funcs := funcs) hs1 (by rw [hlo1]; exact hdCur)
                                                        (by rw [hdCurTy]; cases dt <;> rfl) hs
                                                    have hresMask : maskVal dt (evalCastV2 op sTy dt sv) = evalCastV2 op sTy dt sv := by
                                                      cases op <;> simp [evalCastV2, maskVal_idemp]
                                                    have heval' : evalV2Core opt fuel mem (.instrs funcIdx blockIdx rest (env.set dst (evalCastV2 op sTy dt sv))) = res := by
                                                      simpa [evalV2Core, hsv, show dst < env.length by rw [henvT.1]; exact hdstLt] using heval
                                                    refine ⟨s1 ++ s2, _, hm1.trans hm2, IsPlain_append hp1 hp2,
                                                      st2, mem, env.set dst (evalCastV2 op sTy dt sv), hmemLen,
                                                      by rw [hme2, hme1, hpad], hs2, hcd2.trans hcd1, hef2.trans hef1,
                                                      hsubSet dst hdstLt, EnvTyped_set henvT hdt hresMask,
                                                      (by rw [hlo2, hlo1]; exact LocalsMatch_set hnoVal (by rw [henvT.1]; exact hdstLt) (by rw [hn.2]; exact hdstLt) hsub hgd hdt hvl hresMask hsh hlm),
                                                      fun loc ty' id hty' hvl' => by
                                                        obtain ⟨c', hc', hct'⟩ := hlocalTys loc ty' id hty' hvl'
                                                        by_cases heq : loc.toNat = dLoc.toNat
                                                        · refine ⟨encodeWasmVal dt (evalCastV2 op sTy dt sv), ?_, ?_⟩
                                                          · rw [hlo2, hlo1, heq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hdCur).1]
                                                          · have hce : c' = dCur := by rw [heq, hdCur] at hc'; cases hc'; rfl
                                                            rw [← hct', hce, hdCurTy]; cases dt <;> rfl
                                                        · exact ⟨c', by rw [hlo2, hlo1, List.getElem?_set_ne (Ne.symm heq)]; exact hc', hct'⟩,
                                                      by obtain ⟨loc', hvl', hlt'⟩ := hvalLocs dst dt hdt; unfold valLoc at hvl; rw [hvl] at hvl'; cases hvl'; rw [hlo2, hlo1, List.getElem?_set_ne (by omega)],
                                                      by simpa [List.map_append] using execSInstrs_append_next he1 he2 (by simp), heval'⟩
                              · simp [hok] at hvalIns
  | load dst width signed dstTy addr =>
      unfold validateBlockInstrs at hvalIns; simp only [hn.1, hn.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hvalIns
      by_cases hmz : (opt.memSize == 0) = true
      · simp [hmz] at hvalIns
      · simp only [hmz, Bool.false_eq_true, ↓reduceIte] at hvalIns
        cases hgd : defG[dst]? with
        | none => simp [hgd] at hvalIns
        | some gv =>
            cases gv with
            | true => simp [hgd] at hvalIns
            | false =>
                simp only [hgd] at hvalIns
                cases hba : defB[addr]? with
                | none => simp [hba] at hvalIns
                | some bv =>
                    cases bv with
                    | false => simp [hba] at hvalIns
                    | true =>
                        simp only [hba] at hvalIns
                        cases hdt : f.valueTypes[dst]? with
                        | none => simp [hdt] at hvalIns
                        | some dt =>
                            simp only [hdt] at hvalIns
                            cases hat : f.valueTypes[addr]? with
                            | none => simp [hat] at hvalIns
                            | some aty =>
                                simp only [hat] at hvalIns
                                by_cases hok : (aty == .u32 && decide (width.bits ≤ dstTy.bitWidth) && dt == dstTy) = true
                                · simp only [hok, ↓reduceIte, validateBlockInstrs] at hvalIns; cases hvalIns
                                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
                                  rcases hok with ⟨⟨rfl, hvalW⟩, rfl⟩
                                  unfold checkOneIrInstr at hchkIns
                                  simp only [hmz, Bool.false_eq_true, ↓reduceIte] at hchkIns
                                  cases hca : checkHolding hold fp addr with
                                  | none => simp [hca] at hchkIns
                                  | some aLoc =>
                                      simp only [hca] at hchkIns
                                      cases hvl : valLoc fp dst with
                                      | none => simp [hvl] at hchkIns
                                      | some dLoc =>
                                          simp only [hvl] at hchkIns
                                          cases hg1 : expectLocalGet body pos aLoc with
                                          | none => simp [hg1] at hchkIns
                                          | some p1 =>
                                              simp only [hg1] at hchkIns
                                              cases hin : expectInstr body p1 with
                                              | none => simp [hin] at hchkIns
                                              | some pr =>
                                                  rcases pr with ⟨wIns, p2⟩; simp only [hin] at hchkIns
                                                  have hmlOk : matchesLoadInstr wIns width signed dt.is64 = true := by
                                                    by_cases hml : (!matchesLoadInstr wIns width signed dt.is64) = true
                                                    · simp [hml] at hchkIns
                                                    · simpa using hml
                                                  have hmlF : (!matchesLoadInstr wIns width signed dt.is64) = false := by simp [hmlOk]
                                                  rw [ite_eq_right (by rw [hmlF]; decide)] at hchkIns
                                                  have hcondIff : ((signed && !dt.is64 && decide (dt.bitWidth < 32)) = true) ↔ ((signed = true ∧ dt.is64 = false) ∧ dt.bitWidth < 32) := by
                                                    simp [Bool.and_eq_true, decide_eq_true_eq]
                                                  have hmkEx : ∃ p3, (if signed && !dt.is64 && dt.bitWidth < 32 then expectI32Mask body p2 dt.mask.toUInt32 else some p2) = some p3 ∧
                                                      (match expectLocalSet body p3 dLoc with
                                                       | none => none
                                                       | some p4 =>
                                                         match setHolding hold dLoc (UInt32.ofNat dst) with
                                                         | none => none
                                                         | some hh => some (p4, hh)) = some (np, hold1) := by
                                                    by_cases hc : (signed = true ∧ dt.is64 = false) ∧ dt.bitWidth < 32
                                                    · have hcb : (signed && !dt.is64 && decide (dt.bitWidth < 32)) = true := hcondIff.mpr hc
                                                      simp only [hcb, ↓reduceIte] at hchkIns
                                                      cases hm3 : expectI32Mask body p2 dt.mask.toUInt32 with
                                                      | none => simp [hm3] at hchkIns
                                                      | some p3 =>
                                                          simp only [hm3] at hchkIns
                                                          exact ⟨p3, by simp only [hcb, ↓reduceIte], hchkIns⟩
                                                    · have hcb : (signed && !dt.is64 && decide (dt.bitWidth < 32)) = false := by
                                                        cases h' : (signed && !dt.is64 && decide (dt.bitWidth < 32))
                                                        · rfl
                                                        · exact absurd (hcondIff.mp h') hc
                                                      simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hchkIns
                                                      exact ⟨p2, by simp only [hcb, Bool.false_eq_true, ↓reduceIte], hchkIns⟩
                                                  obtain ⟨p3, hmk, hchkIns⟩ := hmkEx
                                                  cases hs : expectLocalSet body p3 dLoc with
                                                      | none => simp [hs] at hchkIns
                                                      | some p4 =>
                                                          simp only [hs] at hchkIns
                                                          cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                                                          | none => simp [hsh] at hchkIns
                                                          | some hh =>
                                                              simp only [hsh] at hchkIns; cases hchkIns
                                                              obtain ⟨av, hav, _, haLoc⟩ := LocalsMatch_lookup hnoVal hlm hca hat
                                                              obtain ⟨dCur, hdCur, hdCurTy⟩ := hlocalTys dLoc dt dst hdt hvl
                                                              have hdstLt := (List.getElem?_eq_some_iff.mp hdt).1
                                                              have hpadS : st.mem = some (padMem opt.memSize mem) := by simpa [hmz] using hpad
                                                              simp only [evalV2Core, hav, show dst < env.length by rw [henvT.1]; exact hdstLt, ↓reduceIte] at heval
                                                              cases hld : memLoadLE mem av.toUInt32 width with
                                                              | error e =>
                                                                  rw [hld] at heval
                                                                  have htr := hnotMis e heval.symm
                                                                  unfold memLoadLE at hld; dsimp only at hld
                                                                  split at hld; · cases hld; cases htr
                                                                  split at hld; · cases hld; cases htr
                                                                  cases hld
                                                              | ok raw =>
                                                                  rw [hld] at heval
                                                                  let loaded := if signed then maskVal dt (sextToU64 width.asIntTy raw) else maskVal dt raw
                                                                  have hlmask : maskVal dt loaded = loaded := by
                                                                    dsimp only [loaded]; cases signed <;> simp [maskVal_idemp]
                                                                  obtain ⟨s1, f1, hm1, hp1, st1, he1, hs1, hlo1, hme1, hcd1, hef1⟩ :=
                                                                    exec_load_instr (funcs := funcs) hmemLe hmemLen hpadS hld hvalW
                                                                      (by simpa [encodeWasmVal, IntTy.is64] using haLoc) hdCur hdCurTy hst hg1 hin hmlOk hmk hs
                                                                  refine ⟨s1, f1, hm1, hp1, st1, mem, env.set dst loaded, hmemLen,
                                                                    by rw [hme1, hpad], hs1, hcd1, hef1,
                                                                    hsubSet dst hdstLt, EnvTyped_set henvT hdt hlmask,
                                                                    (by rw [hlo1]; exact LocalsMatch_set hnoVal (by rw [henvT.1]; exact hdstLt) (by rw [hn.2]; exact hdstLt) hsub hgd hdt hvl hlmask hsh hlm),
                                                                    fun loc ty' id hty' hvl' => by
                                                                      obtain ⟨c', hc', hct'⟩ := hlocalTys loc ty' id hty' hvl'
                                                                      by_cases heq : loc.toNat = dLoc.toNat
                                                                      · refine ⟨encodeWasmVal dt loaded, ?_, ?_⟩
                                                                        · rw [hlo1, heq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hdCur).1]
                                                                        · have hce : c' = dCur := by rw [heq, hdCur] at hc'; cases hc'; rfl
                                                                          rw [← hct', hce, hdCurTy]; cases dt <;> rfl
                                                                      · exact ⟨c', by rw [hlo1, List.getElem?_set_ne (Ne.symm heq)]; exact hc', hct'⟩,
                                                                    by obtain ⟨loc', hvl', hlt'⟩ := hvalLocs dst dt hdt; unfold valLoc at hvl; rw [hvl] at hvl'; cases hvl'; rw [hlo1, List.getElem?_set_ne (by omega)],
                                                                    he1, heval⟩
                                · simp [hok] at hvalIns
  | store width addr val =>
      unfold validateBlockInstrs at hvalIns; simp only [hn.1, hn.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hvalIns
      by_cases hmz : (opt.memSize == 0) = true
      · simp [hmz] at hvalIns
      · simp only [hmz, Bool.false_eq_true, ↓reduceIte] at hvalIns
        cases hba : defB[addr]? with
        | none => simp [hba] at hvalIns
        | some bav =>
            cases bav with
            | false => simp [hba] at hvalIns
            | true =>
                simp only [hba] at hvalIns
                cases hbv : defB[val]? with
                | none => simp [hbv] at hvalIns
                | some bvv =>
                    cases bvv with
                    | false => simp [hbv] at hvalIns
                    | true =>
                        simp only [hbv] at hvalIns
                        cases hat : f.valueTypes[addr]? with
                        | none => simp [hat] at hvalIns
                        | some aty =>
                            simp only [hat] at hvalIns
                            cases hvt : f.valueTypes[val]? with
                            | none => simp [hvt] at hvalIns
                            | some vty =>
                                simp only [hvt] at hvalIns
                                by_cases hok : (aty == .u32 && decide (width.bits ≤ vty.bitWidth)) = true
                                · simp only [hok, ↓reduceIte, validateBlockInstrs] at hvalIns; cases hvalIns
                                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
                                  rcases hok with ⟨rfl, _⟩
                                  unfold checkOneIrInstr at hchkIns
                                  simp only [hmz, Bool.false_eq_true, ↓reduceIte, hvt] at hchkIns
                                  cases hca : checkHolding hold fp addr with
                                  | none => simp [hca] at hchkIns
                                  | some aLoc =>
                                      simp only [hca] at hchkIns
                                      cases hcv : checkHolding hold fp val with
                                      | none => simp [hcv] at hchkIns
                                      | some vLoc =>
                                          simp only [hcv] at hchkIns
                                          cases hg1 : expectLocalGet body pos aLoc with
                                          | none => simp [hg1] at hchkIns
                                          | some p1 =>
                                              simp only [hg1] at hchkIns
                                              cases hg2 : expectLocalGet body p1 vLoc with
                                              | none => simp [hg2] at hchkIns
                                              | some p2 =>
                                                  simp only [hg2] at hchkIns
                                                  cases hin : expectInstr body p2 with
                                                  | none => simp [hin] at hchkIns
                                                  | some pr =>
                                                      rcases pr with ⟨wIns, p3⟩; simp only [hin] at hchkIns
                                                      by_cases hms : matchesStoreInstr wIns width vty.is64 = true
                                                      · simp only [hms, ↓reduceIte] at hchkIns; cases hchkIns
                                                        obtain ⟨av, hav, _, haLoc⟩ := LocalsMatch_lookup hnoVal hlm hca hat
                                                        obtain ⟨vv, hvv, hvmask, hvLoc⟩ := LocalsMatch_lookup hnoVal hlm hcv hvt
                                                        have hpadS : st.mem = some (padMem opt.memSize mem) := by simpa [hmz] using hpad
                                                        simp only [evalV2Core, hav, hvv] at heval
                                                        cases hstM : memStoreLE mem av.toUInt32 width vv with
                                                        | error e =>
                                                            rw [hstM] at heval
                                                            have htr := hnotMis e heval.symm
                                                            unfold memStoreLE at hstM; dsimp only at hstM
                                                            split at hstM; · cases hstM; cases htr
                                                            split at hstM; · cases hstM; cases htr
                                                            cases hstM
                                                        | ok mem' =>
                                                            rw [hstM] at heval
                                                            obtain ⟨s1, f1, hm1, hp1, st1, he1, hs1, hlo1, hme1, hcd1, hef1, hlen'⟩ :=
                                                              exec_store_instr (funcs := funcs) hmemLe hmemLen hpadS hstM hvmask
                                                                (by simpa [encodeWasmVal, IntTy.is64] using haLoc) hvLoc hst hg1 hg2 hin hms
                                                            exact ⟨s1, f1, hm1, hp1, st1, mem', env, hlen',
                                                              by rw [hme1]; simp [hmz], hs1, hcd1, hef1,
                                                              hsub, henvT, by rw [hlo1]; exact hlm,
                                                              by rw [hlo1]; exact hlocalTys, by rw [hlo1], he1, heval⟩
                                                      · simp [hms] at hchkIns
                                · simp [hok] at hvalIns
  | call dst callee args => exact absurd rfl (hnotCall dst callee args)


/-! ### Section 7 (End): `exec_blockInstrs_sim`, `CompiledFunc`, `evalV2Core_sim_wasm`, and Gate 2 Soundness Theorems -/

private theorem exec_blockInstrs_call {funcs : List FuncInstance} {opt : ModuleV2}
    {f : FunctionV2} {fp : WasmV2FuncPlan}
    {defG defB defG1 defB1 : List Bool} {hold hold1 : List UInt32} {env : List UInt64}
    {body : List Instr} {pos np dst callee : Nat} {args : List Nat} {rest : List InstrV2}
    {funcIdx blockIdx fuel : Nat} {mem : List UInt8} {st : ExecState}
    {res : Except EvalErrorV2 (UInt64 × List UInt8 × Nat)}
    (hmemLen : mem.length = opt.memSize)
    (hpad : st.mem = if opt.memSize == 0 then none else some (padMem opt.memSize mem))
    (hnoVal : f.valueTypes.length < noVal.toNat)
    (hpos : pos ≤ body.length)
    (hst : st.stack = [])
    (hsub : SubDef defB defG)
    (henvT : EnvTyped f defB env)
    (hlm : LocalsMatch f fp defB hold env st.locals)
    (hlocalTys : ∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
      ∃ (cur : WasmVal), st.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty)
    (hvalLocs : ∀ (id : Nat) (ty : IntTy), f.valueTypes[id]? = some ty →
      ∃ (loc : UInt32), fp.valLocals[id]? = some loc ∧ loc.toNat < fp.pcLocal.toNat)
    (hvalIns : validateBlockInstrs opt f [.call dst callee args] defG defB = some (defG1, defB1))
    (hchkIns : checkOneIrInstr opt f fp hold body pos (.call dst callee args) = some (np, hold1))
    (_hfuncSig : ∀ (c : Nat) (cf : FunctionV2), opt.functions[c]? = some cf →
      ∃ (fn : FuncInstance), funcs[c]? = some fn ∧ fn.funcType.results = [wasmValType cf.retTy] ∧
        ∀ (cb0 : BlockV2), cf.blocks[0]? = some cb0 →
          fn.funcType.params.length = cb0.params.length ∧
          ∀ (k p : Nat) (ty : IntTy), cb0.params[k]? = some p → cf.valueTypes[p]? = some ty →
            fn.funcType.params[k]? = some (wasmValType ty))
    (hcallOk : ∀ (f1 : Nat) (callee : Nat) (cf : FunctionV2) (cb0 : BlockV2)
        (callArgs : List UInt64) (cenv : List UInt64) (m1 : List UInt8)
        (rv : UInt64) (m2 : List UInt8) (remF : Nat) (cst : ExecState),
      f1 < fuel →
      opt.functions[callee]? = some cf →
      cf.blocks[0]? = some cb0 →
      m1.length = opt.memSize →
      callArgs.length = cf.paramCount →
      bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs = .ok cenv →
      evalV2Core opt f1 m1 (.block callee 0 cenv) = .ok (rv, m2, remF) →
      cst.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize m1)) →
      ∃ wcf calleeRetSt fn,
        funcs[callee]? = some fn ∧
        fn.funcType.results = [wasmValType cf.retTy] ∧
        callArgs.length = fn.funcType.params.length ∧
        argsMatchTypes (List.zipWith (fun p v => match cf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs) fn.funcType.params = true ∧
        remF ≤ f1 ∧ m2.length = opt.memSize ∧ maskVal cf.retTy rv = rv ∧
        calleeRetSt.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize m2)) ∧
        calleeRetSt.effects = cst.effects ∧
        execSInstrs funcs wcf
          { stack := [],
            locals := List.zipWith (fun p v => match cf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs ++ fn.extraLocalTypes.map WasmVal.zero,
            mem := cst.mem, ctrlDepth := cst.ctrlDepth + 1,
            peakStack := cst.peakStack, peakCtrl := max cst.peakCtrl (cst.ctrlDepth + 1),
            steps := cst.steps + 1, effects := cst.effects }
          fn.body = .ret (encodeWasmVal cf.retTy rv) calleeRetSt)
    (hcallTrap : ∀ (f1 : Nat) (callee : Nat) (cf : FunctionV2) (cb0 : BlockV2)
        (callArgs : List UInt64) (cenv : List UInt64) (m1 : List UInt8) (cst : ExecState),
      f1 < fuel →
      opt.functions[callee]? = some cf →
      cf.blocks[0]? = some cb0 →
      m1.length = opt.memSize →
      callArgs.length = cf.paramCount →
      bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs = .ok cenv →
      evalV2Core opt f1 m1 (.block callee 0 cenv) = .error .trapped →
      cst.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize m1)) →
      ∃ wcf fn,
        funcs[callee]? = some fn ∧
        callArgs.length = fn.funcType.params.length ∧
        argsMatchTypes (List.zipWith (fun p v => match cf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs) fn.funcType.params = true ∧
        execSInstrs funcs wcf
          { stack := [],
            locals := List.zipWith (fun p v => match cf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs ++ fn.extraLocalTypes.map WasmVal.zero,
            mem := cst.mem, ctrlDepth := cst.ctrlDepth + 1,
            peakStack := cst.peakStack, peakCtrl := max cst.peakCtrl (cst.ctrlDepth + 1),
            steps := cst.steps + 1, effects := cst.effects }
          fn.body = .trap .unreachable)
    (heval : evalV2Core opt fuel mem (.instrs funcIdx blockIdx (.call dst callee args :: rest) env) = res)
    (hresKind : (∃ rv fm rf, res = .ok (rv, fm, rf)) ∨ res = .error .trapped) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ((∃ wfuel, res = .error .trapped ∧ execSInstrs funcs wfuel st (seg.map .plain) = .trap .unreachable) ∨
       (∃ wfuel st' mem' env' f_after,
          f_after ≤ fuel ∧
          mem'.length = opt.memSize ∧
          st'.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize mem')) ∧
          st'.stack = [] ∧ st'.ctrlDepth = st.ctrlDepth ∧ st'.effects = st.effects ∧
          SubDef defB1 defG1 ∧
          EnvTyped f defB1 env' ∧
          LocalsMatch f fp defB1 hold1 env' st'.locals ∧
          (∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
            ∃ (cur : WasmVal), st'.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty) ∧
          st'.locals[fp.pcLocal.toNat]? = st.locals[fp.pcLocal.toNat]? ∧
          execSInstrs funcs wfuel st (seg.map .plain) = .next st' ∧
          evalV2Core opt f_after mem' (.instrs funcIdx blockIdx rest env') = res)) := by
  have hn : defG.length = f.valueTypes.length ∧ defB.length = f.valueTypes.length := by
    unfold validateBlockInstrs at hvalIns; dsimp only at hvalIns
    split at hvalIns; · cases hvalIns
    rename_i hne
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hne; exact hne
  unfold validateBlockInstrs at hvalIns
  simp only [hn.1, hn.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hvalIns
  cases hgd : defG[dst]? with
  | none => simp [hgd] at hvalIns
  | some gv =>
      cases gv with
      | true => simp [hgd] at hvalIns
      | false =>
          simp only [hgd] at hvalIns
          by_cases hcaOk : checkCallArgs opt f defB callee args dst = true
          · simp only [hcaOk, ↓reduceIte, validateBlockInstrs] at hvalIns; cases hvalIns
            unfold checkCallArgs at hcaOk
            cases hcf : opt.functions[callee]? with
            | none => simp [hcf] at hcaOk
            | some cf =>
                simp only [hcf] at hcaOk
                cases hdt : f.valueTypes[dst]? with
                | none => simp [hdt] at hcaOk
                | some dt =>
                    simp only [hdt] at hcaOk
                    cases hcb0 : cf.blocks[0]? with
                    | none => simp [hcb0] at hcaOk
                    | some cb0 =>
                        simp only [hcb0, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcaOk
                        rcases hcaOk with ⟨⟨⟨hargsPc, hargsCb⟩, rfl⟩, hallArgs⟩
                        unfold checkOneIrInstr at hchkIns
                        cases hvl : valLoc fp dst with
                        | none => simp [hvl] at hchkIns
                        | some dLoc =>
                            simp only [hvl] at hchkIns
                            cases hcg : checkCallArgsGet body pos fp hold args 0 with
                            | none => simp [hcg] at hchkIns
                            | some p1 =>
                                simp only [hcg] at hchkIns
                                cases hin : expectInstr body p1 with
                                | none => simp [hin] at hchkIns
                                | some pr =>
                                    rcases pr with ⟨cIns, p2⟩; simp only [hin] at hchkIns
                                    cases cIns <;> simp at hchkIns
                                    rename_i cIdx
                                    rcases hchkIns with ⟨hcEq, hchkIns⟩
                                    have hcNat : cIdx.toNat = callee := hcEq
                                    cases hset : expectLocalSet body p2 dLoc with
                                    | none => simp [hset] at hchkIns
                                    | some p3 =>
                                        simp only [hset] at hchkIns
                                        cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                                        | none => simp [hsh] at hchkIns
                                        | some hh =>
                                            simp only [hsh] at hchkIns; cases hchkIns
                                            have hdstLt := (List.getElem?_eq_some_iff.mp hdt).1
                                            have hargDef : ∀ (k a p : Nat), args[k]? = some a → cb0.params[k]? = some p →
                                                defB[a]? = some true ∧ ∃ ty, f.valueTypes[a]? = some ty ∧ cf.valueTypes[p]? = some ty := by
                                              intro k a p ha hp
                                              have hk1 := (List.getElem?_eq_some_iff.mp ha).1
                                              have hk2 := (List.getElem?_eq_some_iff.mp hp).1
                                              have hmem : (a, p) ∈ args.zip cb0.params := by
                                                rw [List.mem_iff_getElem]; refine ⟨k, by simp; omega, ?_⟩
                                                have h1 : args[k] = a := by have := List.getElem?_eq_getElem hk1; rw [this] at ha; cases ha; rfl
                                                have h2 : cb0.params[k] = p := by have := List.getElem?_eq_getElem hk2; rw [this] at hp; cases hp; rfl
                                                simp [h1, h2]
                                              have hpr := hallArgs (a, p) hmem
                                              cases hda : defB[a]? with
                                              | none => simp [hda] at hpr
                                              | some bv =>
                                                  cases bv with
                                                  | false => simp [hda] at hpr
                                                  | true =>
                                                      simp only [hda] at hpr
                                                      cases hta : f.valueTypes[a]? with
                                                      | none => simp [hta] at hpr
                                                      | some ta =>
                                                          simp only [hta] at hpr
                                                          cases htp : cf.valueTypes[p]? with
                                                          | none => simp [htp] at hpr
                                                          | some tp =>
                                                              simp only [htp, beq_iff_eq] at hpr; subst hpr
                                                              exact ⟨rfl, ta, rfl, rfl⟩
                                            have hargVals : ∀ k a, 0 ≤ k → args[k]? = some a →
                                                ∃ ty v, f.valueTypes[a]? = some ty ∧ env[a]? = some v ∧ maskVal ty v = v := by
                                              intro k a _ ha
                                              have hkLt : k < cb0.params.length := by have := (List.getElem?_eq_some_iff.mp ha).1; omega
                                              obtain ⟨hdef, ty, hta, _⟩ := hargDef k a cb0.params[k] ha (List.getElem?_eq_getElem hkLt)
                                              obtain ⟨v, hv, hm⟩ := henvT.2.2 a ty hdef hta
                                              exact ⟨ty, v, hta, hv, hm⟩
                                            obtain ⟨s1, f1, hm1, hp1, callArgs, st1, hgather, hargsMask, he1, hs1, hlo1, hme1, hcd1, hef1⟩ :=
                                              exec_callArgsGet (funcs := funcs) hnoVal hpos hlm hargVals hcg
                                            simp only [List.drop_zero] at hgather hs1
                                            have ⟨hcaLen, _⟩ := gatherArgs_eq_zipWith hgather
                                            have hcaPc : callArgs.length = cf.paramCount := hcaLen.trans hargsPc
                                            have hcaCb : callArgs.length = cb0.params.length := hcaLen.trans hargsCb
                                            have hzipEq : List.zipWith (fun a v => match f.valueTypes[a]? with | some ty => encodeWasmVal ty v | none => .i32 0) args callArgs =
                                                List.zipWith (fun p v => match cf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs := by
                                              apply List.ext_getElem?; intro k
                                              by_cases hk : k < args.length
                                              · have hkP : k < cb0.params.length := by omega
                                                have hkV : k < callArgs.length := by omega
                                                obtain ⟨_, ty, hta, htp⟩ := hargDef k args[k] cb0.params[k]
                                                  (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkP)
                                                simp [List.getElem?_zipWith, List.getElem?_eq_getElem hk,
                                                  List.getElem?_eq_getElem hkP, List.getElem?_eq_getElem hkV, hta, htp]
                                              · simp [List.getElem?_zipWith, List.getElem?_eq_none (by omega : args.length ≤ k),
                                                  List.getElem?_eq_none (by omega : cb0.params.length ≤ k)]
                                            have hs1' : st1.stack = (List.zipWith (fun p v => match cf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs).reverse ++ [] := by
                                              rw [hs1, hst, hzipEq]
                                            have hm2 := MatchesAt_of_expectInstr hin
                                            have hm3 := MatchesAt_of_expectLocalSet hset
                                            simp only [evalV2Core, show dst < env.length by rw [henvT.1]; exact hdstLt, ↓reduceIte, hgather] at heval
                                            cases fuel with
                                            | zero =>
                                                simp only at heval
                                                rcases hresKind with ⟨_, _, _, hr⟩ | hr <;> rw [hr] at heval <;> cases heval
                                            | succ fuel' =>
                                                simp only [hcf, hcb0] at heval
                                                cases hbp : bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs with
                                                | error e =>
                                                    rw [hbp] at heval
                                                    -- bindParams only returns .internalInvariant, never .trapped/.ok
                                                    have : e = .internalInvariant := by
                                                      unfold bindParams at hbp; split at hbp
                                                      · cases hbp; rfl
                                                      · have hgoErr : ∀ ps vs acc e', bindParams.go cf.valueTypes ps vs acc = .error e' → e' = .internalInvariant := by
                                                          intro ps; induction ps with
                                                          | nil => intro vs acc e' hh; cases vs <;> simp [bindParams.go] at hh; cases hh; rfl
                                                          | cons p ps ihp =>
                                                              intro vs acc e' hh; cases vs with
                                                              | nil => simp [bindParams.go] at hh; cases hh; rfl
                                                              | cons v vs =>
                                                                  simp only [bindParams.go] at hh
                                                                  split at hh
                                                                  · split at hh; exact ihp _ _ _ hh; cases hh; rfl
                                                                  · cases hh; rfl
                                                        exact hgoErr _ _ _ _ hbp
                                                    subst this
                                                    rcases hresKind with ⟨_, _, _, hr⟩ | hr <;> rw [hr] at heval <;> cases heval
                                                | ok cenv =>
                                                    rw [hbp] at heval
                                                    dsimp only at heval
                                                    rw [show evalV2Core opt fuel' mem (.instrs callee 0 cb0.instrs cenv) = evalV2Core opt fuel' mem (.block callee 0 cenv) by simp [evalV2Core, hcf, hcb0]] at heval
                                                    cases hcev : evalV2Core opt fuel' mem (.block callee 0 cenv) with
                                                    | error e =>
                                                        rw [hcev] at heval
                                                        have htr : e = .trapped := by
                                                          rcases hresKind with ⟨_, _, _, hr⟩ | hr <;> rw [hr] at heval <;> cases heval; rfl
                                                        subst htr
                                                        have hresTr : res = .error .trapped := heval.symm
                                                        obtain ⟨wcf, fn, hfn, hfnLen, hfnTy, hcwTrap⟩ :=
                                                          hcallTrap fuel' callee cf cb0 callArgs cenv mem st1
                                                            (Nat.lt_succ_self _) hcf hcb0 hmemLen hcaPc hbp hcev (by rw [hme1, hpad])
                                                        have hcallS := exec_call_step_trap (funcs := funcs)
                                                          (by rw [hcNat]; exact hfn) (by rw [List.length_zipWith, ← hcaCb, Nat.min_self, hfnLen]) hfnTy hs1' hcwTrap
                                                        have h12 := execSInstrs_append_next he1 hcallS (by simp)
                                                        have h123 := execSInstrs_append_term (s2 := [.plain (.localSet dLoc)]) h12 (fun _ hc => by cases hc)
                                                        refine ⟨s1 ++ [.call cIdx] ++ [Instr.localSet dLoc],
                                                          (hm1.trans hm2).trans hm3,
                                                          IsPlain_append (IsPlain_append hp1 (by simp [IsPlain])) (by simp [IsPlain]),
                                                          Or.inl ⟨_, hresTr, by simpa [List.map_append, List.append_assoc] using h123⟩⟩
                                                    | ok cret =>
                                                        rcases cret with ⟨rv, mem2, remF⟩
                                                        rw [hcev] at heval
                                                        obtain ⟨wcf, calleeRetSt, fn, hfn, hfnRes, hfnLen, hfnTy,
                                                          hremLe, hmem2Len, hrvMask, hretPad, hretEff, hcwOk⟩ :=
                                                          hcallOk fuel' callee cf cb0 callArgs cenv mem rv mem2 remF st1
                                                            (Nat.lt_succ_self _) hcf hcb0 hmemLen hcaPc hbp hcev (by rw [hme1, hpad])
                                                        obtain ⟨st2, hcallS, hs2, hlo2, hme2, hcd2, hef2⟩ :=
                                                          exec_call_step (funcs := funcs) (by rw [hcNat]; exact hfn)
                                                            (by rw [List.length_zipWith, ← hcaCb, Nat.min_self, hfnLen]) hfnTy hs1' hfnRes
                                                            (wasmVal_ty_encodeWasmVal cf.retTy rv) hcwOk
                                                        obtain ⟨dCur, hdCur, hdCurTy⟩ := hlocalTys dLoc cf.retTy dst hdt hvl
                                                        obtain ⟨s3, hm3', hp3, st3, he3, hs3, hlo3, hme3, hcd3, hef3⟩ :=
                                                          exec_localSet (funcs := funcs) hs2 (by rw [hlo2, hlo1]; exact hdCur)
                                                            (by rw [hdCurTy, wasmVal_ty_encodeWasmVal]) hset
                                                        have h123 := execSInstrs_append_next (execSInstrs_append_next he1 hcallS (by simp)) he3 (by simp)
                                                        have hsub' : SubDef (defB.set dst true) (defG.set dst true) := fun id hid => by
                                                          by_cases heq : id = dst
                                                          · subst heq; rw [List.getElem?_set_self (by omega)]
                                                          · rw [List.getElem?_set_ne (Ne.symm heq)] at hid ⊢; exact hsub id hid
                                                        refine ⟨s1 ++ [.call cIdx] ++ s3, (hm1.trans hm2).trans hm3',
                                                          IsPlain_append (IsPlain_append hp1 (by simp [IsPlain])) hp3,
                                                          Or.inr ⟨_, st3, mem2, env.set dst rv, min remF fuel',
                                                            by omega, hmem2Len,
                                                            by rw [hme3, hme2, hretPad], hs3,
                                                            (hcd3.trans hcd2).trans hcd1,
                                                            ((hef3.trans hef2).trans hretEff).trans hef1,
                                                            hsub', EnvTyped_set henvT hdt hrvMask,
                                                            (by rw [hlo3, hlo2, hlo1]; exact LocalsMatch_set hnoVal (by rw [henvT.1]; exact hdstLt) (by rw [hn.2]; exact hdstLt) hsub hgd hdt hvl hrvMask hsh hlm),
                                                            fun loc ty' id hty' hvl' => by
                                                              obtain ⟨c', hc', hct'⟩ := hlocalTys loc ty' id hty' hvl'
                                                              by_cases heq : loc.toNat = dLoc.toNat
                                                              · refine ⟨encodeWasmVal cf.retTy rv, ?_, ?_⟩
                                                                · rw [hlo3, hlo2, hlo1, heq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hdCur).1]
                                                                · have hce : c' = dCur := by rw [heq, hdCur] at hc'; cases hc'; rfl
                                                                  rw [wasmVal_ty_encodeWasmVal, ← hdCurTy, ← hce, hct']
                                                              · exact ⟨c', by rw [hlo3, hlo2, hlo1, List.getElem?_set_ne (Ne.symm heq)]; exact hc', hct'⟩,
                                                            by obtain ⟨loc', hvl', hlt'⟩ := hvalLocs dst cf.retTy hdt; unfold valLoc at hvl; rw [hvl] at hvl'; cases hvl'; rw [hlo3, hlo2, hlo1, List.getElem?_set_ne (by omega)],
                                                            by simpa [List.map_append, List.append_assoc] using h123, heval⟩⟩
          · simp [hcaOk] at hvalIns


/-! ### Section 7 (Helpers + End-to-End Theorems): `buildFuncs_of_validateAllFuncs`, `checkFunctionBool_compile`, `evalV2Core_loop_sim`, `validateWasmV2_sound`, `validateWasmV2_sound_trapped` -/

private theorem buildFuncs_of_validate {wm : Module} {tidxs : List UInt32} {cbs : List CodeBody}
    (h : validateAllFuncs wm tidxs cbs = true) :
    ∃ (fis : List FuncInstance), instantiate.buildFuncs wm tidxs cbs = some fis ∧
      fis.length = tidxs.length ∧
      ∀ (i : Nat) (tidx : UInt32) (cb : CodeBody), tidxs[i]? = some tidx → cbs[i]? = some cb →
        ∃ (fi : FuncInstance), ∃ ft extra sbody,
          fis[i]? = some fi ∧ wm.types[tidx.toNat]? = some ft ∧
          expandLocalGroups cb.localGroups = some extra ∧
          structureBody cb.body = some sbody ∧
          fi = { funcType := ft, extraLocalTypes := extra, body := sbody } := by
  induction tidxs generalizing cbs with
  | nil =>
      cases cbs with
      | nil => exact ⟨[], rfl, rfl, fun _ _ _ ht => by simp at ht⟩
      | cons _ _ => simp [validateAllFuncs] at h
  | cons tidx tidxs ih =>
      cases cbs with
      | nil => simp [validateAllFuncs] at h
      | cons cb cbs =>
          simp only [validateAllFuncs, Bool.and_eq_true] at h
          rcases h with ⟨hbody, hrest⟩
          unfold validateFuncBody at hbody
          cases hft : wm.types[tidx.toNat]? with
          | none => simp [hft] at hbody
          | some ft =>
              simp only [hft] at hbody
              cases hex : expandLocalGroups cb.localGroups with
              | none => simp [hex] at hbody
              | some extra =>
                  simp only [hex] at hbody
                  cases hst : structureBody cb.body with
                  | none => simp [hst] at hbody
                  | some sbody =>
                      obtain ⟨fis, hbf, hlen, hall⟩ := ih hrest
                      refine ⟨{ funcType := ft, extraLocalTypes := extra, body := sbody } :: fis,
                        by simp [instantiate.buildFuncs, hft, hex, hst, hbf],
                        by simp [hlen], ?_⟩
                      intro i t c ht hc
                      cases i with
                      | zero =>
                          simp at ht hc; subst ht; subst hc
                          exact ⟨_, ft, extra, sbody, rfl, hft, hex, hst, rfl⟩
                      | succ i' =>
                          exact hall i' t c (by simpa using ht) (by simpa using hc)

private theorem instantiate_of_valid {opt : ModuleV2} {wm : Module} {initMem : List UInt8}
    (hmem : opt.memSize ≤ 4294967296)
    (hvalid : validateModule wm = true)
    (hms : checkModuleStructure opt wm = true)
    (hinitLen : initMem.length = opt.memSize) :
    ∃ (inst : ModuleInstance), instantiate emptyEnv wm (padMem opt.memSize initMem) = some inst ∧
      inst.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize initMem)) ∧
      inst.exports = wm.exports ∧
      inst.initEffects = [] ∧
      inst.funcs.length = opt.functions.length ∧
      ∀ (i : Nat) (f : FunctionV2), opt.functions[i]? = some f →
        ∃ (fi : FuncInstance), ∃ ft cb extra sbody,
          inst.funcs[i]? = some fi ∧ wm.types[i]? = some ft ∧ wm.codes[i]? = some cb ∧
          expandLocalGroups cb.localGroups = some extra ∧
          structureBody cb.body = some sbody ∧
          checkFuncType f ft = true ∧
          fi = { funcType := ft, extraLocalTypes := extra, body := sbody } := by
  obtain ⟨_, _, _, hfl, hcl, hsigs, _, _, _, _, hmem0, hmemPos⟩ :=
    checkModuleStructure_spec hmem hms
  have hmemOpt : (match wm.memories with
      | [] => if (padMem opt.memSize initMem).isEmpty then some none else none
      | [lim] => if (padMem opt.memSize initMem).length == lim.min.toNat * wasmPageSize
                 then some (some (padMem opt.memSize initMem)) else none
      | _ => none) =
      some (if opt.memSize == 0 then none else some (padMem opt.memSize initMem)) := by
    by_cases hmz : opt.memSize = 0
    · obtain ⟨hm, _⟩ := hmem0 hmz
      simp [hm, padMem, hmz]
    · obtain ⟨lim, hm, hmin, _, _⟩ := hmemPos hmz
      have hplen := padMem_length hinitLen hmem
      have hne : (opt.memSize == 0) = false := by simp [beq_eq_false_iff_ne]; omega
      simp [hm, hne, hplen, hmin]
  have hvf : validateAllFuncs wm wm.funcs wm.codes = true := by
    unfold validateModule at hvalid
    simp only [Bool.and_eq_true] at hvalid
    exact hvalid.2
  obtain ⟨fis, hbf, hfisLen, hfisGet⟩ := buildFuncs_of_validate hvf
  refine ⟨{ funcs := fis, mem := if opt.memSize == 0 then none else some (padMem opt.memSize initMem),
            exports := wm.exports, initEffects := [] },
    by
      unfold instantiate emptyEnv
      simp only [List.isEmpty_nil, hvalid, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      by_cases hmz : opt.memSize = 0
      · obtain ⟨hm, _⟩ := hmem0 hmz; simp [hm, padMem, hmz, hbf]
      · obtain ⟨lim, hm, hmin, _, _⟩ := hmemPos hmz
        have hplen := padMem_length hinitLen hmem
        have hne : (opt.memSize == 0) = false := by simp [beq_eq_false_iff_ne]; omega
        simp [hm, hne, hplen, hmin, hbf],
    rfl, rfl, rfl, by dsimp only; omega, ?_⟩
  intro i f hf
  have hilt := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨f', ft, hi32, hfi, hf', hft', hct⟩ := hsigs i hilt
  let fidx : UInt32 := UInt32.ofNat i
  have hidxNat : fidx.toNat = i := Nat.mod_eq_of_lt hi32
  rw [hf] at hf'; cases hf'
  have hcLt : i < wm.codes.length := by omega
  have hcb := List.getElem?_eq_getElem hcLt
  obtain ⟨fi, ft2, extra, sbody, hfisI, hft2, hex, hst, rfl⟩ := hfisGet i fidx wm.codes[i] hfi hcb
  rw [hidxNat] at hft2
  rw [hft'] at hft2; cases hft2
  exact ⟨_, ft, wm.codes[i], extra, sbody, hfisI, hft', hcb, hex, hst, hct, rfl⟩

private theorem checkI32Mask_matches_plain {body : List Instr} {pos np : Nat} {mask : UInt32}
    (h : expectI32Mask body pos mask = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) := by
  unfold expectI32Mask at h
  cases h1 : expectI32Const body pos mask with
  | none => simp [h1] at h
  | some p1 =>
      simp only [h1] at h
      cases h2 : expectInstr body p1 with
      | none => simp [h2] at h
      | some pr =>
          rcases pr with ⟨ins, p2⟩; simp only [h2] at h
          cases ins <;> simp at h; cases h
          exact ⟨[.i32Const mask, .i32And],
            (MatchesAt_of_expectI32Const h1).trans (MatchesAt_of_expectInstr h2),
            by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IsPlain]⟩

private theorem checkI32SextFromBits_matches_plain {body : List Instr} {pos np bw : Nat}
    (hpos : pos ≤ body.length) (h : expectI32SextFromBits body pos bw = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) := by
  unfold expectI32SextFromBits at h
  by_cases h32 : (bw == 32) = true
  · simp only [h32, ↓reduceIte] at h; cases h
    exact ⟨[], MatchesAt.refl body pos hpos, by simp⟩
  · simp only [h32, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h168 : (bw == 16 || bw == 8) = true
    · simp only [h168, ↓reduceIte] at h
      let sh : UInt32 := if bw == 16 then 16 else 24
      change (match expectI32Const body pos sh with
        | none => none
        | some p1 => match expectInstr body p1 with
          | some (.i32Shl, p2) => match expectI32Const body p2 sh with
            | none => none
            | some p3 => match expectInstr body p3 with
              | some (.i32ShrS, np') => some np'
              | _ => none
          | _ => none) = some np at h
      cases h1 : expectI32Const body pos sh with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectInstr body p1 with
          | none => simp [h2] at h
          | some pr2 =>
              rcases pr2 with ⟨i2, p2⟩; simp only [h2] at h
              cases i2 <;> simp at h
              cases h3 : expectI32Const body p2 sh with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  cases h4 : expectInstr body p3 with
                  | none => simp [h4] at h
                  | some pr4 =>
                      rcases pr4 with ⟨i4, p4⟩; simp only [h4] at h
                      cases i4 <;> simp at h; cases h
                      exact ⟨[.i32Const sh, .i32Shl, .i32Const sh, .i32ShrS],
                        (((MatchesAt_of_expectI32Const h1).trans (MatchesAt_of_expectInstr h2)).trans
                          (MatchesAt_of_expectI32Const h3)).trans (MatchesAt_of_expectInstr h4),
                        by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp [IsPlain]⟩
    · simp [h168] at h

private theorem checkCallArgsGet_matches_plain {body : List Instr} {pos np : Nat}
    {fp : WasmV2FuncPlan} {hold : List UInt32} {args : List Nat} {ai : Nat}
    (hpos : pos ≤ body.length)
    (h : checkCallArgsGet body pos fp hold args ai = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) := by
  cases ha : args[ai]? with
  | none =>
      rw [checkCallArgsGet_step_none ha] at h; cases h
      exact ⟨[], MatchesAt.refl body pos hpos, by simp⟩
  | some a =>
      rw [checkCallArgsGet_step_some ha] at h
      cases hc : checkHolding hold fp a with
      | none => simp [hc] at h
      | some loc =>
          simp only [hc] at h
          cases hg : expectLocalGet body pos loc with
          | none => simp [hg] at h
          | some p1 =>
              simp only [hg] at h
              have hm1 := MatchesAt_of_expectLocalGet hg
              obtain ⟨s2, hm2, hp2⟩ := checkCallArgsGet_matches_plain hm1.2.1 h
              exact ⟨[.localGet loc] ++ s2, hm1.trans hm2, IsPlain_append (by simp [IsPlain]) hp2⟩
termination_by args.length - ai
decreasing_by
  have := (List.getElem?_eq_some_iff.mp ha).1; omega



/-! ### Section 7 (Soundness Assembly): `checkBinaryOps_matches_plain`, `checkCastOps_matches_plain`, `checkBlock_parse_shape`, `checkBlocksAt_parse_shapes`, `checkFunctionBool_compile`, `evalV2Core_loop_sim`, `validateWasmV2_sound`, `validateWasmV2_sound_trapped` -/

private theorem checkNarrowBinaryOps_matches_plain {body : List Instr} {pos np : Nat}
    {lLoc rLoc : UInt32} {op : BinOpV2} {opTy : IntTy}
    (h : checkNarrowBinaryOps body pos lLoc rLoc op opTy = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) := by
  unfold checkNarrowBinaryOps at h
  cases op with
  | add | sub =>
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectLocalGet body p1 rLoc with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectInstr body p2 with
              | none => simp [h3] at h
              | some pr =>
                  rcases pr with ⟨ins, p3⟩; simp only [h3] at h
                  split at h
                  · rename_i hm
                    have hpl : IsPlain ins := by cases ins <;> simp [matchesI32BinOp] at hm <;> simp [IsPlain]
                    obtain ⟨sM, hmM, hpM⟩ := checkI32Mask_matches_plain h
                    exact ⟨[.localGet lLoc, .localGet rLoc, ins] ++ sM,
                      (((MatchesAt_of_expectLocalGet h1).trans (MatchesAt_of_expectLocalGet h2)).trans (MatchesAt_of_expectInstr h3)).trans hmM,
                      IsPlain_append (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> first | exact hpl | simp [IsPlain]) hpM⟩
                  · cases h
  | and | or | xor | eq | ne | ltU | leU | gtU | geU =>
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectLocalGet body p1 rLoc with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectInstr body p2 with
              | none => simp [h3] at h
              | some pr =>
                  rcases pr with ⟨ins, p3⟩; simp only [h3] at h
                  split at h
                  · rename_i hm
                    cases h
                    have hpl : IsPlain ins := by cases ins <;> simp [matchesI32BinOp] at hm <;> simp [IsPlain]
                    exact ⟨[.localGet lLoc, .localGet rLoc, ins],
                      ((MatchesAt_of_expectLocalGet h1).trans (MatchesAt_of_expectLocalGet h2)).trans (MatchesAt_of_expectInstr h3),
                      by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> first | exact hpl | simp [IsPlain]⟩
                  · cases h
  | shl =>
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectLocalGet body p1 rLoc with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectI32Mask body p2 opTy.shiftMask with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  cases h4 : expectInstr body p3 with
                  | none => simp [h4] at h
                  | some pr =>
                      rcases pr with ⟨ins, p4⟩; simp only [h4] at h
                      cases ins <;> simp at h
                      obtain ⟨s1, hm1, hp1⟩ := checkI32Mask_matches_plain h3
                      obtain ⟨s2, hm2, hp2⟩ := checkI32Mask_matches_plain h
                      exact ⟨[.localGet lLoc, .localGet rLoc] ++ s1 ++ [.i32Shl] ++ s2,
                        ((((MatchesAt_of_expectLocalGet h1).trans (MatchesAt_of_expectLocalGet h2)).trans hm1).trans (MatchesAt_of_expectInstr h4)).trans hm2,
                        IsPlain_append (IsPlain_append (IsPlain_append (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IsPlain]) hp1) (by simp [IsPlain])) hp2⟩
  | shrU =>
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectLocalGet body p1 rLoc with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectI32Mask body p2 opTy.shiftMask with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  cases h4 : expectInstr body p3 with
                  | none => simp [h4] at h
                  | some pr =>
                      rcases pr with ⟨ins, p4⟩; simp only [h4] at h
                      cases ins <;> simp at h; cases h
                      obtain ⟨s1, hm1, hp1⟩ := checkI32Mask_matches_plain h3
                      exact ⟨[.localGet lLoc, .localGet rLoc] ++ s1 ++ [.i32ShrU],
                        (((MatchesAt_of_expectLocalGet h1).trans (MatchesAt_of_expectLocalGet h2)).trans hm1).trans (MatchesAt_of_expectInstr h4),
                        IsPlain_append (IsPlain_append (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IsPlain]) hp1) (by simp [IsPlain])⟩
  | shrS =>
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          have hm1 := MatchesAt_of_expectLocalGet h1
          cases h2 : expectI32SextFromBits body p1 opTy.bitWidth with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectLocalGet body p2 rLoc with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  cases h4 : expectI32Mask body p3 opTy.shiftMask with
                  | none => simp [h4] at h
                  | some p4 =>
                      simp only [h4] at h
                      cases h5 : expectInstr body p4 with
                      | none => simp [h5] at h
                      | some pr =>
                          rcases pr with ⟨ins, p5⟩; simp only [h5] at h
                          cases ins <;> simp at h
                          obtain ⟨sS, hmS, hpS⟩ := checkI32SextFromBits_matches_plain hm1.2.1 h2
                          obtain ⟨s1, hm1', hp1'⟩ := checkI32Mask_matches_plain h4
                          obtain ⟨s2, hm2, hp2⟩ := checkI32Mask_matches_plain h
                          exact ⟨[.localGet lLoc] ++ sS ++ [.localGet rLoc] ++ s1 ++ [.i32ShrS] ++ s2,
                            (((((hm1.trans hmS).trans (MatchesAt_of_expectLocalGet h3)).trans hm1').trans (MatchesAt_of_expectInstr h5)).trans hm2),
                            IsPlain_append (IsPlain_append (IsPlain_append (IsPlain_append (IsPlain_append (by simp [IsPlain]) hpS) (by simp [IsPlain])) hp1') (by simp [IsPlain])) hp2⟩
  | ltS | leS | gtS | geS =>
      cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          have hm1 := MatchesAt_of_expectLocalGet h1
          cases h2 : expectI32SextFromBits body p1 opTy.bitWidth with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectLocalGet body p2 rLoc with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  have hm3 := MatchesAt_of_expectLocalGet h3
                  cases h4 : expectI32SextFromBits body p3 opTy.bitWidth with
                  | none => simp [h4] at h
                  | some p4 =>
                      simp only [h4] at h
                      cases h5 : expectInstr body p4 with
                      | none => simp [h5] at h
                      | some pr =>
                          rcases pr with ⟨ins, p5⟩; simp only [h5] at h
                          split at h
                          · rename_i hm
                            cases h
                            have hpl : IsPlain ins := by cases ins <;> simp [matchesI32BinOp] at hm <;> simp [IsPlain]
                            obtain ⟨sS1, hmS1, hpS1⟩ := checkI32SextFromBits_matches_plain hm1.2.1 h2
                            obtain ⟨sS2, hmS2, hpS2⟩ := checkI32SextFromBits_matches_plain hm3.2.1 h4
                            exact ⟨[.localGet lLoc] ++ sS1 ++ [.localGet rLoc] ++ sS2 ++ [ins],
                              ((((hm1.trans hmS1).trans hm3).trans hmS2).trans (MatchesAt_of_expectInstr h5)),
                              IsPlain_append (IsPlain_append (IsPlain_append (IsPlain_append (by simp [IsPlain]) hpS1) (by simp [IsPlain])) hpS2) (by simp [hpl])⟩
                          · cases h

private theorem checkBinaryOps_matches_plain {body : List Instr} {pos np : Nat}
    {lLoc rLoc : UInt32} {op : BinOpV2} {opTy : IntTy}
    (h : checkBinaryOps body pos lLoc rLoc op opTy = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) := by
  unfold checkBinaryOps at h
  split at h
  · cases h1 : expectLocalGet body pos lLoc with
    | none => simp [h1] at h
    | some p1 =>
        simp only [h1] at h
        cases h2 : expectLocalGet body p1 rLoc with
        | none => simp [h2] at h
        | some p2 =>
            simp only [h2] at h
            cases h3 : expectInstr body p2 with
            | none => simp [h3] at h
            | some pr =>
                rcases pr with ⟨ins, p3⟩; simp only [h3] at h
                split at h
                · rename_i hm
                  cases h
                  have hpl : IsPlain ins := by cases op <;> cases ins <;> simp [matchesI64BinOp] at hm <;> simp [IsPlain]
                  exact ⟨[.localGet lLoc, .localGet rLoc, ins],
                    ((MatchesAt_of_expectLocalGet h1).trans (MatchesAt_of_expectLocalGet h2)).trans (MatchesAt_of_expectInstr h3),
                    by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> first | exact hpl | simp [IsPlain]⟩
                · cases h
  · split at h
    · cases h1 : expectLocalGet body pos lLoc with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : expectLocalGet body p1 rLoc with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectInstr body p2 with
              | none => simp [h3] at h
              | some pr =>
                  rcases pr with ⟨ins, p3⟩; simp only [h3] at h
                  split at h
                  · rename_i hm
                    cases h
                    have hpl : IsPlain ins := by cases op <;> cases ins <;> simp [matchesI32BinOp] at hm <;> simp [IsPlain]
                    exact ⟨[.localGet lLoc, .localGet rLoc, ins],
                      ((MatchesAt_of_expectLocalGet h1).trans (MatchesAt_of_expectLocalGet h2)).trans (MatchesAt_of_expectInstr h3),
                      by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> first | exact hpl | simp [IsPlain]⟩
                  · cases h
    · exact checkNarrowBinaryOps_matches_plain h

private theorem checkCastOps_matches_plain {body : List Instr} {pos np : Nat}
    {sLoc : UInt32} {op : CastOp} {srcTy dstTy : IntTy}
    (h : checkCastOps body pos sLoc op srcTy dstTy = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) := by
  unfold checkCastOps at h
  cases h1 : expectLocalGet body pos sLoc with
  | none => simp [h1] at h
  | some p1 =>
      simp only [h1] at h
      have hm1 := MatchesAt_of_expectLocalGet h1
      cases op with
      | bitcast =>
          by_cases hne : (srcTy.bitWidth != dstTy.bitWidth) = true
          · simp [hne] at h
          · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h; cases h
            exact ⟨[.localGet sLoc], hm1, by simp [IsPlain]⟩
      | trunc =>
          by_cases hle : srcTy.bitWidth ≤ dstTy.bitWidth
          · simp [hle] at h
          · simp only [hle, ↓reduceIte] at h
            have hmid : ∃ p2 sW, MatchesAt body p1 p2 sW ∧ (∀ i ∈ sW, IsPlain i) ∧
                (if dstTy.bitWidth < 32 then expectI32Mask body p2 dstTy.mask.toUInt32 else some p2) = some np := by
              by_cases h64 : (srcTy.bitWidth == 64) = true
              · simp only [h64, ↓reduceIte] at h
                cases h2 : expectInstr body p1 with
                | none => simp [h2] at h
                | some pr =>
                    rcases pr with ⟨ins, p2⟩; simp only [h2] at h
                    cases ins <;> simp at h
                    exact ⟨p2, [.i32WrapI64], MatchesAt_of_expectInstr h2, by simp [IsPlain], h⟩
              · simp only [h64, Bool.false_eq_true, ↓reduceIte] at h
                exact ⟨p1, [], MatchesAt.refl body p1 hm1.2.1, by simp, h⟩
            obtain ⟨p2, sW, hmW, hpW, htail⟩ := hmid
            by_cases hlt : dstTy.bitWidth < 32
            · simp only [hlt, ↓reduceIte] at htail
              obtain ⟨sM, hmM, hpM⟩ := checkI32Mask_matches_plain htail
              exact ⟨[.localGet sLoc] ++ sW ++ sM, (hm1.trans hmW).trans hmM,
                IsPlain_append (IsPlain_append (by simp [IsPlain]) hpW) hpM⟩
            · simp only [hlt, ↓reduceIte] at htail; cases htail
              exact ⟨[.localGet sLoc] ++ sW, hm1.trans hmW, IsPlain_append (by simp [IsPlain]) hpW⟩
      | zext =>
          by_cases hge : dstTy.bitWidth ≤ srcTy.bitWidth
          · simp [hge] at h
          · simp only [hge, ↓reduceIte] at h
            by_cases h64 : (dstTy.bitWidth == 64) = true
            · simp only [h64, ↓reduceIte] at h
              cases h2 : expectInstr body p1 with
              | none => simp [h2] at h
              | some pr =>
                  rcases pr with ⟨ins, p2⟩; simp only [h2] at h
                  cases ins <;> simp at h; cases h
                  exact ⟨[.localGet sLoc, .i64ExtendI32U], hm1.trans (MatchesAt_of_expectInstr h2),
                    by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IsPlain]⟩
            · simp only [h64, Bool.false_eq_true, ↓reduceIte] at h; cases h
              exact ⟨[.localGet sLoc], hm1, by simp [IsPlain]⟩
      | sext =>
          by_cases hge : dstTy.bitWidth ≤ srcTy.bitWidth
          · simp [hge] at h
          · simp only [hge, ↓reduceIte] at h
            have hmid : ∃ p2 sS, MatchesAt body p1 p2 sS ∧ (∀ i ∈ sS, IsPlain i) ∧
                (if (dstTy.bitWidth == 64) = true then
                   match expectInstr body p2 with
                   | some (.i64ExtendI32S, np') => some np'
                   | _ => none
                 else if dstTy.bitWidth < 32 then expectI32Mask body p2 dstTy.mask.toUInt32
                 else some p2) = some np := by
              by_cases h32 : srcTy.bitWidth < 32
              · simp only [h32, ↓reduceIte] at h
                cases h2 : expectI32SextFromBits body p1 srcTy.bitWidth with
                | none => simp [h2] at h
                | some p2 =>
                    simp only [h2] at h
                    obtain ⟨sS, hmS, hpS⟩ := checkI32SextFromBits_matches_plain hm1.2.1 h2
                    exact ⟨p2, sS, hmS, hpS, h⟩
              · simp only [h32, ↓reduceIte] at h
                exact ⟨p1, [], MatchesAt.refl body p1 hm1.2.1, by simp, h⟩
            obtain ⟨p2, sS, hmS, hpS, htail⟩ := hmid
            by_cases h64 : (dstTy.bitWidth == 64) = true
            · simp only [h64, ↓reduceIte] at htail
              cases h3 : expectInstr body p2 with
              | none => simp [h3] at htail
              | some pr =>
                  rcases pr with ⟨ins, p3⟩; simp only [h3] at htail
                  cases ins <;> simp at htail; cases htail
                  exact ⟨[.localGet sLoc] ++ sS ++ [.i64ExtendI32S],
                    (hm1.trans hmS).trans (MatchesAt_of_expectInstr h3),
                    IsPlain_append (IsPlain_append (by simp [IsPlain]) hpS) (by simp [IsPlain])⟩
            · simp only [h64, Bool.false_eq_true, ↓reduceIte] at htail
              by_cases hlt : dstTy.bitWidth < 32
              · simp only [hlt, ↓reduceIte] at htail
                obtain ⟨sM, hmM, hpM⟩ := checkI32Mask_matches_plain htail
                exact ⟨[.localGet sLoc] ++ sS ++ sM, (hm1.trans hmS).trans hmM,
                  IsPlain_append (IsPlain_append (by simp [IsPlain]) hpS) hpM⟩
              · simp only [hlt, ↓reduceIte] at htail; cases htail
                exact ⟨[.localGet sLoc] ++ sS, hm1.trans hmS, IsPlain_append (by simp [IsPlain]) hpS⟩



private theorem checkOneIrInstr_matches_plain {opt : ModuleV2} {f : FunctionV2}
    {fp : WasmV2FuncPlan} {hold hold' : List UInt32} {body : List Instr}
    {pos np : Nat} {ins : InstrV2}
    (h : checkOneIrInstr opt f fp hold body pos ins = some (np, hold')) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) := by
  cases ins with
  | const dst ty val =>
      unfold checkOneIrInstr at h
      cases hvl : valLoc fp dst with
      | none => simp [hvl] at h
      | some dLoc =>
          simp only [hvl] at h
          by_cases h64 : ty.is64 = true
          · simp only [h64, ↓reduceIte] at h
            cases hc : expectI64Const body pos (maskVal ty val) with
            | none => simp [hc] at h
            | some p1 =>
                simp only [hc] at h
                cases hs : expectLocalSet body p1 dLoc with
                | none => simp [hs] at h
                | some p2 =>
                    simp only [hs] at h
                    cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                    | none => simp [hsh] at h
                    | some hh =>
                        simp only [hsh] at h; cases h
                        exact ⟨[.i64Const _, .localSet dLoc],
                          (MatchesAt_of_expectI64Const hc).trans (MatchesAt_of_expectLocalSet hs),
                          by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IsPlain]⟩
          · simp only [h64, Bool.false_eq_true, ↓reduceIte] at h
            cases hc : expectI32Const body pos (maskVal ty val).toUInt32 with
            | none => simp [hc] at h
            | some p1 =>
                simp only [hc] at h
                cases hs : expectLocalSet body p1 dLoc with
                | none => simp [hs] at h
                | some p2 =>
                    simp only [hs] at h
                    cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                    | none => simp [hsh] at h
                    | some hh =>
                        simp only [hsh] at h; cases h
                        exact ⟨[.i32Const _, .localSet dLoc],
                          (MatchesAt_of_expectI32Const hc).trans (MatchesAt_of_expectLocalSet hs),
                          by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IsPlain]⟩
  | copy dst src =>
      unfold checkOneIrInstr at h
      cases hc : checkHolding hold fp src with
      | none => simp [hc] at h
      | some sLoc =>
          simp only [hc] at h
          cases hvl : valLoc fp dst with
          | none => simp [hvl] at h
          | some dLoc =>
              simp only [hvl] at h
              cases hg : expectLocalGet body pos sLoc with
              | none => simp [hg] at h
              | some p1 =>
                  simp only [hg] at h
                  cases hs : expectLocalSet body p1 dLoc with
                  | none => simp [hs] at h
                  | some p2 =>
                      simp only [hs] at h; split at h; · cases h
                      cases h
                      exact ⟨[.localGet sLoc, .localSet dLoc],
                        (MatchesAt_of_expectLocalGet hg).trans (MatchesAt_of_expectLocalSet hs),
                        by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IsPlain]⟩
  | binary dst op opTy lhs rhs =>
      unfold checkOneIrInstr at h
      cases hcl : checkHolding hold fp lhs with
      | none => simp [hcl] at h
      | some lLoc =>
          simp only [hcl] at h
          cases hcr : checkHolding hold fp rhs with
          | none => simp [hcr] at h
          | some rLoc =>
              simp only [hcr] at h
              cases hvl : valLoc fp dst with
              | none => simp [hvl] at h
              | some dLoc =>
                  simp only [hvl] at h
                  cases hbo : checkBinaryOps body pos lLoc rLoc op opTy with
                  | none => simp [hbo] at h
                  | some p1 =>
                      simp only [hbo] at h
                      cases hs : expectLocalSet body p1 dLoc with
                      | none => simp [hs] at h
                      | some p2 =>
                          simp only [hs] at h; split at h; · cases h
                          cases h
                          have ⟨s1, hm1, hp1⟩ := checkBinaryOps_matches_plain hbo
                          exact ⟨s1 ++ [.localSet dLoc], hm1.trans (MatchesAt_of_expectLocalSet hs),
                            IsPlain_append hp1 (by simp [IsPlain])⟩
  | cast dst op srcTy dstTy src =>
      unfold checkOneIrInstr at h
      cases hcs : checkHolding hold fp src with
      | none => simp [hcs] at h
      | some sLoc =>
          simp only [hcs] at h
          cases hvl : valLoc fp dst with
          | none => simp [hvl] at h
          | some dLoc =>
              simp only [hvl] at h
              cases hco : checkCastOps body pos sLoc op srcTy dstTy with
              | none => simp [hco] at h
              | some p1 =>
                  simp only [hco] at h
                  cases hs : expectLocalSet body p1 dLoc with
                  | none => simp [hs] at h
                  | some p2 =>
                      simp only [hs] at h; split at h; · cases h
                      cases h
                      have ⟨s1, hm1, hp1⟩ := checkCastOps_matches_plain hco
                      exact ⟨s1 ++ [.localSet dLoc], hm1.trans (MatchesAt_of_expectLocalSet hs),
                        IsPlain_append hp1 (by simp [IsPlain])⟩
  | load dst width signed dstTy addr =>
      unfold checkOneIrInstr at h
      have hms : ¬(opt.memSize == 0) = true := fun hc => by simp [hc] at h
      simp only [hms, Bool.false_eq_true, ↓reduceIte] at h
      cases hca : checkHolding hold fp addr with
      | none => simp [hca] at h
      | some aLoc =>
          simp only [hca] at h
          cases hvl : valLoc fp dst with
          | none => simp [hvl] at h
          | some dLoc =>
              simp only [hvl] at h
              cases hg : expectLocalGet body pos aLoc with
              | none => simp [hg] at h
              | some p1 =>
                  simp only [hg] at h
                  cases hi : expectInstr body p1 with
                  | none => simp [hi] at h
                  | some pr =>
                      rcases pr with ⟨wIns, p2⟩; simp only [hi] at h
                      split at h; · cases h
                      rename_i hml
                      have hplW : IsPlain wIns := by
                        have hml' : matchesLoadInstr wIns width signed dstTy.is64 = true := by simpa using hml
                        cases dstTy.is64 <;> cases width <;> cases signed <;> cases wIns <;> simp [matchesLoadInstr] at hml' <;> simp [IsPlain]
                      have hmkEx : ∃ p3 sM, MatchesAt body p2 p3 sM ∧ (∀ i ∈ sM, IsPlain i) ∧
                          (match expectLocalSet body p3 dLoc with | none => none | some p4 => match setHolding hold dLoc (UInt32.ofNat dst) with | none => none | some hh => some (p4, hh)) = some (np, hold') := by
                        have hm2 := MatchesAt_of_expectInstr hi
                        by_cases hnm : (signed && !dstTy.is64 && decide (dstTy.bitWidth < 32)) = true
                        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hnm
                          simp only [hnm.1.1, hnm.1.2, hnm.2] at h
                          cases hmk : expectI32Mask body p2 dstTy.mask.toUInt32 with
                          | none => simp [hmk] at h
                          | some p3 =>
                              simp only [hmk] at h
                              obtain ⟨sM, hmM, hpM⟩ := checkI32Mask_matches_plain hmk
                              exact ⟨p3, sM, hmM, hpM, h⟩
                        · have hnm' : (if (signed && !dstTy.is64 && decide (dstTy.bitWidth < 32)) = true then expectI32Mask body p2 dstTy.mask.toUInt32 else some p2) = some p2 := ite_eq_right (fun hc => False.elim (hnm hc))
                          rw [hnm'] at h; exact ⟨p2, [], MatchesAt.refl body p2 hm2.2.1, by simp, h⟩
                      obtain ⟨p3, sM, hmM, hpM, htail⟩ := hmkEx
                      cases hs : expectLocalSet body p3 dLoc with
                      | none => simp [hs] at htail
                      | some p4 =>
                          simp only [hs] at htail
                          cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                          | none => simp [hsh] at htail
                          | some hh =>
                              simp only [hsh] at htail; cases htail
                              exact ⟨[.localGet aLoc, wIns] ++ sM ++ [.localSet dLoc],
                                (((MatchesAt_of_expectLocalGet hg).trans (MatchesAt_of_expectInstr hi)).trans hmM).trans (MatchesAt_of_expectLocalSet hs),
                                IsPlain_append (IsPlain_append (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> first | exact hplW | simp [IsPlain]) hpM) (by simp [IsPlain])⟩
  | store width addr val =>
      unfold checkOneIrInstr at h
      have hms : ¬(opt.memSize == 0) = true := fun hc => by simp [hc] at h
      simp only [hms, Bool.false_eq_true, ↓reduceIte] at h
      cases hca : checkHolding hold fp addr with
      | none => simp [hca] at h
      | some aLoc =>
          simp only [hca] at h
          cases hcv : checkHolding hold fp val with
          | none => simp [hcv] at h
          | some vLoc =>
              simp only [hcv] at h
              cases hvt : f.valueTypes[val]? with
              | none => simp [hvt] at h
              | some vTy =>
                  simp only [hvt] at h
                  cases hg1 : expectLocalGet body pos aLoc with
                  | none => simp [hg1] at h
                  | some p1 =>
                      simp only [hg1] at h
                      cases hg2 : expectLocalGet body p1 vLoc with
                      | none => simp [hg2] at h
                      | some p2 =>
                          simp only [hg2] at h
                          cases hi : expectInstr body p2 with
                          | none => simp [hi] at h
                          | some pr =>
                              rcases pr with ⟨wIns, p3⟩; simp only [hi] at h
                              split at h
                              · rename_i hms; cases h
                                have hplW : IsPlain wIns := by
                                  cases vTy.is64 <;> cases width <;> cases wIns <;> simp [matchesStoreInstr] at hms <;> simp [IsPlain]
                                exact ⟨[.localGet aLoc, .localGet vLoc, wIns],
                                  ((MatchesAt_of_expectLocalGet hg1).trans (MatchesAt_of_expectLocalGet hg2)).trans (MatchesAt_of_expectInstr hi),
                                  by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> first | exact hplW | simp [IsPlain]⟩
                              · cases h
  | call dst callee args =>
      unfold checkOneIrInstr at h
      cases hvl : valLoc fp dst with
      | none => simp [hvl] at h
      | some dLoc =>
          simp only [hvl] at h
          cases hcg : checkCallArgsGet body pos fp hold args 0 with
          | none => simp [hcg] at h
          | some p1 =>
              simp only [hcg] at h
              cases hi : expectInstr body p1 with
              | none => simp [hi] at h
              | some pr =>
                  rcases pr with ⟨cIns, p2⟩; simp only [hi] at h
                  cases cIns <;> simp at h
                  rename_i cIdx
                  rcases h with ⟨_, h⟩
                  cases hs : expectLocalSet body p2 dLoc with
                    | none => simp [hs] at h
                    | some p3 =>
                        simp only [hs] at h
                        cases hsh : setHolding hold dLoc (UInt32.ofNat dst) with
                        | none => simp [hsh] at h
                        | some hh =>
                            simp only [hsh] at h; cases h
                            have hm2 := MatchesAt_of_expectInstr hi
                            have ⟨s1, hm1, hp1⟩ := checkCallArgsGet_matches_plain (by
                              have hle := checkCallArgsGet_le hcg; have h1 := hm2.1; have h2 := hm2.2.1; omega) hcg
                            exact ⟨s1 ++ [.call cIdx, .localSet dLoc],
                        by simpa [List.append_assoc] using (hm1.trans hm2).trans (MatchesAt_of_expectLocalSet hs),
                        IsPlain_append hp1 (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IsPlain])⟩


/-! ### Section 7 (Top): `exec_blockInstrs_sim`, `CompiledFunc`, `evalV2Core_sim_wasm`, `validateWasmV2_sound`, `validateWasmV2_sound_trapped` -/

private theorem validateBlockInstrs_cons_split {m : ModuleV2} {f : FunctionV2}
    {ins : InstrV2} {rest : List InstrV2} {g0 b0 g2 b2 : List Bool}
    (h : validateBlockInstrs m f (ins :: rest) g0 b0 = some (g2, b2)) :
    ∃ g1 b1, validateBlockInstrs m f [ins] g0 b0 = some (g1, b1) ∧
      validateBlockInstrs m f rest g1 b1 = some (g2, b2) := by
  have hn : g0.length = f.valueTypes.length ∧ b0.length = f.valueTypes.length := by
    unfold validateBlockInstrs at h
    by_cases hlen : (g0.length != f.valueTypes.length || b0.length != f.valueTypes.length) = true
    · rw [ite_eq_left hlen] at h; cases h
    · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hlen; exact hlen
  cases ins with
  | const dst ty val =>
      unfold validateBlockInstrs at h
      simp only [hn.1, hn.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      cases hgd : g0[dst]? with
      | none => simp [hgd] at h
      | some gv =>
          cases gv with
          | true => simp [hgd] at h
          | false =>
              simp only [hgd] at h ⊢
              cases hdt : f.valueTypes[dst]? with
              | none => simp [hdt] at h
              | some dt =>
                  simp only [hdt] at h ⊢
                  by_cases heq : (dt == ty) = true
                  · simp only [heq, ↓reduceIte] at h ⊢
                    exact ⟨_, _, by simp [validateBlockInstrs, hn.1, hn.2, *], h⟩
                  · simp [heq] at h
  | copy dst src =>
      unfold validateBlockInstrs at h
      simp only [hn.1, hn.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      cases hgd : g0[dst]? with
      | none => simp [hgd] at h
      | some gv =>
          cases gv with
          | true => simp [hgd] at h
          | false =>
              simp only [hgd] at h ⊢
              cases hbs : b0[src]? with
              | none => simp [hbs] at h
              | some bv =>
                  cases bv with
                  | false => simp [hbs] at h
                  | true =>
                      simp only [hbs] at h ⊢
                      cases hdt : f.valueTypes[dst]? with
                      | none => simp [hdt] at h
                      | some dt =>
                          simp only [hdt] at h ⊢
                          cases hst : f.valueTypes[src]? with
                          | none => simp [hst] at h
                          | some st =>
                              simp only [hst] at h ⊢
                              by_cases heq : (dt == st) = true
                              · simp only [heq, ↓reduceIte] at h ⊢
                                exact ⟨_, _, by simp [validateBlockInstrs, hn.1, hn.2, *], h⟩
                              · simp [heq] at h
  | binary dst op opTy lhs rhs =>
      unfold validateBlockInstrs at h
      simp only [hn.1, hn.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      cases hgd : g0[dst]? with
      | none => simp [hgd] at h
      | some gv =>
          cases gv with
          | true => simp [hgd] at h
          | false =>
              simp only [hgd] at h ⊢
              cases hbl : b0[lhs]? with
              | none => simp [hbl] at h
              | some bl =>
                  cases bl with
                  | false => simp [hbl] at h
                  | true =>
                      simp only [hbl] at h ⊢
                      cases hbr : b0[rhs]? with
                      | none => simp [hbr] at h
                      | some br =>
                          cases br with
                          | false => simp [hbr] at h
                          | true =>
                              simp only [hbr] at h ⊢
                              cases hlt : f.valueTypes[lhs]? with
                              | none => simp [hlt] at h
                              | some lt =>
                                  simp only [hlt] at h ⊢
                                  cases hrt : f.valueTypes[rhs]? with
                                  | none => simp [hrt] at h
                                  | some rt =>
                                      simp only [hrt] at h ⊢
                                      cases hdt : f.valueTypes[dst]? with
                                      | none => simp [hdt] at h
                                      | some dt =>
                                          simp only [hdt] at h ⊢
                                          by_cases hok : ((lt == opTy) && (rt == opTy) && (dt == op.resultTy opTy)) = true
                                          · simp only [hok, ↓reduceIte] at h ⊢
                                            exact ⟨_, _, by simp [validateBlockInstrs, hn.1, hn.2, *], h⟩
                                          · simp [hok] at h
  | cast dst op srcTy dstTy src =>
      unfold validateBlockInstrs at h
      simp only [hn.1, hn.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      cases hgd : g0[dst]? with
      | none => simp [hgd] at h
      | some gv =>
          cases gv with
          | true => simp [hgd] at h
          | false =>
              simp only [hgd] at h ⊢
              cases hbs : b0[src]? with
              | none => simp [hbs] at h
              | some bv =>
                  cases bv with
                  | false => simp [hbs] at h
                  | true =>
                      simp only [hbs] at h ⊢
                      cases hst : f.valueTypes[src]? with
                      | none => simp [hst] at h
                      | some st =>
                          simp only [hst] at h ⊢
                          cases hdt : f.valueTypes[dst]? with
                          | none => simp [hdt] at h
                          | some dt =>
                              simp only [hdt] at h ⊢
                              by_cases hok : (castOpValid op srcTy dstTy && (st == srcTy) && (dt == dstTy)) = true
                              · simp only [hok, ↓reduceIte] at h ⊢
                                exact ⟨_, _, by simp [validateBlockInstrs, hn.1, hn.2, *], h⟩
                              · simp [hok] at h
  | load dst w s dstTy addr =>
      unfold validateBlockInstrs at h
      simp only [hn.1, hn.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hms : (m.memSize == 0) = true
      · simp [hms] at h
      · simp only [hms, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hgd : g0[dst]? with
        | none => simp [hgd] at h
        | some gv =>
            cases gv with
            | true => simp [hgd] at h
            | false =>
                simp only [hgd] at h ⊢
                cases hba : b0[addr]? with
                | none => simp [hba] at h
                | some ba =>
                    cases ba with
                    | false => simp [hba] at h
                    | true =>
                        simp only [hba] at h ⊢
                        cases hat : f.valueTypes[addr]? with
                        | none => simp [hat] at h
                        | some at_ =>
                            simp only [hat] at h ⊢
                            cases hdt : f.valueTypes[dst]? with
                            | none => simp [hdt] at h
                            | some dt =>
                                simp only [hdt] at h ⊢
                                by_cases hok : ((at_ == .u32) && decide (w.bits ≤ dstTy.bitWidth) && (dt == dstTy)) = true
                                · simp only [hok, ↓reduceIte] at h ⊢
                                  exact ⟨_, _, by simp [validateBlockInstrs, hn.1, hn.2, *], h⟩
                                · simp [hok] at h
  | store w addr val =>
      unfold validateBlockInstrs at h
      simp only [hn.1, hn.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hms : (m.memSize == 0) = true
      · simp [hms] at h
      · simp only [hms, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hba : b0[addr]? with
        | none => simp [hba] at h
        | some ba =>
            cases ba with
            | false => simp [hba] at h
            | true =>
                simp only [hba] at h ⊢
                cases hbv : b0[val]? with
                | none => simp [hbv] at h
                | some bv =>
                    cases bv with
                    | false => simp [hbv] at h
                    | true =>
                        simp only [hbv] at h ⊢
                        cases hat : f.valueTypes[addr]? with
                        | none => simp [hat] at h
                        | some at_ =>
                            simp only [hat] at h ⊢
                            cases hvt : f.valueTypes[val]? with
                            | none => simp [hvt] at h
                            | some vt =>
                                simp only [hvt] at h ⊢
                                by_cases hok : ((at_ == .u32) && decide (w.bits ≤ vt.bitWidth)) = true
                                · simp only [hok, ↓reduceIte] at h ⊢
                                  exact ⟨_, _, by simp [validateBlockInstrs, hn.1, hn.2, *], h⟩
                                · simp [hok] at h
  | call dst callee args =>
      unfold validateBlockInstrs at h
      simp only [hn.1, hn.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      cases hgd : g0[dst]? with
      | none => simp [hgd] at h
      | some gv =>
          cases gv with
          | true => simp [hgd] at h
          | false =>
              simp only [hgd] at h ⊢
              by_cases hok : checkCallArgs m f b0 callee args dst = true
              · simp only [hok, ↓reduceIte] at h ⊢
                exact ⟨_, _, by simp [validateBlockInstrs, hn.1, hn.2, *], h⟩
              · simp [hok] at h

private theorem exec_blockInstrs_sim {funcs : List FuncInstance} {opt : ModuleV2}
    {f : FunctionV2} {fp : WasmV2FuncPlan}
    {body : List Instr} {instrs : List InstrV2} {ii : Nat} {pos np : Nat}
    {defG defB defG2 defB2 : List Bool} {hold hold2 : List UInt32}
    {env : List UInt64} {funcIdx blockIdx fuel : Nat} {mem : List UInt8} {st : ExecState}
    {res : Except EvalErrorV2 (UInt64 × List UInt8 × Nat)}
    (hmemLe : opt.memSize ≤ 4294967296)
    (hmemLen : mem.length = opt.memSize)
    (hpad : st.mem = if opt.memSize == 0 then none else some (padMem opt.memSize mem))
    (hnoVal : f.valueTypes.length < noVal.toNat)
    (hpos : pos ≤ body.length)
    (hst : st.stack = [])
    (hsub : SubDef defB defG)
    (henvT : EnvTyped f defB env)
    (hlm : LocalsMatch f fp defB hold env st.locals)
    (hlocalTys : ∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
      ∃ (cur : WasmVal), st.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty)
    (hvalLocs : ∀ (id : Nat) (ty : IntTy), f.valueTypes[id]? = some ty →
      ∃ (loc : UInt32), fp.valLocals[id]? = some loc ∧ loc.toNat < fp.pcLocal.toNat)
    (hval : validateBlockInstrs opt f (instrs.drop ii) defG defB = some (defG2, defB2))
    (hchk : checkBlockInstrsAt opt f fp instrs ii hold body pos = some (np, hold2))
    (hfuncSig : ∀ (c : Nat) (cf : FunctionV2), opt.functions[c]? = some cf →
      ∃ (fn : FuncInstance), funcs[c]? = some fn ∧ fn.funcType.results = [wasmValType cf.retTy] ∧
        ∀ (cb0 : BlockV2), cf.blocks[0]? = some cb0 →
          fn.funcType.params.length = cb0.params.length ∧
          ∀ (k p : Nat) (ty : IntTy), cb0.params[k]? = some p → cf.valueTypes[p]? = some ty →
            fn.funcType.params[k]? = some (wasmValType ty))
    (hcallOk : ∀ (f1 : Nat) (callee : Nat) (cf : FunctionV2) (cb0 : BlockV2)
        (callArgs : List UInt64) (cenv : List UInt64) (m1 : List UInt8)
        (rv : UInt64) (m2 : List UInt8) (remF : Nat) (cst : ExecState),
      f1 < fuel →
      opt.functions[callee]? = some cf →
      cf.blocks[0]? = some cb0 →
      m1.length = opt.memSize →
      callArgs.length = cf.paramCount →
      bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs = .ok cenv →
      evalV2Core opt f1 m1 (.block callee 0 cenv) = .ok (rv, m2, remF) →
      cst.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize m1)) →
      ∃ wcf calleeRetSt fn,
        funcs[callee]? = some fn ∧
        fn.funcType.results = [wasmValType cf.retTy] ∧
        callArgs.length = fn.funcType.params.length ∧
        argsMatchTypes (List.zipWith (fun p v => match cf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs) fn.funcType.params = true ∧
        remF ≤ f1 ∧ m2.length = opt.memSize ∧ maskVal cf.retTy rv = rv ∧
        calleeRetSt.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize m2)) ∧
        calleeRetSt.effects = cst.effects ∧
        execSInstrs funcs wcf
          { stack := [],
            locals := List.zipWith (fun p v => match cf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs ++ fn.extraLocalTypes.map WasmVal.zero,
            mem := cst.mem, ctrlDepth := cst.ctrlDepth + 1,
            peakStack := cst.peakStack, peakCtrl := max cst.peakCtrl (cst.ctrlDepth + 1),
            steps := cst.steps + 1, effects := cst.effects }
          fn.body = .ret (encodeWasmVal cf.retTy rv) calleeRetSt)
    (hcallTrap : ∀ (f1 : Nat) (callee : Nat) (cf : FunctionV2) (cb0 : BlockV2)
        (callArgs : List UInt64) (cenv : List UInt64) (m1 : List UInt8) (cst : ExecState),
      f1 < fuel →
      opt.functions[callee]? = some cf →
      cf.blocks[0]? = some cb0 →
      m1.length = opt.memSize →
      callArgs.length = cf.paramCount →
      bindParams cf.valueTypes.length cf.valueTypes cb0.params callArgs = .ok cenv →
      evalV2Core opt f1 m1 (.block callee 0 cenv) = .error .trapped →
      cst.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize m1)) →
      ∃ wcf fn,
        funcs[callee]? = some fn ∧
        callArgs.length = fn.funcType.params.length ∧
        argsMatchTypes (List.zipWith (fun p v => match cf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs) fn.funcType.params = true ∧
        execSInstrs funcs wcf
          { stack := [],
            locals := List.zipWith (fun p v => match cf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs ++ fn.extraLocalTypes.map WasmVal.zero,
            mem := cst.mem, ctrlDepth := cst.ctrlDepth + 1,
            peakStack := cst.peakStack, peakCtrl := max cst.peakCtrl (cst.ctrlDepth + 1),
            steps := cst.steps + 1, effects := cst.effects }
          fn.body = .trap .unreachable)
    (heval : evalV2Core opt fuel mem (.instrs funcIdx blockIdx (instrs.drop ii) env) = res)
    (hresKind : (∃ rv fm rf, res = .ok (rv, fm, rf)) ∨ res = .error .trapped) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) ∧
      ((∃ wfuel, res = .error .trapped ∧ execSInstrs funcs wfuel st (seg.map .plain) = .trap .unreachable) ∨
       (∃ wfuel st' mem' env' f_after,
          f_after ≤ fuel ∧
          mem'.length = opt.memSize ∧
          st'.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize mem')) ∧
          st'.stack = [] ∧ st'.ctrlDepth = st.ctrlDepth ∧ st'.effects = st.effects ∧
          SubDef defB2 defG2 ∧
          EnvTyped f defB2 env' ∧
          LocalsMatch f fp defB2 hold2 env' st'.locals ∧
          (∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
            ∃ (cur : WasmVal), st'.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty) ∧
          st'.locals[fp.pcLocal.toNat]? = st.locals[fp.pcLocal.toNat]? ∧
          execSInstrs funcs wfuel st (seg.map .plain) = .next st' ∧
          evalV2Core opt f_after mem' (.instrs funcIdx blockIdx [] env') = res)) := by
  have hnotMis : ∀ e, res = .error e → e = .trapped := fun e he => by
    rcases hresKind with ⟨_, _, _, hr⟩ | hr <;> rw [hr] at he <;> cases he; rfl
  cases hi : instrs[ii]? with
  | none =>
      have hge : instrs.length ≤ ii := List.getElem?_eq_none_iff.mp hi
      rw [List.drop_eq_nil_of_le hge] at hval heval
      simp only [validateBlockInstrs] at hval; cases hval
      rw [checkBlockInstrsAt_step_none hi] at hchk; cases hchk
      refine ⟨[], MatchesAt.refl body pos hpos, by simp, Or.inr ⟨1, st, mem, env, fuel,
        Nat.le_refl _, hmemLen, hpad, hst, rfl, rfl, hsub, henvT, hlm, hlocalTys, rfl,
        by simp [execSInstrs], heval⟩⟩
  | some ins =>
      have hlt : ii < instrs.length := (List.getElem?_eq_some_iff.mp hi).1
      have hdrop : instrs.drop ii = ins :: instrs.drop (ii + 1) := by
        rw [List.drop_eq_getElem_cons hlt]; simp [List.getElem?_eq_getElem hlt] at hi; simp [hi]
      rw [hdrop] at hval heval
      rw [checkBlockInstrsAt_step_some hi] at hchk
      cases hco : checkOneIrInstr opt f fp hold body pos ins with
      | none => simp [hco] at hchk
      | some pr =>
          rcases pr with ⟨p1, hold1⟩; simp only [hco] at hchk
          -- Split validateBlockInstrs on (ins :: rest) into head [ins] + tail rest
          have hvalSplit : ∃ defG1 defB1,
              validateBlockInstrs opt f [ins] defG defB = some (defG1, defB1) ∧
              validateBlockInstrs opt f (instrs.drop (ii + 1)) defG1 defB1 = some (defG2, defB2) :=
            validateBlockInstrs_cons_split hval
          obtain ⟨defG1, defB1, hvalHead, hvalTail⟩ := hvalSplit
          have hstep : ∃ seg1, MatchesAt body pos p1 seg1 ∧ (∀ i ∈ seg1, IsPlain i) ∧
              ((∃ w1, res = .error .trapped ∧ execSInstrs funcs w1 st (seg1.map .plain) = .trap .unreachable) ∨
               (∃ w1 st1 mem1 env1 f1,
                  f1 ≤ fuel ∧
                  mem1.length = opt.memSize ∧
                  st1.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize mem1)) ∧
                  st1.stack = [] ∧ st1.ctrlDepth = st.ctrlDepth ∧ st1.effects = st.effects ∧
                  SubDef defB1 defG1 ∧
                  EnvTyped f defB1 env1 ∧
                  LocalsMatch f fp defB1 hold1 env1 st1.locals ∧
                  (∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
                    ∃ (cur : WasmVal), st1.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty) ∧
                  st1.locals[fp.pcLocal.toNat]? = st.locals[fp.pcLocal.toNat]? ∧
                  execSInstrs funcs w1 st (seg1.map .plain) = .next st1 ∧
                  evalV2Core opt f1 mem1 (.instrs funcIdx blockIdx (instrs.drop (ii + 1)) env1) = res)) := by
            by_cases hcall : ∃ d c a, ins = .call d c a
            · obtain ⟨d, c, a, rfl⟩ := hcall
              exact exec_blockInstrs_call hmemLen hpad hnoVal hpos hst hsub henvT hlm hlocalTys hvalLocs
                hvalHead hco hfuncSig hcallOk hcallTrap heval hresKind
            · have hnc : ∀ d c a, ins ≠ .call d c a := fun d c a hc => hcall ⟨d, c, a, hc⟩
              obtain ⟨seg1, w1, hm1, hp1, st1, mem1, env1, hml1, hpd1, hst1, hcd1, hef1, hsub1, henv1, hlm1, hltys1, hpc1, he1, hev1⟩ :=
                exec_instrs_step_noncall hmemLe hmemLen hpad hnoVal hpos hst hsub henvT hlm hlocalTys
                  hvalLocs hvalHead hco hnc heval hnotMis
              exact ⟨seg1, hm1, hp1, Or.inr ⟨w1, st1, mem1, env1, fuel, Nat.le_refl _, hml1, hpd1,
                hst1, hcd1, hef1, hsub1, henv1, hlm1, hltys1, hpc1, he1, hev1⟩⟩
          obtain ⟨seg1, hm1, hp1, hstOrTr⟩ := hstep
          have hseg2Ex : ∃ seg2, MatchesAt body p1 np seg2 ∧ (∀ i ∈ seg2, IsPlain i) := by
            have haux : ∀ (d j p : Nat) (hd : List UInt32),
                instrs.length - j ≤ d → p ≤ body.length →
                checkBlockInstrsAt opt f fp instrs j hd body p = some (np, hold2) →
                ∃ seg2, MatchesAt body p np seg2 ∧ (∀ i ∈ seg2, IsPlain i) := by
              intro d; induction d with
              | zero =>
                  intro j p hd hle hp hck
                  have hnone : instrs[j]? = none := List.getElem?_eq_none_iff.mpr (by omega)
                  rw [checkBlockInstrsAt_step_none hnone] at hck; cases hck
                  exact ⟨[], MatchesAt.refl body _ hp, by simp⟩
              | succ d ihd =>
                  intro j p hd hle hp hck
                  cases hi' : instrs[j]? with
                  | none =>
                      rw [checkBlockInstrsAt_step_none hi'] at hck; cases hck
                      exact ⟨[], MatchesAt.refl body _ hp, by simp⟩
                  | some ins' =>
                      rw [checkBlockInstrsAt_step_some hi'] at hck
                      cases hco' : checkOneIrInstr opt f fp hd body p ins' with
                      | none => simp [hco'] at hck
                      | some pr' =>
                          rcases pr' with ⟨p2, hold2'⟩; simp only [hco'] at hck
                          obtain ⟨s1, hs1m, hs1p⟩ := checkOneIrInstr_matches_plain hco'
                          have hlt' := (List.getElem?_eq_some_iff.mp hi').1
                          obtain ⟨s2, hs2m, hs2p⟩ := ihd (j + 1) p2 hold2' (by omega) hs1m.2.1 hck
                          exact ⟨s1 ++ s2, hs1m.trans hs2m, IsPlain_append hs1p hs2p⟩
            exact haux (instrs.length - (ii + 1)) (ii + 1) p1 hold1 (Nat.le_refl _) hm1.2.1 hchk
          rcases hstOrTr with ⟨w1, hresTr, heTr⟩ | ⟨w1, st1, mem1, env1, f1, hf1Le, hml1, hpd1, hst1, hcd1, hef1, hsub1, henv1, hlm1, hltys1, hpc1, he1, hev1⟩
          · obtain ⟨seg2, hm2, hp2⟩ := hseg2Ex
            refine ⟨seg1 ++ seg2, hm1.trans hm2, IsPlain_append hp1 hp2,
              Or.inl ⟨w1, hresTr, by simpa [List.map_append] using execSInstrs_append_term heTr (fun _ hc => by cases hc)⟩⟩
          · obtain ⟨seg2, hm2, hp2, hrest⟩ :=
              exec_blockInstrs_sim hmemLe hml1 hpd1 hnoVal hm1.2.1 hst1 hsub1 henv1 hlm1 hltys1 hvalLocs
                hvalTail hchk hfuncSig
                (fun f' c cf cb0 ca ce m1 rv m2 rf cst hlt' => hcallOk f' c cf cb0 ca ce m1 rv m2 rf cst (by omega))
                (fun f' c cf cb0 ca ce m1 cst hlt' => hcallTrap f' c cf cb0 ca ce m1 cst (by omega))
                hev1 hresKind
            refine ⟨seg1 ++ seg2, hm1.trans hm2, IsPlain_append hp1 hp2, ?_⟩
            rcases hrest with ⟨w2, hresTr, heTr⟩ | ⟨w2, st2, mem2, env2, f2, hf2Le, hml2, hpd2, hst2, hcd2, hef2, hsub2, henv2, hlm2, hltys2, hpc2, he2, hev2⟩
            · exact Or.inl ⟨w1 + w2, hresTr, by simpa [List.map_append] using execSInstrs_append_next he1 heTr (by simp)⟩
            · exact Or.inr ⟨w1 + w2, st2, mem2, env2, f2, by omega, hml2, hpd2, hst2,
                hcd2.trans hcd1, hef2.trans hef1, hsub2, henv2, hlm2, hltys2, hpc2.trans hpc1,
                by simpa [List.map_append] using execSInstrs_append_next he1 he2 (by simp), hev2⟩
termination_by instrs.length - ii
decreasing_by
  have := (List.getElem?_eq_some_iff.mp hi).1; omega


private theorem checkEdgeTransfer_matches_plain {f : FunctionV2} {fp : WasmV2FuncPlan}
    {hold : List UInt32} {body : List Instr} {pos np target : Nat}
    {args : List Nat} {expectedBrDepth : UInt32}
    (hpos : pos ≤ body.length)
    (h : checkEdgeTransfer f fp hold body pos target args expectedBrDepth = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) := by
  unfold checkEdgeTransfer at h
  cases htb : f.blocks[target]? with
  | none => simp [htb] at h
  | some tb =>
      simp only [htb] at h
      split at h; · cases h
      split at h; · cases h
      cases h1 : checkCallArgsGet body pos fp hold args 0 with
      | none => simp [h1] at h
      | some p1 =>
          simp only [h1] at h
          cases h2 : checkEdgeSetsRev body p1 fp tb.params tb.params.length with
          | none => simp [h2] at h
          | some p2 =>
              simp only [h2] at h
              cases h3 : expectI32Const body p2 (UInt32.ofNat target) with
              | none => simp [h3] at h
              | some p3 =>
                  simp only [h3] at h
                  cases h4 : expectLocalSet body p3 fp.pcLocal with
                  | none => simp [h4] at h
                  | some p4 =>
                      simp only [h4] at h
                      cases h5 : expectInstr body p4 with
                      | none => simp [h5] at h
                      | some pr =>
                          rcases pr with ⟨ins, p5⟩; simp only [h5] at h
                          cases ins <;> simp at h; rcases h with ⟨_, rfl⟩
                          obtain ⟨s1, hm1, hp1⟩ := checkCallArgsGet_matches_plain hpos h1
                          have hrevP : ∀ rem q q', q ≤ body.length → checkEdgeSetsRev body q fp tb.params rem = some q' →
                              ∃ seg, MatchesAt body q q' seg ∧ (∀ i ∈ seg, IsPlain i) := by
                            intro rem; induction rem with
                            | zero => intro q q' hq hh; simp [checkEdgeSetsRev] at hh; cases hh; exact ⟨[], MatchesAt.refl body q hq, by simp⟩
                            | succ r ih =>
                                intro q q' hq hh; simp only [checkEdgeSetsRev] at hh
                                cases hp : tb.params[r]? with
                                | none => simp [hp] at hh
                                | some p =>
                                    simp only [hp] at hh
                                    cases hv : valLoc fp p with
                                    | none => simp [hv] at hh
                                    | some l =>
                                        simp only [hv] at hh
                                        cases hs : expectLocalSet body q l with
                                        | none => simp [hs] at hh
                                        | some q1 =>
                                            simp only [hs] at hh
                                            have hm := MatchesAt_of_expectLocalSet hs
                                            obtain ⟨s2, hm2, hp2⟩ := ih q1 q' hm.2.1 hh
                                            exact ⟨[.localSet l] ++ s2, hm.trans hm2, IsPlain_append (by simp [IsPlain]) hp2⟩
                          obtain ⟨s2, hm2, hp2⟩ := hrevP tb.params.length p1 p2 hm1.2.1 h2
                          exact ⟨s1 ++ s2 ++ [.i32Const _, .localSet fp.pcLocal, .br _],
                            by simpa [List.append_assoc] using ((((hm1.trans hm2).trans (MatchesAt_of_expectI32Const h3)).trans
                              (MatchesAt_of_expectLocalSet h4)).trans (MatchesAt_of_expectInstr h5)),
                            IsPlain_append (IsPlain_append hp1 hp2) (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> simp [IsPlain])⟩

private theorem checkBlockInstrsAt_matches_plain {opt : ModuleV2} {f : FunctionV2}
    {fp : WasmV2FuncPlan} {body : List Instr} {instrs : List InstrV2}
    {ii : Nat} {hl hold1 : List UInt32} {q p1 : Nat}
    (hq : q ≤ body.length)
    (hh : checkBlockInstrsAt opt f fp instrs ii hl body q = some (p1, hold1)) :
    ∃ seg, MatchesAt body q p1 seg ∧ (∀ i ∈ seg, IsPlain i) := by
  cases hget : instrs[ii]? with
  | none =>
      rw [checkBlockInstrsAt_step_none hget] at hh; cases hh
      exact ⟨[], MatchesAt.refl body q hq, by simp⟩
  | some ins =>
      rw [checkBlockInstrsAt_step_some hget] at hh
      cases hc : checkOneIrInstr opt f fp hl body q ins with
      | none => simp [hc] at hh
      | some pr2 =>
          rcases pr2 with ⟨q1, hl1⟩; simp only [hc] at hh
          obtain ⟨s1, hm1, hp1⟩ := checkOneIrInstr_matches_plain hc
          obtain ⟨s2, hm2, hp2⟩ := checkBlockInstrsAt_matches_plain hm1.2.1 hh
          exact ⟨s1 ++ s2, hm1.trans hm2, IsPlain_append hp1 hp2⟩
termination_by instrs.length - ii
decreasing_by
  have := (List.getElem?_eq_some_iff.mp hget).1; omega

private theorem checkBlock_parse_shape {opt : ModuleV2} {f : FunctionV2} {fp : WasmV2FuncPlan}
    {body : List Instr} {pos np blkIdx numBlocks : Nat} {blk : BlockV2}
    (hpos : pos ≤ body.length)
    (h : checkBlock opt f fp body pos blkIdx blk numBlocks = some np) :
    ∃ sh : BlockShape, MatchesAt body pos np sh.toRaw ∧
      (match sh with
        | .flat raw => ∀ i ∈ raw, IsPlain i
        | .brIf pre t e => (∀ i ∈ pre, IsPlain i) ∧ (∀ i ∈ t, IsPlain i) ∧ (∀ i ∈ e, IsPlain i)) := by
  unfold checkBlock at h
  split at h; · cases h
  cases hih : initBlockHoldingAt fp blk.params 0 (List.replicate fp.pcLocal.toNat noVal) with
  | none => simp [hih] at h
  | some hold0 =>
      simp only [hih] at h
      cases hbi : checkBlockInstrsAt opt f fp blk.instrs 0 hold0 body pos with
      | none => simp [hbi] at h
      | some pr =>
          rcases pr with ⟨p1, hold1⟩; simp only [hbi] at h
          have hpre : ∃ sPre, MatchesAt body pos p1 sPre ∧ (∀ i ∈ sPre, IsPlain i) :=
            checkBlockInstrsAt_matches_plain hpos hbi
          obtain ⟨sPre, hmPre, hpPre⟩ := hpre
          cases ht : blk.term with
          | jump target args =>
              simp only [ht] at h
              obtain ⟨sE, hmE, hpE⟩ := checkEdgeTransfer_matches_plain hmPre.2.1 h
              exact ⟨.flat (sPre ++ sE), by simpa [BlockShape.toRaw] using hmPre.trans hmE, IsPlain_append hpPre hpE⟩
          | brIf cond tt ta et ea =>
              simp only [ht] at h
              cases hcc : checkHolding hold1 fp cond with
              | none => simp [hcc] at h
              | some cLoc =>
                  simp only [hcc] at h
                  cases hct : f.valueTypes[cond]? with
                  | none => simp [hct] at h
                  | some cTy =>
                      simp only [hct] at h
                      cases hg : expectLocalGet body p1 cLoc with
                      | none => simp [hg] at h
                      | some p2 =>
                          simp only [hg] at h
                          have hm2 := MatchesAt_of_expectLocalGet hg
                          have h2b : ∃ p2b sC, MatchesAt body p2 p2b sC ∧ (∀ i ∈ sC, IsPlain i) ∧
                              (match expectInstr body p2b with
                               | some (.if_ .empty, p3) =>
                                   match checkEdgeTransfer f fp hold1 body p3 tt ta (UInt32.ofNat (numBlocks - blkIdx)) with
                                   | none => none
                                   | some p4 =>
                                       match expectInstr body p4 with
                                       | some (.else_, p5) =>
                                           match checkEdgeTransfer f fp hold1 body p5 et ea (UInt32.ofNat (numBlocks - blkIdx)) with
                                           | none => none
                                           | some p6 =>
                                               match expectInstr body p6 with
                                               | some (.end, p7) => some p7
                                               | _ => none
                                       | _ => none
                               | _ => none) = some np := by
                            by_cases h64 : cTy.is64 = true
                            · simp only [h64, ↓reduceIte] at h
                              cases h0 : expectI64Const body p2 0 with
                              | none => simp [h0] at h
                              | some p2a =>
                                  simp only [h0] at h
                                  cases hne : expectInstr body p2a with
                                  | none => simp [hne] at h
                                  | some pr =>
                                      rcases pr with ⟨ins, p2b⟩; simp only [hne] at h
                                      cases ins <;> simp at h
                                      exact ⟨p2b, [.i64Const 0, .i64Ne], (MatchesAt_of_expectI64Const h0).trans (MatchesAt_of_expectInstr hne),
                                        by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IsPlain], h⟩
                            · simp only [h64, Bool.false_eq_true, ↓reduceIte] at h
                              exact ⟨p2, [], MatchesAt.refl body p2 hm2.2.1, by simp, h⟩
                          obtain ⟨p2b, sC, hmC, hpC, hrest⟩ := h2b
                          cases hif : expectInstr body p2b with
                          | none => simp [hif] at hrest
                          | some pr1 =>
                              rcases pr1 with ⟨i1, p3⟩; simp only [hif] at hrest
                              cases i1 <;> try (simp at hrest)
                              rename_i bt; cases bt <;> simp at hrest
                              cases he1 : checkEdgeTransfer f fp hold1 body p3 tt ta (UInt32.ofNat (numBlocks - blkIdx)) with
                              | none => simp [he1] at hrest
                              | some p4 =>
                                  simp only [he1] at hrest
                                  cases hel : expectInstr body p4 with
                                  | none => simp [hel] at hrest
                                  | some pr2 =>
                                      rcases pr2 with ⟨i2, p5⟩; simp only [hel] at hrest
                                      cases i2 <;> simp at hrest
                                      cases he2 : checkEdgeTransfer f fp hold1 body p5 et ea (UInt32.ofNat (numBlocks - blkIdx)) with
                                      | none => simp [he2] at hrest
                                      | some p6 =>
                                          simp only [he2] at hrest
                                          cases hend : expectInstr body p6 with
                                          | none => simp [hend] at hrest
                                          | some pr3 =>
                                              rcases pr3 with ⟨i3, p7⟩; simp only [hend] at hrest
                                              cases i3 <;> simp at hrest; cases hrest
                                              have hmIf := MatchesAt_of_expectInstr hif
                                              have hmEl := MatchesAt_of_expectInstr hel
                                              have hmEnd := MatchesAt_of_expectInstr hend
                                              obtain ⟨sT, hmT, hpT⟩ := checkEdgeTransfer_matches_plain hmIf.2.1 he1
                                              obtain ⟨sE, hmE, hpE⟩ := checkEdgeTransfer_matches_plain hmEl.2.1 he2
                                              refine ⟨.brIf (sPre ++ [.localGet cLoc] ++ sC) sT sE, ?_,
                                                ⟨IsPlain_append (IsPlain_append hpPre (by simp [IsPlain])) hpC, hpT, hpE⟩⟩
                                              have hAll := ((((((hmPre.trans hm2).trans hmC).trans hmIf).trans hmT).trans hmEl).trans hmE).trans hmEnd
                                              simpa [BlockShape.toRaw, List.append_assoc] using hAll
          | ret val =>
              simp only [ht] at h
              cases hc : checkHolding hold1 fp val with
              | none => simp [hc] at h
              | some vLoc =>
                  simp only [hc] at h
                  cases hg : expectLocalGet body p1 vLoc with
                  | none => simp [hg] at h
                  | some p2 =>
                      simp only [hg] at h
                      cases hr : expectInstr body p2 with
                      | none => simp [hr] at h
                      | some pr =>
                          rcases pr with ⟨ins, p3⟩; simp only [hr] at h
                          cases ins <;> simp at h; cases h
                          exact ⟨.flat (sPre ++ [.localGet vLoc, .ret]),
                            by simpa [BlockShape.toRaw, List.append_assoc] using (hmPre.trans (MatchesAt_of_expectLocalGet hg)).trans (MatchesAt_of_expectInstr hr),
                            IsPlain_append hpPre (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IsPlain])⟩
          | trap =>
              simp only [ht] at h
              cases hu : expectInstr body p1 with
              | none => simp [hu] at h
              | some pr =>
                  rcases pr with ⟨ins, p2⟩; simp only [hu] at h
                  cases ins <;> simp at h; cases h
                  exact ⟨.flat (sPre ++ [.unreachable]),
                    by simpa [BlockShape.toRaw] using hmPre.trans (MatchesAt_of_expectInstr hu),
                    IsPlain_append hpPre (by simp [IsPlain])⟩

private theorem checkBlocksAt_parse_shapes {opt : ModuleV2} {f : FunctionV2} {fp : WasmV2FuncPlan}
    {body : List Instr} {pos np bk numBlocks : Nat}
    (hpos : pos ≤ body.length)
    (h : checkBlocksAt opt f fp body pos bk numBlocks = some np) :
    ∃ shs : List BlockShape,
      shs.length = numBlocks - bk ∧
      MatchesAt body pos np (shs.flatMap (fun sh => .end :: sh.toRaw)) ∧
      (∀ sh ∈ shs, match sh with
        | .flat raw => ∀ i ∈ raw, IsPlain i
        | .brIf pre t e => (∀ i ∈ pre, IsPlain i) ∧ (∀ i ∈ t, IsPlain i) ∧ (∀ i ∈ e, IsPlain i)) ∧
      (∀ k blk sh, f.blocks[bk + k]? = some blk → shs[k]? = some sh →
        ∃ q q', MatchesAt body q q' sh.toRaw ∧
          checkBlock opt f fp body q (bk + k) blk numBlocks = some q') := by
  by_cases hge : bk ≥ numBlocks
  · rw [checkBlocksAt_unfold] at h; simp only [hge, ↓reduceIte] at h; cases h
    exact ⟨[], by simp; omega, by simpa using MatchesAt.refl body pos hpos, by simp, fun _ _ _ _ hs => by simp at hs⟩
  · rw [checkBlocksAt_unfold] at h; simp only [hge, ↓reduceIte] at h
    cases he : expectInstr body pos with
    | none => simp [he] at h
    | some pr =>
        rcases pr with ⟨eIns, p1⟩; simp only [he] at h
        cases eIns <;> simp at h
        cases hb : f.blocks[bk]? with
        | none => simp [hb] at h
        | some blk =>
            simp only [hb] at h
            cases hcb : checkBlock opt f fp body p1 bk blk numBlocks with
            | none => simp [hcb] at h
            | some p2 =>
                simp only [hcb] at h
                have hmE := MatchesAt_of_expectInstr he
                obtain ⟨sh, hmSh, hpSh⟩ := checkBlock_parse_shape hmE.2.1 hcb
                obtain ⟨shs, hlen, hmRest, hpRest, hget⟩ := checkBlocksAt_parse_shapes hmSh.2.1 h
                refine ⟨sh :: shs, by simp only [List.length_cons]; omega,
                  by simpa [List.flatMap_cons, List.append_assoc] using (hmE.trans hmSh).trans hmRest,
                  fun s hs => by cases hs with | head => exact hpSh | tail _ ht => exact hpRest s ht,
                  ?_⟩
                intro k blk' sh' hblk' hsh'
                cases k with
                | zero =>
                    simp only [Nat.add_zero] at hblk'; rw [hb] at hblk'; cases hblk'
                    simp at hsh'; cases hsh'
                    exact ⟨p1, p2, hmSh, hcb⟩
                | succ k' =>
                    have hadd : bk + (k' + 1) = bk + 1 + k' := by omega
                    rw [hadd] at hblk' ⊢
                    exact hget k' blk' sh' hblk' (by simpa using hsh')
termination_by numBlocks - bk


/-! ### Section 7 (Main): `CompiledFunc`, `checkFunctionBool_compile`, `evalV2Core_sim_wasm`, `validateWasmV2_sound`, `validateWasmV2_sound_trapped` -/

private structure CompiledFunc (opt : ModuleV2) (f : FunctionV2) (fp : WasmV2FuncPlan)
    (cb : CodeBody) (fn : FuncInstance) where
  extra : List ValType
  sMask : List Instr
  labels : List UInt32
  defLbl : UInt32
  shs : List BlockShape
  hExtra : fn.extraLocalTypes = extra
  hExtraNonEmpty : 0 < extra.length
  hft : checkFuncType f fn.funcType = true
  hnbPos : 0 < f.blocks.length
  hnbLt : f.blocks.length < noVal.toNat
  hnvLt : f.valueTypes.length < noVal.toNat
  hshsLen : shs.length = f.blocks.length
  hpcEq : fp.pcLocal.toNat = f.paramCount + extra.length - 1
  hpcTy : localHasType f extra fp.pcLocal .i32 = true
  hvalLocs : ∀ (id : Nat) (ty : IntTy), f.valueTypes[id]? = some ty →
    ∃ (loc : UInt32), fp.valLocals[id]? = some loc ∧ loc.toNat < fp.pcLocal.toNat ∧
      localHasType f extra loc (wasmValType ty) = true
  hentryLocs : ∀ pi, pi < f.paramCount →
    ∃ b0 pid, f.blocks[0]? = some b0 ∧ b0.params[pi]? = some pid ∧
      fp.valLocals[pid]? = some (UInt32.ofNat pi)
  hentryMask : ∃ p1, MatchesAt cb.body 0 p1 sMask ∧ (∀ i ∈ sMask, IsPlain i) ∧
    checkEntryParamMasksAt f cb.body 0 0 f.paramCount = some p1
  hlabels : labels.length = f.blocks.length ∧ defLbl.toNat = f.blocks.length - 1 ∧
    checkBrTableLabelsAt labels 0 = true
  hbody : fn.body = sMask.map .plain ++
    [.loop .empty (wrapBlockRange [.plain (.localGet fp.pcLocal), .plain (.brTable labels defLbl)]
      (shs.map BlockShape.toSInstrs) ++ [.plain .unreachable]), .plain .unreachable]
  hshsPlain : ∀ sh ∈ shs, match sh with
    | .flat raw => ∀ i ∈ raw, IsPlain i
    | .brIf pre t e => (∀ i ∈ pre, IsPlain i) ∧ (∀ i ∈ t, IsPlain i) ∧ (∀ i ∈ e, IsPlain i)
  hblks : ∀ bk blk sh, f.blocks[bk]? = some blk → shs[bk]? = some sh →
    ∃ pos np, MatchesAt cb.body pos np sh.toRaw ∧
      checkBlock opt f fp cb.body pos bk blk f.blocks.length = some np
  hfval : validateFunctionV2 opt f = true

private theorem checkEntryParamMasksAt_matches_plain {f : FunctionV2} {body : List Instr}
    {pos np k : Nat} (hpos : pos ≤ body.length)
    (h : checkEntryParamMasksAt f body pos k f.paramCount = some np) :
    ∃ seg, MatchesAt body pos np seg ∧ (∀ i ∈ seg, IsPlain i) := by
  by_cases hge : k ≥ f.paramCount
  · rw [checkEntryParamMasksAt_unfold] at h; simp only [hge, ↓reduceIte] at h; cases h
    exact ⟨[], MatchesAt.refl body pos hpos, by simp⟩
  · rw [checkEntryParamMasksAt_unfold] at h; simp only [hge, ↓reduceIte] at h
    cases hb0 : f.blocks[0]? with
    | none => simp [hb0] at h
    | some b0 =>
        simp only [hb0] at h
        cases hp : b0.params[k]? with
        | none => simp [hp] at h
        | some pid =>
            simp only [hp] at h
            cases hty : f.valueTypes[pid]? with
            | none => simp [hty] at h
            | some pTy =>
                simp only [hty] at h
                by_cases hnar : (!pTy.is64 && pTy.bitWidth < 32) = true
                · simp only [hnar, ↓reduceIte] at h
                  cases h1 : expectLocalGet body pos (UInt32.ofNat k) with
                  | none => simp [h1] at h
                  | some p1 =>
                      simp only [h1] at h
                      cases h2 : expectI32Mask body p1 pTy.mask.toUInt32 with
                      | none => simp [h2] at h
                      | some p2 =>
                          simp only [h2] at h
                          cases h3 : expectLocalSet body p2 (UInt32.ofNat k) with
                          | none => simp [h3] at h
                          | some p3 =>
                              simp only [h3] at h
                              have hm1 := MatchesAt_of_expectLocalGet h1
                              have hm2 := MatchesAt_of_expectI32Mask h2
                              have hm3 := MatchesAt_of_expectLocalSet h3
                              obtain ⟨sRest, hmRest, hpRest⟩ :=
                                checkEntryParamMasksAt_matches_plain hm3.2.1 h
                              refine ⟨[.localGet (UInt32.ofNat k)] ++ [.i32Const pTy.mask.toUInt32, .i32And] ++ [.localSet (UInt32.ofNat k)] ++ sRest,
                                ((hm1.trans hm2).trans hm3).trans hmRest, ?_⟩
                              exact IsPlain_append (IsPlain_append (IsPlain_append (by simp [IsPlain])
                                (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IsPlain]))
                                (by simp [IsPlain])) hpRest
                · simp only [hnar, Bool.false_eq_true, ↓reduceIte] at h
                  exact checkEntryParamMasksAt_matches_plain hpos h



/-! ### Section 7 (E2E): `checkFunctionBool_compile`, `evalV2Core_loop_sim`, `validateWasmV2_sound`, `validateWasmV2_sound_trapped` -/

private theorem checkFunctionBool_compile {opt : ModuleV2} {f : FunctionV2} {fp : WasmV2FuncPlan}
    {cb : CodeBody} {fn : FuncInstance} {extra : List ValType}
    (hfval : validateFunctionV2 opt f = true)
    (hft : checkFuncType f fn.funcType = true)
    (hExtra : fn.extraLocalTypes = extra)
    (hex : expandLocalGroups cb.localGroups = some extra)
    (hstruct : structureBody cb.body = some fn.body)
    (hcb : checkFunctionBool opt f fp cb = true) :
    Nonempty (CompiledFunc opt f fp cb fn) := by
  unfold checkFunctionBool at hcb; dsimp only at hcb
  by_cases hbad0 : (f.blocks.length == 0 || decide (f.blocks.length ≥ noVal.toNat) || decide (f.valueTypes.length ≥ noVal.toNat)) = true
  · simp [hbad0] at hcb
  · simp only [hbad0, Bool.false_eq_true, ↓reduceIte] at hcb
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hbad0
    have hnbPos : 0 < f.blocks.length := by omega
    have hnbLt : f.blocks.length < noVal.toNat := by omega
    have hnvLt : f.valueTypes.length < noVal.toNat := by omega
    rw [hex] at hcb; dsimp only at hcb
    by_cases hempty : extra.isEmpty = true
    · simp [hempty] at hcb
    · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hcb
      have hExtraPos : 0 < extra.length := by cases extra <;> simp at hempty ⊢
      by_cases htot : (decide (f.paramCount + extra.length > 0xFFFFFFFF) ||
          fp.pcLocal.toNat != f.paramCount + extra.length - 1) = true
      · simp [htot] at hcb
      · simp only [htot, Bool.false_eq_true, ↓reduceIte] at hcb
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at htot
        by_cases hpcT : (!localHasType f extra fp.pcLocal .i32) = true
        · simp [hpcT] at hcb
        · simp only [hpcT, Bool.false_eq_true, ↓reduceIte] at hcb
          have hpcTy : localHasType f extra fp.pcLocal .i32 = true := by simpa using hpcT
          by_cases hvlLen : (fp.valLocals.length != f.valueTypes.length) = true
          · simp [hvlLen] at hcb
          · simp only [hvlLen, Bool.false_eq_true, ↓reduceIte] at hcb
            by_cases hvlOk : (!checkValLocalsAt f fp extra 0) = true
            · simp [hvlOk] at hcb
            · simp only [hvlOk, Bool.false_eq_true, ↓reduceIte] at hcb
              have hvlAll : checkValLocalsAt f fp extra 0 = true := by simpa using hvlOk
              by_cases hepOk : (!checkEntryParamLocsAt f fp 0 f.paramCount) = true
              · simp [hepOk] at hcb
              · simp only [hepOk, Bool.false_eq_true, ↓reduceIte] at hcb
                have hepAll : checkEntryParamLocsAt f fp 0 f.paramCount = true := by simpa using hepOk
                cases h1 : checkEntryParamMasksAt f cb.body 0 0 f.paramCount with
                | none => simp [h1] at hcb
                | some p1 =>
                    simp only [h1] at hcb
                    cases h2 : expectInstr cb.body p1 with
                    | none => simp [h2] at hcb
                    | some pr2 =>
                        rcases pr2 with ⟨lIns, p2⟩; simp only [h2] at hcb
                        cases lIns <;> simp at hcb; rename_i lbt; cases lbt <;> simp at hcb
                        cases h3 : checkOpenBlocksAt cb.body p2 f.blocks.length with
                        | none => simp [h3] at hcb
                        | some p3 =>
                            simp only [h3] at hcb
                            cases h4 : expectLocalGet cb.body p3 fp.pcLocal with
                            | none => simp [h4] at hcb
                            | some p4 =>
                                simp only [h4] at hcb
                                cases h5 : expectInstr cb.body p4 with
                                | none => simp [h5] at hcb
                                | some pr5 =>
                                    rcases pr5 with ⟨btIns, p5⟩; simp only [h5] at hcb
                                    cases btIns <;> simp at hcb
                                    rename_i labels defLbl
                                    rcases hcb with ⟨⟨⟨hbtLen, hdefEq⟩, hbtLabels⟩, hcb⟩
                                    cases h6 : checkBlocksAt opt f fp cb.body p5 0 f.blocks.length with
                                    | none => simp [h6] at hcb
                                    | some p6 =>
                                        simp only [h6] at hcb
                                        cases h7 : expectInstr cb.body p6 with
                                        | none => simp [h7] at hcb
                                        | some pr7 =>
                                            rcases pr7 with ⟨u1, p7⟩; simp only [h7] at hcb
                                            cases u1 <;> simp at hcb
                                            cases h8 : expectInstr cb.body p7 with
                                            | none => simp [h8] at hcb
                                            | some pr8 =>
                                                rcases pr8 with ⟨e1, p8⟩; simp only [h8] at hcb
                                                cases e1 <;> simp at hcb
                                                cases h9 : expectInstr cb.body p8 with
                                                | none => simp [h9] at hcb
                                                | some pr9 =>
                                                    rcases pr9 with ⟨u2, p9⟩; simp only [h9] at hcb
                                                    cases u2 <;> simp at hcb
                                                    cases h10 : expectInstr cb.body p9 with
                                                    | none => simp [h10] at hcb
                                                    | some pr10 =>
                                                        rcases pr10 with ⟨e2, p10⟩; simp only [h10] at hcb
                                                        cases e2 <;> simp at hcb
                                                        have hp10 : p10 = cb.body.length := by simpa using hcb
                                                        obtain ⟨sMask, hm1, hpMask⟩ := checkEntryParamMasksAt_matches_plain (Nat.zero_le _) h1
                                                        have hm2 := MatchesAt_of_expectInstr h2
                                                        have hm3 := checkOpenBlocksAt_spec hm2.2.1 h3
                                                        have hm4 := MatchesAt_of_expectLocalGet h4
                                                        have hm5 := MatchesAt_of_expectInstr h5
                                                        have hm7 := MatchesAt_of_expectInstr h7
                                                        have hm8 := MatchesAt_of_expectInstr h8
                                                        have hm9 := MatchesAt_of_expectInstr h9
                                                        have hm10 := MatchesAt_of_expectInstr h10
                                                        obtain ⟨shs, hshLen0, hm6, hpShs, hblks0⟩ :=
                                                          checkBlocksAt_parse_shapes hm5.2.1 h6
                                                        have hshLen : shs.length = f.blocks.length := by omega
                                                        have hbodyEq : cb.body = sMask ++ [.loop .empty] ++
                                                            List.replicate shs.length (.block .empty) ++
                                                            [.localGet fp.pcLocal, .brTable labels defLbl] ++
                                                            shs.flatMap (fun sh => .end :: sh.toRaw) ++
                                                            [.unreachable, .end, .unreachable, .end] := by
                                                          have hmAll := (((((((((hm1.trans hm2).trans hm3).trans hm4).trans hm5).trans hm6).trans hm7).trans hm8).trans hm9).trans hm10)
                                                          have := hmAll.2.2; rw [hp10] at this
                                                          simpa [hshLen, List.drop_zero, List.drop_length, List.append_assoc] using this
                                                        let dispatch : List SInstr :=
                                                          [.plain (.localGet fp.pcLocal), .plain (.brTable labels defLbl)]
                                                        let sbody : List SInstr :=
                                                          sMask.map .plain ++
                                                            [.loop .empty (wrapBlockRange dispatch (shs.map BlockShape.toSInstrs) ++ [.plain .unreachable]),
                                                             .plain .unreachable]
                                                        have hstruct2 : structureBody cb.body = some sbody := by
                                                          unfold structureBody; rw [hbodyEq]
                                                          simp only [List.append_assoc, List.cons_append, List.nil_append]
                                                          rw [structureLoop_plain_append [] [] sMask _ hpMask]
                                                          simp only [List.append_nil, structureLoop]
                                                          rw [structureLoop_replicate_blocks shs.length [.loop .empty (sMask.map .plain).reverse] _]
                                                          have hdisp : ∀ x ∈ ([.localGet fp.pcLocal, .brTable labels defLbl] : List Instr), IsPlain x := by
                                                            intro x hx; simp at hx; rcases hx with rfl | rfl <;> trivial
                                                          rw [show Instr.localGet fp.pcLocal :: Instr.brTable labels defLbl ::
                                                                (List.flatMap (fun sh => Instr.end :: sh.toRaw) shs ++
                                                                  [Instr.unreachable, Instr.end, Instr.unreachable, Instr.end]) =
                                                                [Instr.localGet fp.pcLocal, Instr.brTable labels defLbl] ++
                                                                (List.flatMap (fun sh => Instr.end :: sh.toRaw) shs ++
                                                                  [Instr.unreachable, Instr.end, Instr.unreachable, Instr.end]) from rfl]
                                                          rw [show (List.replicate shs.length (OpenFrame.block .empty []) ++ [.loop .empty (sMask.map SInstr.plain).reverse]) = _ from rfl]
                                                          have hlp := structureLoop_plain_append (List.replicate shs.length (OpenFrame.block .empty []) ++ [.loop .empty (sMask.map SInstr.plain).reverse]) [] [.localGet fp.pcLocal, .brTable labels defLbl] (List.flatMap (fun sh => Instr.end :: sh.toRaw) shs ++ [Instr.unreachable, Instr.end, Instr.unreachable, Instr.end]) hdisp
                                                          rw [hlp]
                                                          simp only [List.append_nil]
                                                          have hdispRev : (([.localGet fp.pcLocal, .brTable labels defLbl] : List Instr).map SInstr.plain).reverse = dispatch.reverse := rfl
                                                          rw [hdispRev]
                                                          rw [structureLoop_blockShapes_seq [.loop .empty (sMask.map SInstr.plain).reverse] dispatch shs
                                                            [.unreachable, .end, .unreachable, .end] hpShs]
                                                          simp only [structureLoop, sbody, List.reverse_cons,
                                                            List.nil_append, List.cons_append, List.append_assoc, List.reverse_reverse]
                                                        have hbodyEq : fn.body = sbody := by rw [hstruct2] at hstruct; exact (Option.some.inj hstruct).symm
                                                        exact ⟨{
                                                          extra := extra
                                                          sMask := sMask
                                                          labels := labels
                                                          defLbl := defLbl
                                                          shs := shs
                                                          hExtra := hExtra
                                                          hExtraNonEmpty := hExtraPos
                                                          hft := hft
                                                          hnbPos := hnbPos
                                                          hnbLt := hnbLt
                                                          hnvLt := hnvLt
                                                          hshsLen := hshLen
                                                          hpcEq := htot.2
                                                          hpcTy := hpcTy
                                                          hvalLocs := fun id ty hty => by
                                                            obtain ⟨loc, hvl, hlt, hlht⟩ := checkValLocalsAt_spec hvlAll id ty (Nat.zero_le _) hty
                                                            exact ⟨loc, hvl, hlt, hlht⟩
                                                          hentryLocs := fun pi hpi => by
                                                            obtain ⟨b0, pid, loc, hb0, hp, hvl, hlocNat⟩ := checkEntryParamLocsAt_spec hepAll pi (Nat.zero_le _) hpi
                                                            have hpi32 : pi < 2 ^ 32 := Nat.lt_of_lt_of_le hpi (by have := htot.2; have := fp.pcLocal.toBitVec.isLt; omega)
                                                            exact ⟨b0, pid, hb0, hp, by
                                                              rw [hvl]; exact congrArg some (u32_eq_of_toNat (by rw [hlocNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hpi32]))⟩
                                                          hentryMask := ⟨p1, hm1, hpMask, h1⟩
                                                          hlabels := ⟨hbtLen, hdefEq, hbtLabels⟩
                                                          hbody := hbodyEq
                                                          hshsPlain := hpShs
                                                          hblks := fun bk blk sh hblk hsh => by
                                                            simpa using hblks0 bk blk sh (by simpa using hblk) hsh
                                                          hfval := hfval
                                                        }⟩



/-! ### Section 7 (Real E2E): `evalV2Core_loop_sim`, `validateWasmV2_sound`, `validateWasmV2_sound_trapped` -/

private theorem checkEntryParamMasksAt_matches_eq {f : FunctionV2} {body : List Instr}
    {pos np1 np2 k : Nat} {s1 s2 : List Instr}
    (h1 : checkEntryParamMasksAt f body pos k f.paramCount = some np1)
    (h2 : checkEntryParamMasksAt f body pos k f.paramCount = some np2)
    (hm1 : MatchesAt body pos np1 s1) (hm2 : MatchesAt body pos np2 s2) :
    s1 = s2 := by
  rw [h1] at h2; cases h2
  have ha := hm1.2.2; rw [hm2.2.2] at ha
  exact List.append_cancel_right ha.symm

private theorem execSInstrs_loop_step_br0 {funcs : List FuncInstance} {fbody frest : Nat}
    {st st' : ExecState} {body : List SInstr} {r : CtrlResult}
    (hbody : execSInstrs funcs fbody
      { st with ctrlDepth := st.ctrlDepth + 1, peakCtrl := max st.peakCtrl (st.ctrlDepth + 1), steps := st.steps + 1 }
      body = .br 0 st')
    (hrest : execSInstrs funcs frest { st' with ctrlDepth := st.ctrlDepth } [.loop .empty body] = r)
    (hne : r ≠ .outOfFuel) :
    execSInstrs funcs (fbody + frest + 1) st [.loop .empty body] = r := by
  rw [show fbody + frest + 1 = (fbody + frest) + 1 by omega]
  dsimp only [execSInstrs]
  rw [execSInstrs_fuel_mono hbody (by simp) (by omega)]
  exact execSInstrs_fuel_mono hrest hne (by omega)

private theorem execSInstrs_loop_step_ret {funcs : List FuncInstance} {fbody : Nat}
    {st retSt : ExecState} {body : List SInstr} {rv : WasmVal}
    (hbody : execSInstrs funcs fbody
      { st with ctrlDepth := st.ctrlDepth + 1, peakCtrl := max st.peakCtrl (st.ctrlDepth + 1), steps := st.steps + 1 }
      body = .ret rv retSt) :
    execSInstrs funcs (fbody + 1) st [.loop .empty body] = .ret rv retSt := by
  dsimp only [execSInstrs]; rw [hbody]

private theorem execSInstrs_loop_step_trap {funcs : List FuncInstance} {fbody : Nat}
    {st : ExecState} {body : List SInstr} {reason : TrapReason}
    (hbody : execSInstrs funcs fbody
      { st with ctrlDepth := st.ctrlDepth + 1, peakCtrl := max st.peakCtrl (st.ctrlDepth + 1), steps := st.steps + 1 }
      body = .trap reason) :
    execSInstrs funcs (fbody + 1) st [.loop .empty body] = .trap reason := by
  dsimp only [execSInstrs]; rw [hbody]

private theorem checkBlock_extract {opt : ModuleV2} {f : FunctionV2} {fp : WasmV2FuncPlan}
    {body : List Instr} {pos np blkIdx numBlocks : Nat} {blk : BlockV2}
    (h : checkBlock opt f fp body pos blkIdx blk numBlocks = some np) :
    blkIdx < numBlocks ∧
    ∃ hold0 p1 hold1,
      initBlockHoldingAt fp blk.params 0 (List.replicate fp.pcLocal.toNat noVal) = some hold0 ∧
      checkBlockInstrsAt opt f fp blk.instrs 0 hold0 body pos = some (p1, hold1) ∧
      match blk.term with
      | .jump target args =>
          checkEdgeTransfer f fp hold1 body p1 target args (UInt32.ofNat (numBlocks - 1 - blkIdx)) = some np
      | .brIf cond tt ta et ea =>
          ∃ cLoc cTy p2 p2b p3 p4 p5 p6,
            checkHolding hold1 fp cond = some cLoc ∧
            f.valueTypes[cond]? = some cTy ∧
            expectLocalGet body p1 cLoc = some p2 ∧
            (if cTy.is64 then
              ∃ p2a, expectI64Const body p2 0 = some p2a ∧ expectInstr body p2a = some (.i64Ne, p2b)
             else p2b = p2) ∧
            expectInstr body p2b = some (.if_ .empty, p3) ∧
            checkEdgeTransfer f fp hold1 body p3 tt ta (UInt32.ofNat (numBlocks - blkIdx)) = some p4 ∧
            expectInstr body p4 = some (.else_, p5) ∧
            checkEdgeTransfer f fp hold1 body p5 et ea (UInt32.ofNat (numBlocks - blkIdx)) = some p6 ∧
            expectInstr body p6 = some (.end, np)
      | .ret val =>
          ∃ vLoc p2,
            checkHolding hold1 fp val = some vLoc ∧
            expectLocalGet body p1 vLoc = some p2 ∧
            expectInstr body p2 = some (.ret, np)
      | .trap =>
          expectInstr body p1 = some (.unreachable, np) := by
  unfold checkBlock at h
  by_cases hge : blkIdx ≥ numBlocks
  · simp [hge] at h
  · simp only [hge, ↓reduceIte] at h
    refine ⟨by omega, ?_⟩
    cases hih : initBlockHoldingAt fp blk.params 0 (List.replicate fp.pcLocal.toNat noVal) with
    | none => simp [hih] at h
    | some hold0 =>
        simp only [hih] at h
        cases hbi : checkBlockInstrsAt opt f fp blk.instrs 0 hold0 body pos with
        | none => simp [hbi] at h
        | some pr =>
            rcases pr with ⟨p1, hold1⟩; simp only [hbi] at h
            refine ⟨hold0, p1, hold1, rfl, hbi, ?_⟩
            cases ht : blk.term with
            | jump target args => simpa [ht] using h
            | brIf cond tt ta et ea =>
                simp only [ht] at h
                cases hcc : checkHolding hold1 fp cond with
                | none => simp [hcc] at h
                | some cLoc =>
                    simp only [hcc] at h
                    cases hct : f.valueTypes[cond]? with
                    | none => simp [hct] at h
                    | some cTy =>
                        simp only [hct] at h
                        cases hg : expectLocalGet body p1 cLoc with
                        | none => simp [hg] at h
                        | some p2 =>
                            simp only [hg] at h
                            have ⟨p2b, h2b, hrest⟩ : ∃ p2b,
                                (if cTy.is64 then
                                  ∃ p2a, expectI64Const body p2 0 = some p2a ∧ expectInstr body p2a = some (.i64Ne, p2b)
                                 else p2b = p2) ∧
                                (match expectInstr body p2b with
                                 | some (.if_ .empty, p3) =>
                                     match checkEdgeTransfer f fp hold1 body p3 tt ta (UInt32.ofNat (numBlocks - blkIdx)) with
                                     | none => none
                                     | some p4 =>
                                         match expectInstr body p4 with
                                         | some (.else_, p5) =>
                                             match checkEdgeTransfer f fp hold1 body p5 et ea (UInt32.ofNat (numBlocks - blkIdx)) with
                                             | none => none
                                             | some p6 =>
                                                 match expectInstr body p6 with
                                                 | some (.end, p7) => some p7
                                                 | _ => none
                                         | _ => none
                                 | _ => none) = some np := by
                              by_cases h64 : cTy.is64 = true
                              · simp only [h64, ↓reduceIte] at h ⊢
                                cases h0 : expectI64Const body p2 0 with
                                | none => simp [h0] at h
                                | some p2a =>
                                    simp only [h0] at h
                                    cases hne : expectInstr body p2a with
                                    | none => simp [hne] at h
                                    | some pr2 =>
                                        rcases pr2 with ⟨ins2, p2b⟩; simp only [hne] at h
                                        cases ins2 <;> simp at h
                                        exact ⟨p2b, ⟨p2a, rfl, hne⟩, h⟩
                              · simp only [h64, Bool.false_eq_true, ↓reduceIte] at h ⊢
                                exact ⟨p2, rfl, h⟩
                            cases hif : expectInstr body p2b with
                            | none => simp [hif] at hrest
                            | some pr1 =>
                                rcases pr1 with ⟨i1, p3⟩; simp only [hif] at hrest
                                cases i1 <;> try (simp at hrest)
                                rename_i bt; cases bt <;> simp at hrest
                                cases he1 : checkEdgeTransfer f fp hold1 body p3 tt ta (UInt32.ofNat (numBlocks - blkIdx)) with
                                | none => simp [he1] at hrest
                                | some p4 =>
                                    simp only [he1] at hrest
                                    cases hel : expectInstr body p4 with
                                    | none => simp [hel] at hrest
                                    | some pr2 =>
                                        rcases pr2 with ⟨i2, p5⟩; simp only [hel] at hrest
                                        cases i2 <;> simp at hrest
                                        cases he2 : checkEdgeTransfer f fp hold1 body p5 et ea (UInt32.ofNat (numBlocks - blkIdx)) with
                                        | none => simp [he2] at hrest
                                        | some p6 =>
                                            simp only [he2] at hrest
                                            cases hend : expectInstr body p6 with
                                            | none => simp [hend] at hrest
                                            | some pr3 =>
                                                rcases pr3 with ⟨i3, p7⟩; simp only [hend] at hrest
                                                cases i3 <;> simp at hrest; cases hrest
                                                exact ⟨cLoc, cTy, p2, p2b, p3, p4, p5, p6,
                                                  hcc, hct, hg, h2b, hif, he1, hel, he2, hend⟩
            | ret val =>
                simp only [ht] at h
                cases hc : checkHolding hold1 fp val with
                | none => simp [hc] at h
                | some vLoc =>
                    simp only [hc] at h
                    cases hg : expectLocalGet body p1 vLoc with
                    | none => simp [hg] at h
                    | some p2 =>
                        simp only [hg] at h
                        cases hr : expectInstr body p2 with
                        | none => simp [hr] at h
                        | some pr =>
                            rcases pr with ⟨ins, p3⟩; simp only [hr] at h
                            cases ins <;> simp at h; cases h
                            exact ⟨vLoc, p2, hc, hg, hr⟩
            | trap =>
                simp only [ht] at h
                cases hu : expectInstr body p1 with
                | none => simp [hu] at h
                | some pr =>
                    rcases pr with ⟨ins, p2⟩; simp only [hu] at h
                    cases ins <;> simp at h; cases h; rfl

private theorem validateBlockInstrs_len {m : ModuleV2} {f : FunctionV2}
    {instrs : List InstrV2} {g0 b0 g1 b1 : List Bool}
    (hg0 : g0.length = f.valueTypes.length) (hb0 : b0.length = f.valueTypes.length)
    (h : validateBlockInstrs m f instrs g0 b0 = some (g1, b1)) :
    g1.length = f.valueTypes.length ∧ b1.length = f.valueTypes.length := by
  induction instrs generalizing g0 b0 with
  | nil =>
      unfold validateBlockInstrs at h; cases h; exact ⟨hg0, hb0⟩
  | cons ins rest ih =>
      obtain ⟨gm, bm, hhd, hr⟩ := validateBlockInstrs_cons_split h
      have hmid : gm.length = f.valueTypes.length ∧ bm.length = f.valueTypes.length := by
        cases ins <;> unfold validateBlockInstrs at hhd
        all_goals simp only [hg0, hb0, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hhd
        all_goals repeat (first | split at hhd | cases hhd)
        all_goals try exact absurd rfl (by assumption)
        all_goals try exact ⟨by simp [hg0], by simp [hb0]⟩
        all_goals try exact ⟨hg0, hb0⟩
        all_goals cases hhd
      exact ih hmid.1 hmid.2 hr

private theorem validateFunctionV2_target_params_ok {opt : ModuleV2} {f : FunctionV2}
    {target : Nat} {tb : BlockV2}
    (hfval : validateFunctionV2 opt f = true)
    (htb : f.blocks[target]? = some tb) :
    ∃ defG0 defG1 defB1 defG2 defB2,
      defG0.length = f.valueTypes.length ∧
      validateBlockParams f.valueTypes.length tb.params defG0 (List.replicate f.valueTypes.length false) = some (defG1, defB1) ∧
      validateBlockInstrs opt f tb.instrs defG1 defB1 = some (defG2, defB2) ∧
      tb.params.Nodup ∧ (∀ p ∈ tb.params, p < f.valueTypes.length) ∧
      match tb.term with
      | .jump t args => checkEdgeArgs f defB2 t args = true
      | .brIf c tt ta et ea =>
          defB2[c]? = some true ∧ checkEdgeArgs f defB2 tt ta = true ∧ checkEdgeArgs f defB2 et ea = true
      | .ret v => defB2[v]? = some true ∧ f.valueTypes[v]? = some f.retTy
      | .trap => True := by
  have hgo : ∀ (bs : List BlockV2) (defG : List Bool),
      defG.length = f.valueTypes.length →
      validateFunctionV2.go opt f bs defG = true →
      ∀ (k : Nat) (blk : BlockV2), bs[k]? = some blk →
        ∃ dG0 dG1 dB1 dG2 dB2,
          dG0.length = f.valueTypes.length ∧
          validateBlockParams f.valueTypes.length blk.params dG0 (List.replicate f.valueTypes.length false) = some (dG1, dB1) ∧
          validateBlockInstrs opt f blk.instrs dG1 dB1 = some (dG2, dB2) ∧
          blk.params.Nodup ∧ (∀ p ∈ blk.params, p < f.valueTypes.length) ∧
          match blk.term with
          | .jump t args => checkEdgeArgs f dB2 t args = true
          | .brIf c tt ta et ea =>
              dB2[c]? = some true ∧ checkEdgeArgs f dB2 tt ta = true ∧ checkEdgeArgs f dB2 et ea = true
          | .ret v => dB2[v]? = some true ∧ f.valueTypes[v]? = some f.retTy
          | .trap => True := by
    intro bs; induction bs with
    | nil => intro _ _ _ k _ hk; simp at hk
    | cons b bs ih =>
        intro dG hdG hg k blk hk
        simp only [validateFunctionV2.go] at hg
        cases hs : validateSingleBlockV2 opt f b dG with
        | none => simp [hs] at hg
        | some dG' =>
            simp only [hs] at hg
            unfold validateSingleBlockV2 at hs
            cases hbp : validateBlockParams f.valueTypes.length b.params dG (List.replicate f.valueTypes.length false) with
            | none => simp [hbp] at hs
            | some pr1 =>
                rcases pr1 with ⟨dG1, dB1⟩; simp only [hbp] at hs
                cases hbi : validateBlockInstrs opt f b.instrs dG1 dB1 with
                | none => simp [hbi] at hs
                | some pr2 =>
                    rcases pr2 with ⟨dG2, dB2⟩; simp only [hbi] at hs
                    have hok : (match b.term with | .jump t args => checkEdgeArgs f dB2 t args | .brIf c tt ta et ea => (dB2[c]? == some true) && checkEdgeArgs f dB2 tt ta && checkEdgeArgs f dB2 et ea | .ret v => (dB2[v]? == some true) && (f.valueTypes[v]? == some f.retTy) | .trap => true) = true := by
                      cases ht : b.term with
                      | jump t args =>
                          simp only [ht] at hs
                          by_cases hc : checkEdgeArgs f dB2 t args = true
                          · exact hc
                          · simp [hc] at hs
                      | brIf c tt ta et ea =>
                          simp only [ht] at hs
                          by_cases hc : ((dB2[c]? == some true) && checkEdgeArgs f dB2 tt ta && checkEdgeArgs f dB2 et ea) = true
                          · exact hc
                          · simp [hc] at hs
                      | ret v =>
                          simp only [ht] at hs
                          by_cases hc : ((dB2[v]? == some true) && (f.valueTypes[v]? == some f.retTy)) = true
                          · exact hc
                          · simp [hc] at hs
                      | trap => rfl
                    have hsEq : dG2 = dG' := by
                      cases ht : b.term <;> simp only [ht] at hs hok
                      · simp [hok] at hs; exact hs
                      · simp [hok] at hs; exact hs
                      · simp [hok] at hs; exact hs
                      · by_cases hff : (opt.featureFlags &&& 1 != 0) = true
                        · rw [ite_eq_left hff] at hs; exact Option.some.inj hs
                        · rw [ite_eq_right hff] at hs; cases hs
                    subst hsEq
                    obtain ⟨hdG1, hdB1, hsub1, hnd, hmem, _⟩ := validateBlockParams_spec hdG (by simp)
                      (fun _ hid => by rw [List.getElem?_replicate] at hid; split at hid <;> cases hid) hbp
                    have hdG2 : dG2.length = f.valueTypes.length := (validateBlockInstrs_len hdG1 hdB1 hbi).1
                    cases k with
                    | zero =>
                        simp at hk; subst hk
                        refine ⟨dG, dG1, dB1, dG2, dB2, hdG, hbp, hbi, hnd, fun p hp => (hmem p hp).1, ?_⟩
                        cases ht : b.term <;> simp only [ht] at hok
                        · exact hok
                        · simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact ⟨hok.1.1, hok.1.2, hok.2⟩
                        · simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact ⟨hok.1, hok.2⟩
                        · trivial
                    | succ k' => exact ih dG2 hdG2 hg k' blk (by simpa using hk)
  unfold validateFunctionV2 at hfval
  split at hfval; · cases hfval
  split at hfval; · cases hfval
  split at hfval; · cases hfval
  exact hgo f.blocks (List.replicate f.valueTypes.length false) (by simp) hfval target tb htb


/-! ### Section 7 (E2E Final): `evalV2Core_loop_sim`, `validateWasmV2_sound`, `validateWasmV2_sound_trapped` -/

private theorem exec_entry_setup {funcs : List FuncInstance} {opt : ModuleV2}
    {f : FunctionV2} {fp : WasmV2FuncPlan} {cb : CodeBody} {fn : FuncInstance}
    {cb0 : BlockV2} {callArgs : List UInt64} {cenv : List UInt64} {mem : List UInt8}
    {st : ExecState}
    (cf : CompiledFunc opt f fp cb fn)
    (hcb0 : f.blocks[0]? = some cb0)
    (_hmemLen : mem.length = opt.memSize)
    (hargsLen : callArgs.length = f.paramCount)
    (hbp : bindParams f.valueTypes.length f.valueTypes cb0.params callArgs = .ok cenv)
    (hst : st.stack = [])
    (hlocals : st.locals =
      List.zipWith (fun p v => match f.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs ++
        fn.extraLocalTypes.map WasmVal.zero) :
    ∃ wmask st1 hold0 defG1 defB1,
      execSInstrs funcs wmask st (cf.sMask.map .plain) = .next st1 ∧
      st1.stack = [] ∧ st1.mem = st.mem ∧ st1.ctrlDepth = st.ctrlDepth ∧ st1.effects = st.effects ∧
      st1.locals[fp.pcLocal.toNat]? = some (.i32 0) ∧
      (∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
        ∃ (cur : WasmVal), st1.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty) ∧
      initBlockHoldingAt fp cb0.params 0 (List.replicate fp.pcLocal.toNat noVal) = some hold0 ∧
      validateBlockParams f.valueTypes.length cb0.params (List.replicate f.valueTypes.length false)
        (List.replicate f.valueTypes.length false) = some (defG1, defB1) ∧
      EnvTyped f defB1 cenv ∧
      LocalsMatch f fp defB1 hold0 cenv st1.locals := by
  have hb0Info : cb0.params.length = f.paramCount ∧
      (∀ p ∈ cb0.params, p < f.valueTypes.length) ∧ cb0.params.Nodup ∧
      ∃ defG1 defB1, validateBlockParams f.valueTypes.length cb0.params
        (List.replicate f.valueTypes.length false) (List.replicate f.valueTypes.length false) = some (defG1, defB1) := by
    have hfval := cf.hfval
    unfold validateFunctionV2 at hfval
    split at hfval; · cases hfval
    rw [hcb0] at hfval; dsimp only at hfval
    split at hfval; · cases hfval
    rename_i hpc
    have hpcEq : cb0.params.length = f.paramCount := by simpa [bne_eq_false_iff_eq] using hpc
    cases hbl : f.blocks with
    | nil => rw [hbl] at hcb0; cases hcb0
    | cons b0 bs =>
        rw [hbl] at hcb0; injection hcb0 with hcb0; subst b0
        simp only [hbl, validateFunctionV2.go] at hfval
        cases hs : validateSingleBlockV2 opt f cb0 (List.replicate f.valueTypes.length false) with
        | none => simp [hs] at hfval
        | some dG' =>
            unfold validateSingleBlockV2 at hs
            cases hvp : validateBlockParams f.valueTypes.length cb0.params
                (List.replicate f.valueTypes.length false) (List.replicate f.valueTypes.length false) with
            | none => simp [hvp] at hs
            | some pr =>
                rcases pr with ⟨dG1, dB1⟩
                obtain ⟨_, _, _, hnd, hmem, _⟩ := validateBlockParams_spec (by simp) (by simp)
                  (fun _ hid => by rw [List.getElem?_replicate] at hid; split at hid <;> cases hid) hvp
                exact ⟨hpcEq, fun p hp => (hmem p hp).1, hnd, dG1, dB1, rfl⟩
  obtain ⟨hb0Len, hcb0Lt, hcb0Nodup, defG1, defB1, hvp⟩ := hb0Info
  have hdefB1Eq := exec_edgeTransfer_defB_eq (by simp) hvp
  have hdefB1Len : defB1.length = f.valueTypes.length := by rw [hdefB1Eq]; simp
  have hlocsInit : ∀ i, i < f.paramCount →
      ∃ pid ty, cb0.params[i]? = some pid ∧ f.valueTypes[pid]? = some ty ∧
        ∃ av, callArgs[i]? = some av ∧
          st.locals[i]? = some (if i < 0 then encodeWasmVal ty (maskVal ty av) else encodeWasmVal ty av) := by
    intro i hi
    have hp := List.getElem?_eq_getElem (by omega : i < cb0.params.length)
    have hpidLt := hcb0Lt cb0.params[i] (List.mem_of_getElem? hp)
    have hty := List.getElem?_eq_getElem hpidLt
    have hav := List.getElem?_eq_getElem (by omega : i < callArgs.length)
    refine ⟨cb0.params[i], f.valueTypes[cb0.params[i]], hp, hty, callArgs[i], hav, ?_⟩
    rw [hlocals, List.getElem?_append_left (by simp [hb0Len, hargsLen]; omega),
      List.getElem?_zipWith, hp, hav]; simp [hty]
  have hpcLt : f.paramCount ≤ fp.pcLocal.toNat := by have := cf.hExtraNonEmpty; have := cf.hpcEq; omega
  have hpc32 : f.paramCount ≤ 2 ^ 32 := Nat.le_of_lt (Nat.lt_of_le_of_lt hpcLt fp.pcLocal.toBitVec.isLt)
  obtain ⟨p1, hm1, hp1, hmaskChk⟩ := cf.hentryMask
  obtain ⟨sM, wmask, hmM, hpM, st1, heM, hs1, hme1, hcd1, hef1, hlen1, hdone, hkeep⟩ :=
    exec_entryParamMasks (funcs := funcs) (Nat.zero_le _) hcb0 hb0Len hargsLen (Nat.zero_le _) hpc32 hlocsInit hst hmaskChk
  have hsMeq : sM = cf.sMask :=
    checkEntryParamMasksAt_matches_eq hmaskChk hmaskChk hmM hm1
  -- Better: prove `checkEntryParamMasksAt` returns unique `sM` directly from `MatchesAt_unique`!
  have hpcZero : st1.locals[fp.pcLocal.toNat]? = some (.i32 0) := by
    rw [hkeep fp.pcLocal.toNat hpcLt, hlocals,
      List.getElem?_append_right (by simp [hb0Len, hargsLen]; omega)]
    simp only [List.length_zipWith, hb0Len, hargsLen, Nat.min_self, cf.hExtra, List.getElem?_map]
    have hpcTy := cf.hpcTy
    unfold localHasType funcLocalType at hpcTy
    simp only [show ¬(fp.pcLocal.toNat < f.paramCount) by omega, ↓reduceIte] at hpcTy
    cases hexI : cf.extra[fp.pcLocal.toNat - f.paramCount]? with
    | none => simp [hexI] at hpcTy
    | some vt => simp [hexI] at hpcTy; subst hpcTy; rfl
  have hlocalTys : ∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
      ∃ (cur : WasmVal), st1.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty := by
    intro loc ty id hty hvl
    obtain ⟨loc', hvl', hlt, hlht⟩ := cf.hvalLocs id ty hty
    rw [hvl] at hvl'; cases hvl'
    unfold localHasType funcLocalType at hlht
    by_cases hpi : loc.toNat < f.paramCount
    · simp only [hpi, ↓reduceIte, hcb0] at hlht
      obtain ⟨pid, ty', av, hp, hty', hav, hloc1⟩ := hdone loc.toNat hpi
      simp only [hp, hty', Option.map_some, beq_iff_eq] at hlht
      exact ⟨encodeWasmVal ty' (maskVal ty' av), hloc1, by rw [wasmVal_ty_encodeWasmVal, hlht]⟩
    · simp only [hpi, ↓reduceIte] at hlht
      cases hexI : cf.extra[loc.toNat - f.paramCount]? with
      | none => simp [hexI] at hlht
      | some vt =>
          simp only [hexI, beq_iff_eq] at hlht; subst hlht
          refine ⟨WasmVal.zero (wasmValType ty), ?_, by cases ty <;> rfl⟩
          rw [hkeep loc.toNat (by omega), hlocals,
            List.getElem?_append_right (by simp [hb0Len, hargsLen]; omega)]
          simp [List.length_zipWith, hb0Len, hargsLen, cf.hExtra, hexI]
  have ⟨hcenvLen, _, hcenvGet⟩ := bindParams_spec hbp
  have hEnvT : EnvTyped f defB1 cenv := by
    refine ⟨hcenvLen, hdefB1Len, fun id ty hdef hty => ?_⟩
    rw [hdefB1Eq] at hdef
    have hidLt := (List.getElem?_eq_some_iff.mp hty).1
    simp [List.getElem?_map, List.getElem?_range hidLt, List.contains_eq_mem] at hdef
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hdef
    have hav := List.getElem?_eq_getElem (by omega : k < callArgs.length)
    exact ⟨maskVal ty callArgs[k], hcenvGet hcb0Nodup k id callArgs[k] ty
      (by rw [List.getElem?_eq_getElem hk, hkeq]) hav hty, maskVal_idemp ty _⟩
  have hhold0Ex : ∃ h0, initBlockHoldingAt fp cb0.params 0 (List.replicate fp.pcLocal.toNat noVal) = some h0 := by
    have hgen : ∀ (rem pi : Nat) (cur : List UInt32), rem = cb0.params.length - pi → cur.length = fp.pcLocal.toNat →
        (∀ loc, (∃ k p l, pi ≤ k ∧ k < cb0.params.length ∧ cb0.params[k]? = some p ∧
          valLoc fp p = some l ∧ l.toNat = loc) → cur[loc]? = some noVal) →
        ∃ h0, initBlockHoldingAt fp cb0.params pi cur = some h0 := by
      intro rem; induction rem with
      | zero => intro pi cur hrem _ _; exact ⟨cur, initBlockHoldingAt_step_none (List.getElem?_eq_none_iff.mpr (by omega))⟩
      | succ rem ihr =>
          intro pi cur hrem hclen hfresh
          have hpiLt : pi < cb0.params.length := by omega
          obtain ⟨b0', pid, hb0', hp, hvl⟩ := cf.hentryLocs pi (by omega)
          rw [hcb0] at hb0'; cases hb0'
          have hlocNat : (UInt32.ofNat pi).toNat = pi := Nat.mod_eq_of_lt (by have := fp.pcLocal.toBitVec.isLt; omega)
          have hno := hfresh pi ⟨pi, pid, UInt32.ofNat pi, Nat.le_refl _, hpiLt, hp, hvl, hlocNat⟩
          rw [initBlockHoldingAt_step_some hp]
          simp only [valLoc, hvl, hlocNat, hno, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          apply ihr (pi + 1) _ (by omega) (by rw [List.length_set, hclen])
          intro loc' ⟨k, p, l, hkge, hklt, hpk, hvlk, hlocEq⟩
          obtain ⟨b0'', pid', hb0'', hpk', hvlk'⟩ := cf.hentryLocs k (by omega)
          rw [hcb0] at hb0''; cases hb0''; rw [hpk] at hpk'; cases hpk'
          unfold valLoc at hvlk; rw [hvlk'] at hvlk; cases hvlk
          have : loc' = k := by rw [← hlocEq]; exact Nat.mod_eq_of_lt (by have := fp.pcLocal.toBitVec.isLt; omega)
          rw [List.getElem?_set_ne (by omega)]
          exact hfresh loc' ⟨k, p, _, by omega, hklt, hpk, hvlk', hlocEq⟩
    exact hgen cb0.params.length 0 _ (by omega) List.length_replicate (fun loc ⟨k, p, l, _, hklt, hpk, hvlk, hlocEq⟩ => by
      obtain ⟨b0', pid', hb0', hpk', hvlk'⟩ := cf.hentryLocs k (by omega)
      rw [hcb0] at hb0'; cases hb0'; rw [hpk] at hpk'; cases hpk'
      unfold valLoc at hvlk; rw [hvlk'] at hvlk; cases hvlk
      have : loc = k := by rw [← hlocEq]; exact Nat.mod_eq_of_lt (by omega)
      rw [List.getElem?_replicate]; simp [show loc < fp.pcLocal.toNat by omega])
  obtain ⟨hold0, hhold0Eq⟩ := hhold0Ex
  obtain ⟨hhold0Len, hhold0Spec⟩ := initBlockHolding_entry_spec hhold0Eq
  have hlm : LocalsMatch f fp defB1 hold0 cenv st1.locals := by
    refine ⟨hhold0Len, by rw [hlen1, hlocals, List.length_append, List.length_zipWith, hb0Len, hargsLen, Nat.min_self, List.length_map, cf.hExtra]; have := cf.hpcEq; have := cf.hExtraNonEmpty; omega, ?_⟩
    intro loc hv hget hne
    obtain ⟨k, pk, lk, hklt, hpk, hvlk, hlkEq, rfl⟩ := hhold0Spec loc hv hget hne
    obtain ⟨b0', pk', hb0', hpk', hvlk'⟩ := cf.hentryLocs k (by omega)
    rw [hcb0] at hb0'; cases hb0'; rw [hpk] at hpk'; cases hpk'
    unfold valLoc at hvlk; rw [hvlk'] at hvlk; cases hvlk
    have hlocK : loc = k := by rw [← hlkEq]; exact Nat.mod_eq_of_lt (by omega)
    subst hlocK
    obtain ⟨pid, ty, av, hpk'', hty, hav, hloc1⟩ := hdone loc (by omega)
    rw [hpk] at hpk''; cases hpk''
    have hpkLt := hcb0Lt pk (List.mem_of_getElem? hpk)
    have hpkNat : (UInt32.ofNat pk).toNat = pk :=
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hpkLt cf.hnvLt) noVal.toBitVec.isLt)
    refine ⟨ty, maskVal ty av, by rw [hpkNat]; exact hty,
      by rw [hpkNat, hdefB1Eq]; simp [List.getElem?_map, List.getElem?_range hpkLt, List.contains_eq_mem, List.mem_of_getElem? hpk],
      by rw [hpkNat]; exact hcenvGet hcb0Nodup loc pk av ty hpk hav hty,
      maskVal_idemp ty av, hloc1, ?_⟩
    rw [hpkNat, hvlk']
  exact ⟨wmask, st1, hold0, defG1, defB1, by rw [← hsMeq]; exact heM, hs1, hme1, hcd1, hef1,
    hpcZero, hlocalTys, hhold0Eq, hvp, hEnvT, hlm⟩



/-! ### Final Gate 2 Soundness Theorems: `evalV2Core_loop_sim`, `validateWasmV2_sound`, `validateWasmV2_sound_trapped` -/

private theorem MatchesAt_prefix_eq_of_le {body : List Instr} {pos np p1 : Nat}
    {raw segPre : List Instr}
    (hmSh : MatchesAt body pos np raw)
    (hmPre : MatchesAt body pos p1 segPre)
    (hle : p1 ≤ np) :
    ∃ rawTail, raw = segPre ++ rawTail := by
  have heq : raw ++ body.drop np = segPre ++ body.drop p1 := hmSh.2.2.symm.trans hmPre.2.2
  have h1 : raw.length = np - pos := by
    have := congrArg List.length hmSh.2.2; simp [List.length_drop] at this
    have := hmSh.1; have := hmSh.2.1; omega
  have h2 : segPre.length = p1 - pos := by
    have := congrArg List.length hmPre.2.2; simp [List.length_drop] at this
    have := hmPre.1; have := hmPre.2.1; omega
  rcases List.append_eq_append_iff.mp heq with ⟨a, hseg, _⟩ | ⟨a, hraw, _⟩
  · have hlen := congrArg List.length hseg; simp at hlen
    have : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], by simpa [this] using hseg.symm⟩
  · exact ⟨a, hraw⟩

private theorem MatchesAt_prefix_eq_brIf {body : List Instr} {pos np p1 : Nat}
    {pre t e segPre : List Instr}
    (hmSh : MatchesAt body pos np (BlockShape.brIf pre t e).toRaw)
    (hmPre : MatchesAt body pos p1 segPre)
    (hpPre : ∀ i ∈ segPre, IsPlain i) :
    ∃ preTail, pre = segPre ++ preTail := by
  have heq : pre ++ (.if_ .empty :: (t ++ .else_ :: (e ++ [.end]) ++ body.drop np)) = segPre ++ body.drop p1 := by
    simpa [BlockShape.toRaw, List.append_assoc, List.cons_append, List.nil_append] using hmSh.2.2.symm.trans hmPre.2.2
  rcases List.append_eq_append_iff.mp heq with ⟨a, hseg, ha⟩ | ⟨a, hpre, _⟩
  · cases a with
    | nil => exact ⟨[], by simpa using hseg.symm⟩
    | cons hd tl =>
        simp only [List.cons_append] at ha
        have hhd : hd = .if_ .empty := (List.cons.inj ha.symm).1
        exact absurd (hpPre hd (by rw [hseg]; simp)) (by subst hhd; simp [IsPlain])
  · exact ⟨a, hpre⟩

private theorem execSInstrs_ifElse_br {funcs : List FuncInstance} {fbody : Nat}
    {st st' : ExecState} {cond : UInt32} {srest : List WasmVal}
    {thenBody elseBody : List SInstr} {d : Nat}
    (hs : st.stack = .i32 cond :: srest)
    (hbranch : execSInstrs funcs fbody
      { st with stack := srest, ctrlDepth := st.ctrlDepth + 1,
                peakCtrl := max st.peakCtrl (st.ctrlDepth + 1), steps := st.steps + 1 }
      (if cond != 0 then thenBody else elseBody) = .br (d + 1) st') :
    execSInstrs funcs (fbody + 1) st [.ifElse .empty thenBody elseBody] =
      .br d { st' with ctrlDepth := st.ctrlDepth } := by
  dsimp only [execSInstrs]; rw [hs]; dsimp only
  rw [hbranch]

/-! ### Section 7 (Final Theorems): `evalV2Core_loop_sim`, `validateWasmV2_sound`, `validateWasmV2_sound_trapped` -/

set_option maxHeartbeats 400000 in
/-- Exact `evalV2Core` → Wasm dispatcher loop simulation, proved by strong induction on `fuel`.
    Handles both returning (`.ok`) and trapping (`.error .trapped`) executions simultaneously
    so recursive `.call` instructions inside a block body reuse the exact same inductive hypothesis. -/
private theorem evalV2Core_loop_sim {opt : ModuleV2} {funcs : List FuncInstance}
    (hmemLe : opt.memSize ≤ 4294967296)
    (hcompiled : ∀ (fi : Nat) (f : FunctionV2), opt.functions[fi]? = some f →
      ∃ (fp : WasmV2FuncPlan) (cb : CodeBody) (fn : FuncInstance), funcs[fi]? = some fn ∧ Nonempty (CompiledFunc opt f fp cb fn))
    (hfuncSig : ∀ (c : Nat) (cf : FunctionV2), opt.functions[c]? = some cf →
      ∃ (fn : FuncInstance), funcs[c]? = some fn ∧ fn.funcType.results = [wasmValType cf.retTy] ∧
        ∀ (cb0 : BlockV2), cf.blocks[0]? = some cb0 →
          fn.funcType.params.length = cb0.params.length ∧
          ∀ (k p : Nat) (ty : IntTy), cb0.params[k]? = some p → cf.valueTypes[p]? = some ty →
            fn.funcType.params[k]? = some (wasmValType ty)) :
    ∀ (fuel : Nat),
      (∀ (funcIdx blockIdx : Nat) (f : FunctionV2) (fp : WasmV2FuncPlan)
         (cb : CodeBody) (fn : FuncInstance) (cf : CompiledFunc opt f fp cb fn)
         (defG0 defG1 defB1 : List Bool) (hold : List UInt32)
         (env : List UInt64) (mem : List UInt8) (st : ExecState)
         (rv : UInt64) (finalMem : List UInt8) (remF : Nat) (blk : BlockV2),
        opt.functions[funcIdx]? = some f →
        f.blocks[blockIdx]? = some blk →
        mem.length = opt.memSize →
        st.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize mem)) →
        st.stack = [] →
        st.locals[fp.pcLocal.toNat]? = some (.i32 (UInt32.ofNat blockIdx)) →
        (∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
          ∃ (cur : WasmVal), st.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty) →
        initBlockHoldingAt fp blk.params 0 (List.replicate fp.pcLocal.toNat noVal) = some hold →
        defG0.length = f.valueTypes.length →
        validateBlockParams f.valueTypes.length blk.params defG0 (List.replicate f.valueTypes.length false) = some (defG1, defB1) →
        EnvTyped f defB1 env →
        LocalsMatch f fp defB1 hold env st.locals →
        evalV2Core opt fuel mem (.block funcIdx blockIdx env) = .ok (rv, finalMem, remF) →
        ∃ wfuel retSt,
          remF ≤ fuel ∧ finalMem.length = opt.memSize ∧ maskVal f.retTy rv = rv ∧
          retSt.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize finalMem)) ∧
          retSt.effects = st.effects ∧
          execSInstrs funcs wfuel st
            [.loop .empty (wrapBlockRange [.plain (.localGet fp.pcLocal), .plain (.brTable cf.labels cf.defLbl)]
              (cf.shs.map BlockShape.toSInstrs) ++ [.plain .unreachable])] =
            .ret (encodeWasmVal f.retTy rv) retSt) ∧
      (∀ (funcIdx blockIdx : Nat) (f : FunctionV2) (fp : WasmV2FuncPlan)
         (cb : CodeBody) (fn : FuncInstance) (cf : CompiledFunc opt f fp cb fn)
         (defG0 defG1 defB1 : List Bool) (hold : List UInt32)
         (env : List UInt64) (mem : List UInt8) (st : ExecState) (blk : BlockV2),
        opt.functions[funcIdx]? = some f →
        f.blocks[blockIdx]? = some blk →
        mem.length = opt.memSize →
        st.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize mem)) →
        st.stack = [] →
        st.locals[fp.pcLocal.toNat]? = some (.i32 (UInt32.ofNat blockIdx)) →
        (∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
          ∃ (cur : WasmVal), st.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty) →
        initBlockHoldingAt fp blk.params 0 (List.replicate fp.pcLocal.toNat noVal) = some hold →
        defG0.length = f.valueTypes.length →
        validateBlockParams f.valueTypes.length blk.params defG0 (List.replicate f.valueTypes.length false) = some (defG1, defB1) →
        EnvTyped f defB1 env →
        LocalsMatch f fp defB1 hold env st.locals →
        evalV2Core opt fuel mem (.block funcIdx blockIdx env) = .error .trapped →
        ∃ wfuel,
          execSInstrs funcs wfuel st
            [.loop .empty (wrapBlockRange [.plain (.localGet fp.pcLocal), .plain (.brTable cf.labels cf.defLbl)]
              (cf.shs.map BlockShape.toSInstrs) ++ [.plain .unreachable])] =
            .trap .unreachable) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      -- Build hcallOk / hcallTrap from ih for any f1 < fuel
      have hcallOk : ∀ (f1 callee : Nat) (ccf : FunctionV2) (cb0 : BlockV2)
          (callArgs cenv : List UInt64) (m1 : List UInt8)
          (rv : UInt64) (m2 : List UInt8) (remF : Nat) (cst : ExecState),
          f1 < fuel →
          opt.functions[callee]? = some ccf →
          ccf.blocks[0]? = some cb0 →
          m1.length = opt.memSize →
          callArgs.length = ccf.paramCount →
          bindParams ccf.valueTypes.length ccf.valueTypes cb0.params callArgs = .ok cenv →
          evalV2Core opt f1 m1 (.block callee 0 cenv) = .ok (rv, m2, remF) →
          cst.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize m1)) →
          ∃ wcf calleeRetSt fn,
            funcs[callee]? = some fn ∧
            fn.funcType.results = [wasmValType ccf.retTy] ∧
            callArgs.length = fn.funcType.params.length ∧
            argsMatchTypes (List.zipWith (fun p v => match ccf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs) fn.funcType.params = true ∧
            remF ≤ f1 ∧ m2.length = opt.memSize ∧ maskVal ccf.retTy rv = rv ∧
            calleeRetSt.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize m2)) ∧
            calleeRetSt.effects = cst.effects ∧
            execSInstrs funcs wcf
              { stack := [],
                locals := List.zipWith (fun p v => match ccf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs ++ fn.extraLocalTypes.map WasmVal.zero,
                mem := cst.mem, ctrlDepth := cst.ctrlDepth + 1,
                peakStack := cst.peakStack, peakCtrl := max cst.peakCtrl (cst.ctrlDepth + 1),
                steps := cst.steps + 1, effects := cst.effects }
              fn.body = .ret (encodeWasmVal ccf.retTy rv) calleeRetSt := by
        intro f1 callee ccf cb0 callArgs cenv m1 rv m2 remF cst hf1 hccf hcb0 hm1 hcaLen hbp hev hcstMem
        obtain ⟨cfp, ccb, fn, hfn, ⟨comp⟩⟩ := hcompiled callee ccf hccf
        obtain ⟨fn', hfn', hres', hsig⟩ := hfuncSig callee ccf hccf
        rw [hfn] at hfn'; cases hfn'
        obtain ⟨hparLen, hparTy⟩ := hsig cb0 hcb0
        have hb0Len : cb0.params.length = ccf.paramCount := by
          have := comp.hfval; unfold validateFunctionV2 at this; split at this; · cases this
          rw [hcb0] at this; dsimp only at this; split at this; · cases this
          rename_i _ hlen; simpa [bne_eq_false_iff_eq] using hlen
        have hargsMatch : argsMatchTypes (List.zipWith (fun p v => match ccf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs) fn.funcType.params = true := by
          have haux : ∀ (xs : List WasmVal) (ys : List ValType), xs.length = ys.length →
              (∀ (k : Nat) (x : WasmVal) (y : ValType), xs[k]? = some x → ys[k]? = some y → x.ty = y) →
              argsMatchTypes xs ys = true := by
            intro xs; induction xs with
            | nil => intro ys hl _; cases ys <;> simp [argsMatchTypes] at hl ⊢
            | cons x xs ihx =>
                intro ys hl hall; cases ys with
                | nil => simp at hl
                | cons y ys =>
                    simp only [argsMatchTypes, Bool.and_eq_true, beq_iff_eq]
                    exact ⟨hall 0 x y rfl rfl, ihx ys (by simpa using hl) (fun k a b ha hb => hall (k + 1) a b ha hb)⟩
          apply haux _ _ (by simp [List.length_zipWith, hparLen, hb0Len, hcaLen])
          intro k x y hx hy
          simp only [List.getElem?_zipWith] at hx
          cases hp : cb0.params[k]? with
          | none => simp [hp] at hx
          | some pid =>
              cases hv : callArgs[k]? with
              | none => simp [hp, hv] at hx
              | some av =>
                  simp only [hp, hv] at hx
                  cases hty : ccf.valueTypes[pid]? with
                  | none =>
                      obtain ⟨_, _, _, _, _, _, _, _, _, hpidLt, _⟩ := validateFunctionV2_target_params_ok comp.hfval hcb0
                      exact absurd (hpidLt pid (List.mem_of_getElem? hp)) (by have := List.getElem?_eq_none_iff.mp hty; omega)
                  | some ty =>
                      simp only [hty, Option.some.injEq] at hx; subst hx
                      have := hparTy k pid ty hp hty
                      rw [this] at hy; cases hy
                      exact wasmVal_ty_encodeWasmVal ty av
        obtain ⟨wmask, st1, hold0, defG1, defB1, heM, hs1, hme1, hcd1, hef1, hpc0, hltys1, hh0, hvp, hEnvT, hlm1⟩ :=
          exec_entry_setup (funcs := funcs)
            (st := { stack := [],
                     locals := List.zipWith (fun p v => match ccf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs ++ fn.extraLocalTypes.map WasmVal.zero,
                     mem := cst.mem, ctrlDepth := cst.ctrlDepth + 1,
                     peakStack := cst.peakStack, peakCtrl := max cst.peakCtrl (cst.ctrlDepth + 1),
                     steps := cst.steps + 1, effects := cst.effects })
            comp hcb0 hm1 hcaLen hbp rfl rfl
        obtain ⟨wloop, retSt, hremLe, hm2Len, hrvMask, hretMem, hretEff, hloop⟩ :=
          (ih f1 hf1).1 callee 0 ccf cfp ccb fn comp _ defG1 defB1 hold0 cenv m1 st1 rv m2 remF cb0
            hccf hcb0 hm1 (by rw [hme1, hcstMem]) hs1 hpc0 hltys1 hh0 (by simp) hvp hEnvT hlm1 hev
        have heAll := execSInstrs_append_next heM (execSInstrs_append_term (s2 := [.plain .unreachable]) hloop (fun _ hc => by cases hc)) (by simp)
        refine ⟨wmask + wloop, retSt, fn, hfn, hres', by omega, hargsMatch, hremLe, hm2Len, hrvMask,
          hretMem, hretEff.trans hef1, ?_⟩
        rw [comp.hbody]; simpa [List.append_assoc] using heAll
      have hcallTrap : ∀ (f1 callee : Nat) (ccf : FunctionV2) (cb0 : BlockV2)
          (callArgs cenv : List UInt64) (m1 : List UInt8) (cst : ExecState),
          f1 < fuel →
          opt.functions[callee]? = some ccf →
          ccf.blocks[0]? = some cb0 →
          m1.length = opt.memSize →
          callArgs.length = ccf.paramCount →
          bindParams ccf.valueTypes.length ccf.valueTypes cb0.params callArgs = .ok cenv →
          evalV2Core opt f1 m1 (.block callee 0 cenv) = .error .trapped →
          cst.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize m1)) →
          ∃ wcf fn,
            funcs[callee]? = some fn ∧
            callArgs.length = fn.funcType.params.length ∧
            argsMatchTypes (List.zipWith (fun p v => match ccf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs) fn.funcType.params = true ∧
            execSInstrs funcs wcf
              { stack := [],
                locals := List.zipWith (fun p v => match ccf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs ++ fn.extraLocalTypes.map WasmVal.zero,
                mem := cst.mem, ctrlDepth := cst.ctrlDepth + 1,
                peakStack := cst.peakStack, peakCtrl := max cst.peakCtrl (cst.ctrlDepth + 1),
                steps := cst.steps + 1, effects := cst.effects }
              fn.body = .trap .unreachable := by
        intro f1 callee ccf cb0 callArgs cenv m1 cst hf1 hccf hcb0 hm1 hcaLen hbp hev hcstMem
        obtain ⟨cfp, ccb, fn, hfn, ⟨comp⟩⟩ := hcompiled callee ccf hccf
        obtain ⟨fn', hfn', _, hsig⟩ := hfuncSig callee ccf hccf
        rw [hfn] at hfn'; cases hfn'
        obtain ⟨hparLen, hparTy⟩ := hsig cb0 hcb0
        have hb0Len : cb0.params.length = ccf.paramCount := by
          have := comp.hfval; unfold validateFunctionV2 at this; split at this; · cases this
          rw [hcb0] at this; dsimp only at this; split at this; · cases this
          rename_i _ hlen; simpa [bne_eq_false_iff_eq] using hlen
        have hargsMatch : argsMatchTypes (List.zipWith (fun p v => match ccf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs) fn.funcType.params = true := by
          have haux : ∀ (xs : List WasmVal) (ys : List ValType), xs.length = ys.length →
              (∀ (k : Nat) (x : WasmVal) (y : ValType), xs[k]? = some x → ys[k]? = some y → x.ty = y) →
              argsMatchTypes xs ys = true := by
            intro xs; induction xs with
            | nil => intro ys hl _; cases ys <;> simp [argsMatchTypes] at hl ⊢
            | cons x xs ihx =>
                intro ys hl hall; cases ys with
                | nil => simp at hl
                | cons y ys =>
                    simp only [argsMatchTypes, Bool.and_eq_true, beq_iff_eq]
                    exact ⟨hall 0 x y rfl rfl, ihx ys (by simpa using hl) (fun k a b ha hb => hall (k + 1) a b ha hb)⟩
          apply haux _ _ (by simp [List.length_zipWith, hparLen, hb0Len, hcaLen])
          intro k x y hx hy
          simp only [List.getElem?_zipWith] at hx
          cases hp : cb0.params[k]? with
          | none => simp [hp] at hx
          | some pid =>
              cases hv : callArgs[k]? with
              | none => simp [hp, hv] at hx
              | some av =>
                  simp only [hp, hv] at hx
                  cases hty : ccf.valueTypes[pid]? with
                  | none =>
                      obtain ⟨_, _, _, _, _, _, _, _, _, hpidLt, _⟩ := validateFunctionV2_target_params_ok comp.hfval hcb0
                      exact absurd (hpidLt pid (List.mem_of_getElem? hp)) (by have := List.getElem?_eq_none_iff.mp hty; omega)
                  | some ty =>
                      simp only [hty, Option.some.injEq] at hx; subst hx
                      have := hparTy k pid ty hp hty
                      rw [this] at hy; cases hy
                      exact wasmVal_ty_encodeWasmVal ty av
        obtain ⟨wmask, st1, hold0, defG1, defB1, heM, hs1, hme1, hcd1, hef1, hpc0, hltys1, hh0, hvp, hEnvT, hlm1⟩ :=
          exec_entry_setup (funcs := funcs)
            (st := { stack := [],
                     locals := List.zipWith (fun p v => match ccf.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params callArgs ++ fn.extraLocalTypes.map WasmVal.zero,
                     mem := cst.mem, ctrlDepth := cst.ctrlDepth + 1,
                     peakStack := cst.peakStack, peakCtrl := max cst.peakCtrl (cst.ctrlDepth + 1),
                     steps := cst.steps + 1, effects := cst.effects })
            comp hcb0 hm1 hcaLen hbp rfl rfl
        obtain ⟨wloop, hloop⟩ :=
          (ih f1 hf1).2 callee 0 ccf cfp ccb fn comp _ defG1 defB1 hold0 cenv m1 st1 cb0
            hccf hcb0 hm1 (by rw [hme1, hcstMem]) hs1 hpc0 hltys1 hh0 (by simp) hvp hEnvT hlm1 hev
        have heAll := execSInstrs_append_next heM (execSInstrs_append_term (s2 := [.plain .unreachable]) hloop (fun _ hc => by cases hc)) (by simp)
        refine ⟨wmask + wloop, fn, hfn, by omega, hargsMatch, ?_⟩
        rw [comp.hbody]; simpa [List.append_assoc] using heAll
      -- Shared single-block dispatch + execution step helper for both ok and trap
      have hblkStep : ∀ (funcIdx blockIdx : Nat) (f : FunctionV2) (fp : WasmV2FuncPlan)
          (cb : CodeBody) (fn : FuncInstance) (cf : CompiledFunc opt f fp cb fn)
          (defG0 defG1 defB1 : List Bool) (hold : List UInt32)
          (env : List UInt64) (mem : List UInt8) (st : ExecState)
          (res : Except EvalErrorV2 (UInt64 × List UInt8 × Nat)) (blk : BlockV2),
          opt.functions[funcIdx]? = some f →
          f.blocks[blockIdx]? = some blk →
          mem.length = opt.memSize →
          st.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize mem)) →
          st.stack = [] →
          st.locals[fp.pcLocal.toNat]? = some (.i32 (UInt32.ofNat blockIdx)) →
          (∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
            ∃ (cur : WasmVal), st.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty) →
          initBlockHoldingAt fp blk.params 0 (List.replicate fp.pcLocal.toNat noVal) = some hold →
          defG0.length = f.valueTypes.length →
          validateBlockParams f.valueTypes.length blk.params defG0 (List.replicate f.valueTypes.length false) = some (defG1, defB1) →
          EnvTyped f defB1 env →
          LocalsMatch f fp defB1 hold env st.locals →
          evalV2Core opt fuel mem (.block funcIdx blockIdx env) = res →
          ((∃ rv fm rf, res = .ok (rv, fm, rf)) ∨ res = .error .trapped) →
          (∃ wfuel retSt rv fm rf,
            res = .ok (rv, fm, rf) ∧
            rf ≤ fuel ∧ fm.length = opt.memSize ∧ maskVal f.retTy rv = rv ∧
            retSt.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize fm)) ∧
            retSt.effects = st.effects ∧
            execSInstrs funcs wfuel st
              [.loop .empty (wrapBlockRange [.plain (.localGet fp.pcLocal), .plain (.brTable cf.labels cf.defLbl)]
                (cf.shs.map BlockShape.toSInstrs) ++ [.plain .unreachable])] =
              .ret (encodeWasmVal f.retTy rv) retSt) ∨
          (∃ wfuel,
            res = .error .trapped ∧
            execSInstrs funcs wfuel st
              [.loop .empty (wrapBlockRange [.plain (.localGet fp.pcLocal), .plain (.brTable cf.labels cf.defLbl)]
                (cf.shs.map BlockShape.toSInstrs) ++ [.plain .unreachable])] =
              .trap .unreachable) := by
        intro funcIdx blockIdx f fp cb fn cf defG0 defG1 defB1 hold env mem st res blk
          hf hblk hmemLen hpad hst hpc hltys hih hdG0 hvp hEnvT hlm heval hresKind
        have hblkLt : blockIdx < f.blocks.length := (List.getElem?_eq_some_iff.mp hblk).1
        have hshLt : blockIdx < cf.shs.length := by rw [cf.hshsLen]; exact hblkLt
        let sh := cf.shs[blockIdx]'hshLt
        have hsh : cf.shs[blockIdx]? = some sh := List.getElem?_eq_getElem hshLt
        obtain ⟨pos, np, hmSh, hchkBlk⟩ := cf.hblks blockIdx blk sh hblk hsh
        obtain ⟨_, hold0, p1, hold1, hih0, hbi, htermChk⟩ := checkBlock_extract hchkBlk
        rw [hih] at hih0; cases hih0
        obtain ⟨dG0', dG1', dB1', dG2', dB2', hdG0', hvp', hbiVal', _, _, htermVal⟩ :=
          validateFunctionV2_target_params_ok cf.hfval hblk
        have hdB1Eq : dB1' = defB1 := by
          rw [exec_edgeTransfer_defB_eq hdG0' hvp', exec_edgeTransfer_defB_eq hdG0 hvp]
        subst dB1'
        -- Align validateBlockInstrs sub-definition invariant from dG1'
        have hsub1 : SubDef defB1 dG1' := by
          exact (validateBlockParams_spec hdG0' (by simp)
            (fun _ hid => by rw [List.getElem?_replicate] at hid; split at hid <;> cases hid) hvp').2.2.1
        let stLoop := { st with ctrlDepth := st.ctrlDepth + 1, peakCtrl := max st.peakCtrl (st.ctrlDepth + 1), steps := st.steps + 1 }
        let stDisp := { stLoop with ctrlDepth := stLoop.ctrlDepth + (cf.shs.length - 1 - blockIdx) }
        have hvalLocs : ∀ (id : Nat) (ty : IntTy), f.valueTypes[id]? = some ty →
            ∃ (loc : UInt32), fp.valLocals[id]? = some loc ∧ loc.toNat < fp.pcLocal.toNat := fun id ty hty => by
          obtain ⟨loc, hvl, hlt, _⟩ := cf.hvalLocs id ty hty; exact ⟨loc, hvl, hlt⟩
        have hnb32 : f.blocks.length < 2 ^ 32 := Nat.lt_trans cf.hnbLt noVal.toBitVec.isLt
        have hdisp := execSInstrs_brTable_dispatch (funcs := funcs) (defLbl := cf.defLbl)
          (st := { stLoop with ctrlDepth := stLoop.ctrlDepth + cf.shs.length })
          hpc hblkLt hnb32 cf.hlabels.1 cf.hlabels.2.2
        have hbiVal0 : validateBlockInstrs opt f (blk.instrs.drop 0) dG1' defB1 = some (dG2', dB2') := by
          simpa using hbiVal'
        have hevalI : evalV2Core opt fuel mem (.instrs funcIdx blockIdx (blk.instrs.drop 0) env) = res := by
          simpa [evalV2Core, hf, hblk] using heval
        have hlmD : LocalsMatch f fp defB1 hold env stDisp.locals := hlm
        obtain ⟨segPre, hmPre, hpPre, hpreRes⟩ :=
          exec_blockInstrs_sim (funcs := funcs) (st := stDisp)
            hmemLe hmemLen hpad cf.hnvLt (Nat.le_trans hmSh.1 hmSh.2.1) hst hsub1 hEnvT hlmD hltys hvalLocs
            hbiVal0 hbi hfuncSig hcallOk hcallTrap hevalI hresKind
        -- Helper: wrap any single-block result (r = .br 0 st' | .ret rv st' | .trap .unreachable) out of loop body
        have hwrap : ∀ (fBody : Nat) (r : CtrlResult),
            (match r with | .br 0 _ | .ret _ _ | .trap _ => True | _ => False) →
            SameDataResult (execSInstrs funcs fBody stDisp sh.toSInstrs) (brShift (cf.shs.length - 1 - blockIdx) r) →
            ∃ r', execSInstrs funcs (3 + fBody + cf.shs.length) stLoop
              (wrapBlockRange [.plain (.localGet fp.pcLocal), .plain (.brTable cf.labels cf.defLbl)]
                (cf.shs.map BlockShape.toSInstrs) ++ [.plain .unreachable]) = r' ∧
              SameDataResult r' r := by
          intro fBody r hr hbr
          let st1Disp := { stLoop with ctrlDepth := stLoop.ctrlDepth + cf.shs.length }
          have hdisp' : ∃ st1', execSInstrs funcs 3
              { stLoop with ctrlDepth := stLoop.ctrlDepth + (cf.shs.map BlockShape.toSInstrs).length }
              [.plain (.localGet fp.pcLocal), .plain (.brTable cf.labels cf.defLbl)] = .br blockIdx st1' ∧
              SameCore st1' st1Disp := by
            simpa [List.length_map, cf.hshsLen, st1Disp] using hdisp
          obtain ⟨r', hwr, hwrD⟩ := execSInstrs_wrapBlockRange_dispatch
            [.plain (.localGet fp.pcLocal), .plain (.brTable cf.labels cf.defLbl)]
            (cf.shs.map BlockShape.toSInstrs) blockIdx stLoop st1Disp 3 fBody
            (by simp [List.length_map, hshLt]) hdisp' r hr
            (fun b hb => by
              simp [List.getElem?_map, hsh] at hb; subst hb
              exact ⟨_, rfl, by simpa [List.length_map, stDisp, st1Disp] using hbr⟩)
          have hnn : ∀ s, r' ≠ .next s := fun s hc => by
            subst hc; cases r <;> simp [SameDataResult] at hr hwrD
          exact ⟨r', by simpa [List.length_map] using execSInstrs_append_term hwr hnn, hwrD⟩
        -- Case split on blk.term, handling early trap inside blk.instrs first
        rcases hpreRes with ⟨wPre, hresTr, hePreTr⟩ | ⟨wPre, st1, mem1, env1, f1, hf1Le, hml1, hpd1, hst1, hcd1, hef1, hsub1', hEnv1, hlm1, hltys1, hpc1, hePre, hevalTerm⟩
        · -- Early trap inside a `.call` in `blk.instrs`
          have hshTrap : ∃ fB, execSInstrs funcs fB stDisp sh.toSInstrs = .trap .unreachable := by
            have hp1Le : p1 ≤ np := by
              cases htm : blk.term with
              | trap =>
                  rw [htm] at htermChk; exact (MatchesAt_of_expectInstr htermChk).1
              | ret val =>
                  rw [htm] at htermChk; obtain ⟨_, p2, _, hg, hr⟩ := htermChk
                  exact Nat.le_trans (MatchesAt_of_expectLocalGet hg).1 (MatchesAt_of_expectInstr hr).1
              | jump target args =>
                  rw [htm] at htermChk
                  exact (checkEdgeTransfer_matches_plain hmPre.2.1 htermChk).choose_spec.1.1
              | brIf cond tt ta et ea =>
                  rw [htm] at htermChk
                  obtain ⟨cLoc, cTy, p2, p2b, p3, p4, p5, p6, _, _, hg, h64, hif, het, hel, hee, hend⟩ := htermChk
                  have hp2b : p2 ≤ p2b := by
                    by_cases hc64 : cTy.is64 = true
                    · simp only [hc64, ↓reduceIte] at h64
                      obtain ⟨p2a, ha, hb⟩ := h64
                      exact Nat.le_trans (MatchesAt_of_expectI64Const ha).1 (MatchesAt_of_expectInstr hb).1
                    · simp only [hc64, Bool.false_eq_true, ↓reduceIte] at h64; omega
                  have h1 := (MatchesAt_of_expectLocalGet hg).1
                  have h2 := (MatchesAt_of_expectInstr hif).1
                  have h3 := (checkEdgeTransfer_matches_plain (by have := (MatchesAt_of_expectInstr hif).2.1; exact this) het).choose_spec.1.1
                  have h4 := (MatchesAt_of_expectInstr hel).1
                  have h5 := (checkEdgeTransfer_matches_plain (by have := (MatchesAt_of_expectInstr hel).2.1; exact this) hee).choose_spec.1.1
                  have h6 := (MatchesAt_of_expectInstr hend).1
                  omega
            cases hshEq : sh with
            | flat raw =>
                have hmSh' : MatchesAt cb.body pos np raw := by rw [hshEq] at hmSh; exact hmSh
                obtain ⟨rawTail, hrawEq⟩ := MatchesAt_prefix_eq_of_le hmSh' hmPre hp1Le
                refine ⟨wPre, ?_⟩
                simp only [BlockShape.toSInstrs, hrawEq, List.map_append]
                exact execSInstrs_append_term hePreTr (fun _ hc => by cases hc)
            | brIf pre t e =>
                have hmSh' : MatchesAt cb.body pos np (BlockShape.brIf pre t e).toRaw := by rw [hshEq] at hmSh; exact hmSh
                obtain ⟨preTail, hpreEq⟩ := MatchesAt_prefix_eq_brIf hmSh' hmPre hpPre
                refine ⟨wPre, ?_⟩
                simp only [BlockShape.toSInstrs, hpreEq, List.map_append, List.append_assoc]
                exact execSInstrs_append_term hePreTr (fun _ hc => by cases hc)
          obtain ⟨fB, hfB⟩ := hshTrap
          obtain ⟨r', hwr, hwrD⟩ := hwrap fB (.trap .unreachable) trivial (by rw [hfB]; rfl)
          cases r' <;> simp [SameDataResult] at hwrD; subst hwrD
          exact Or.inr ⟨_, hresTr, execSInstrs_loop_step_trap hwr⟩
        · -- All instructions in blk.instrs completed; evaluate blk.term
          simp only [evalV2Core, hf, hblk] at hevalTerm
          cases hterm : blk.term with
          | trap =>
              rw [hterm] at htermChk hevalTerm
              have hresTr : res = .error .trapped := by simpa [hterm] using hevalTerm.symm
              have hmU := MatchesAt_of_expectInstr htermChk
              have hshEq : sh = .flat (segPre ++ [.unreachable]) := by
                have hraw : sh.toRaw = segPre ++ [.unreachable] := MatchesAt_unique hmSh (hmPre.trans hmU)
                cases hsc : sh with
                | flat raw => rw [hsc] at hraw; simp only [BlockShape.toRaw] at hraw; rw [hraw]
                | brIf p t e =>
                    rw [hsc] at hraw
                    exfalso; have hm : Instr.if_ .empty ∈ segPre ++ [.unreachable] := by
                      rw [← hraw]; simp [BlockShape.toRaw]
                    rcases List.mem_append.mp hm with h | h
                    · exact absurd (hpPre _ h) (by simp [IsPlain])
                    · simp at h
              have heU : execSInstrs funcs 2 st1 [.plain .unreachable] = .trap .unreachable := by
                rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; rfl
              have hfB := execSInstrs_append_next hePre heU (by simp)
              obtain ⟨r', hwr, hwrD⟩ := hwrap (wPre + 2) (.trap .unreachable) trivial
                (by rw [hshEq]; dsimp only [BlockShape.toSInstrs, brShift]; rw [List.map_append, List.map_singleton, hfB]; rfl)
              cases r' <;> simp [SameDataResult] at hwrD; subst hwrD
              exact Or.inr ⟨_, hresTr, execSInstrs_loop_step_trap hwr⟩
          | ret val =>
              rw [hterm] at htermChk htermVal hevalTerm
              obtain ⟨vLoc, p2, hch, hg, hr⟩ := htermChk
              obtain ⟨hdVal, htyVal⟩ := htermVal
              obtain ⟨rv, hrv, hrmask, hvLoc⟩ := LocalsMatch_lookup cf.hnvLt hlm1 hch htyVal
              have hresOk : res = .ok (rv, mem1, f1) := by
                simp [hrv, hrmask] at hevalTerm; exact hevalTerm.symm
              obtain ⟨sG, hmG, hpG, stG, heG, hsG, hloG, hmeG, hcdG, hefG⟩ :=
                exec_localGet (funcs := funcs) hvLoc hg
              have hret : execSInstrs funcs 2 stG [.plain .ret] =
                  .ret (encodeWasmVal f.retTy rv) { stG with stack := [], steps := stG.steps + 1 } := by
                rw [execSInstrs_plain_eq (by intro c hc; cases hc)]; dsimp only [execPlainOp]; rw [hsG, hst1]
              have hmR := MatchesAt_of_expectInstr hr
              have hshEq : sh = .flat (segPre ++ sG ++ [.ret]) := by
                have hraw : sh.toRaw = segPre ++ sG ++ [.ret] :=
                  MatchesAt_unique hmSh (by simpa [List.append_assoc] using (hmPre.trans hmG).trans hmR)
                cases hsc : sh with
                | flat raw => rw [hsc] at hraw; simp only [BlockShape.toRaw] at hraw; rw [hraw]
                | brIf p t e =>
                    rw [hsc] at hraw
                    exfalso; have hm : Instr.if_ .empty ∈ segPre ++ sG ++ [.ret] := by
                      rw [← hraw]; simp [BlockShape.toRaw]
                    rcases List.mem_append.mp hm with h1 | h2
                    · rcases List.mem_append.mp h1 with h | h
                      · exact absurd (hpPre _ h) (by simp [IsPlain])
                      · exact absurd (hpG _ h) (by simp [IsPlain])
                    · simp at h2
              have hfB := execSInstrs_append_next (execSInstrs_append_next hePre heG (by simp)) hret (by simp)
              obtain ⟨r', hwr, hwrD⟩ := hwrap (wPre + 2 + 2)
                (.ret (encodeWasmVal f.retTy rv) { stG with stack := [], steps := stG.steps + 1 }) trivial
                (by rw [hshEq]; dsimp only [BlockShape.toSInstrs, brShift]; simp only [List.map_append, List.map_singleton, List.append_assoc]; rw [← List.append_assoc, hfB]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
              cases r' <;> simp [SameDataResult] at hwrD
              rename_i rvOut retSt
              rcases hwrD with ⟨rfl, _, _, hretMem, hretEff⟩
              exact Or.inl ⟨_, retSt, rv, mem1, f1, hresOk, hf1Le, hml1, hrmask,
                by rw [hretMem, hmeG, hpd1],
                by rw [hretEff, hefG, hef1],
                execSInstrs_loop_step_ret hwr⟩
          | jump target args =>
              rw [hterm] at htermChk htermVal; simp only [hterm] at hevalTerm
              obtain ⟨tb, htb, hargsLen, hargTys⟩ := checkEdgeArgs_types htermVal
              obtain ⟨tdG0, tdG1, tdB1, _, _, htdG0, htvp, _, htbNd, htbLt, _⟩ :=
                validateFunctionV2_target_params_ok cf.hfval htb
              have hargDef : ∀ (k a p : Nat), args[k]? = some a → tb.params[k]? = some p →
                  dB2'[a]? = some true ∧ ∃ ty, f.valueTypes[a]? = some ty ∧ f.valueTypes[p]? = some ty := by
                intro k a p ha hp
                refine ⟨?_, hargTys k a p ha hp⟩
                dsimp only at htermVal; unfold checkEdgeArgs at htermVal; rw [htb] at htermVal
                simp only [Bool.and_eq_true, List.all_eq_true] at htermVal
                have hk1 := (List.getElem?_eq_some_iff.mp ha).1
                have hk2 := (List.getElem?_eq_some_iff.mp hp).1
                have hm : (a, p) ∈ args.zip tb.params := by
                  rw [List.mem_iff_getElem]; refine ⟨k, by simp; omega, ?_⟩
                  have h1 : args[k] = a := by have := List.getElem?_eq_getElem hk1; rw [this] at ha; cases ha; rfl
                  have h2 : tb.params[k] = p := by have := List.getElem?_eq_getElem hk2; rw [this] at hp; cases hp; rfl
                  simp [h1, h2]
                have hpr := htermVal.2 (a, p) hm
                cases hda : dB2'[a]? with
                | none => simp [hda] at hpr
                | some b => cases b <;> simp [hda] at hpr ⊢
              have hpcCur1 : ∃ cur, st1.locals[fp.pcLocal.toNat]? = some cur ∧ cur.ty = .i32 :=
                ⟨.i32 (UInt32.ofNat blockIdx), by rw [hpc1]; exact hpc, rfl⟩
              cases f1 with
              | zero =>
                  simp at hevalTerm
                  rcases hresKind with ⟨_, _, _, hr⟩ | hr <;> rw [hr] at hevalTerm <;> cases hevalTerm
              | succ f1' =>
                  have hf1Lt : f1' < fuel := by omega
                  simp only [htb] at hevalTerm
                  obtain ⟨sE, fE, hmE, hpE, nextArgs, nextEnv, hold0', defB0, stE,
                    hgather, hbind, hihT, ⟨_, _, hdefB0Eq⟩, hEnvT', hlmE, hltysE, hpcE, hsE, hmE', hcdE, hefE, heE⟩ :=
                    exec_edgeTransfer (funcs := funcs) cf.hnvLt cf.hnbLt hmPre.2.1 hst1 htb hvalLocs
                      (by have := hlm1.2.1; exact this) hpcCur1 hltys1 hlm1 hEnv1 hargDef htbNd htbLt htermChk
                  rw [hgather] at hevalTerm; dsimp only at hevalTerm
                  rw [hbind] at hevalTerm; dsimp only at hevalTerm
                  rw [show evalV2Core opt f1' mem1 (.instrs funcIdx target tb.instrs nextEnv) = evalV2Core opt f1' mem1 (.block funcIdx target nextEnv) by simp [evalV2Core, hf, htb]] at hevalTerm
                  have hshEq : sh = .flat (segPre ++ sE) := by
                    have hraw : sh.toRaw = segPre ++ sE := MatchesAt_unique hmSh (hmPre.trans hmE)
                    cases hsc : sh with
                    | flat raw => rw [hsc] at hraw; simp only [BlockShape.toRaw] at hraw; rw [hraw]
                    | brIf p t e =>
                        rw [hsc] at hraw
                        exfalso; have hm : Instr.if_ .empty ∈ segPre ++ sE := by
                          rw [← hraw]; simp [BlockShape.toRaw]
                        rcases List.mem_append.mp hm with h | h
                        · exact absurd (hpPre _ h) (by simp [IsPlain])
                        · exact absurd (hpE _ h) (by simp [IsPlain])
                  have hfB := execSInstrs_append_next hePre heE (by simp)
                  have hdNat : (UInt32.ofNat (f.blocks.length - 1 - blockIdx)).toNat = cf.shs.length - 1 - blockIdx := by
                    rw [cf.hshsLen]; exact Nat.mod_eq_of_lt (by omega)
                  obtain ⟨r', hwr, hwrD⟩ := hwrap (wPre + fE) (.br 0 stE) trivial
                    (by rw [hshEq]; dsimp only [BlockShape.toSInstrs, brShift]; rw [List.map_append, hfB, hdNat]; exact ⟨by omega, rfl, rfl, rfl, rfl⟩)
                  cases r' <;> simp [SameDataResult] at hwrD
                  rename_i d' stJ; rcases hwrD with ⟨rfl, hsJ, hloJ, hmeJ, hefJ⟩
                  have hdB0Eq : tdB1 = defB0 := by
                    rw [exec_edgeTransfer_defB_eq htdG0 htvp, hdefB0Eq]
                  subst hdB0Eq
                  have hstJMem : stJ.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize mem1)) := by
                    rw [hmeJ, hmE', hpd1]
                  have hltysJ : ∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
                      ∃ (cur : WasmVal), stJ.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty := fun loc ty id hty hvl => by
                    rw [hloJ]; exact hltysE loc ty id hty hvl
                  rcases hresKind with ⟨rv, fm, rf, rfl⟩ | rfl
                  · obtain ⟨wrest, retSt, hremLe, hfmLen, hrvMask, hretMem, hretEff, hrest⟩ :=
                      (ih f1' hf1Lt).1 funcIdx target f fp cb fn cf tdG0 tdG1 tdB1 hold0' nextEnv mem1
                        { stJ with ctrlDepth := st.ctrlDepth } rv fm rf tb
                        hf htb hml1 hstJMem (hsJ.trans hsE) (by rw [hloJ]; exact hpcE) hltysJ hihT htdG0 htvp hEnvT'
                        (by rw [hloJ]; exact hlmE) hevalTerm
                    exact Or.inl ⟨_, retSt, rv, fm, rf, rfl, by omega, hfmLen, hrvMask, hretMem,
                      by rw [hretEff, hefJ, hefE, hef1],
                      execSInstrs_loop_step_br0 hwr hrest (by simp)⟩
                  · obtain ⟨wrest, hrest⟩ :=
                      (ih f1' hf1Lt).2 funcIdx target f fp cb fn cf tdG0 tdG1 tdB1 hold0' nextEnv mem1
                        { stJ with ctrlDepth := st.ctrlDepth } tb
                        hf htb hml1 hstJMem (hsJ.trans hsE) (by rw [hloJ]; exact hpcE) hltysJ hihT htdG0 htvp hEnvT'
                        (by rw [hloJ]; exact hlmE) hevalTerm
                    exact Or.inr ⟨_, rfl, execSInstrs_loop_step_br0 hwr hrest (by simp)⟩
          | brIf cond tt ta et ea =>
              rw [hterm] at htermChk htermVal; simp only [hterm] at hevalTerm
              obtain ⟨cLoc, cTy, p2, p2b, p3, p4, p5, p6, hchC, hcTy, hgC, h64Chk, hif, het, hel, hee, hend⟩ := htermChk
              obtain ⟨hcDef, htaVal, heaVal⟩ := htermVal
              obtain ⟨cv, hcv, hcMask, hcLoc⟩ := LocalsMatch_lookup cf.hnvLt hlm1 hchC hcTy
              have hpcCur1 : ∃ cur, st1.locals[fp.pcLocal.toNat]? = some cur ∧ cur.ty = .i32 :=
                ⟨.i32 (UInt32.ofNat blockIdx), by rw [hpc1]; exact hpc, rfl⟩
              have hargDefOf : ∀ (tgt : Nat) (eArgs : List Nat) (tb : BlockV2),
                  checkEdgeArgs f dB2' tgt eArgs = true → f.blocks[tgt]? = some tb →
                  ∀ (k a p : Nat), eArgs[k]? = some a → tb.params[k]? = some p →
                    dB2'[a]? = some true ∧ ∃ ty, f.valueTypes[a]? = some ty ∧ f.valueTypes[p]? = some ty := by
                intro tgt eArgs tb hcea htb k a p ha hp
                obtain ⟨tb', htb', _, hargTys⟩ := checkEdgeArgs_types hcea
                rw [htb] at htb'; cases htb'
                refine ⟨?_, hargTys k a p ha hp⟩
                unfold checkEdgeArgs at hcea; rw [htb] at hcea
                simp only [Bool.and_eq_true, List.all_eq_true] at hcea
                have hk1 := (List.getElem?_eq_some_iff.mp ha).1
                have hk2 := (List.getElem?_eq_some_iff.mp hp).1
                have hm : (a, p) ∈ eArgs.zip tb.params := by
                  rw [List.mem_iff_getElem]; refine ⟨k, by simp; omega, ?_⟩
                  have h1 : eArgs[k] = a := by have := List.getElem?_eq_getElem hk1; rw [this] at ha; cases ha; rfl
                  have h2 : tb.params[k] = p := by have := List.getElem?_eq_getElem hk2; rw [this] at hp; cases hp; rfl
                  simp [h1, h2]
                have hpr := hcea.2 (a, p) hm
                cases hda : dB2'[a]? with
                | none => simp [hda] at hpr
                | some b => cases b <;> simp [hda] at hpr ⊢
              obtain ⟨sG, hmG, hpG, stG, heG, hsG, hloG, hmeG, hcdG, hefG⟩ :=
                exec_localGet (funcs := funcs) hcLoc hgC
              have hcondStep : ∃ sCond fCond cWord stC,
                  MatchesAt cb.body p1 p2b sCond ∧ (∀ i ∈ sCond, IsPlain i) ∧
                  execSInstrs funcs fCond st1 (sCond.map .plain) = .next stC ∧
                  stC.stack = .i32 cWord :: [] ∧
                  stC.locals = st1.locals ∧ stC.mem = st1.mem ∧ stC.ctrlDepth = st1.ctrlDepth ∧ stC.effects = st1.effects ∧
                  (cWord != 0) = (cv != 0) := by
                by_cases hc64 : cTy.is64 = true
                · simp only [hc64, ↓reduceIte] at h64Chk
                  obtain ⟨p2a, hzero, hne⟩ := h64Chk
                  obtain ⟨sZ, hmZ, hpZ, stZ, heZ, hsZ, hloZ, hmeZ, hcdZ, hefZ⟩ :=
                    exec_i64Const (funcs := funcs) hzero
                  let cWord : UInt32 := if cv != 0 then 1 else 0
                  let stC : ExecState := { stZ with stack := [.i32 cWord], steps := stZ.steps + 1 }
                  have heNe : execSInstrs funcs 2 stZ [.plain .i64Ne] = .next stC := by
                    rw [execSInstrs_plain_eq (by intro c hc; cases hc)]
                    dsimp only [execPlainOp, execPlainOp.execI64Bin]
                    rw [hsZ, hsG, hst1]; simp [encodeWasmVal, hc64, cWord, stC]; rfl
                  have heAll := execSInstrs_append_next (execSInstrs_append_next heG heZ (by simp)) heNe (by simp)
                  refine ⟨sG ++ sZ ++ [.i64Ne], 2 + 2 + 2, cWord, stC,
                    by simpa [List.append_assoc] using (hmG.trans hmZ).trans (MatchesAt_of_expectInstr hne),
                    IsPlain_append (IsPlain_append hpG hpZ) (by simp [IsPlain]),
                    by simpa [List.map_append, List.append_assoc] using heAll, rfl,
                    hloZ.trans hloG, hmeZ.trans hmeG, hcdZ.trans hcdG, hefZ.trans hefG, ?_⟩
                  by_cases hcv0 : (cv != 0) = true <;> simp [cWord, hcv0]
                · have hc32 : cTy.is64 = false := by cases h' : cTy.is64 <;> simp_all
                  simp only [hc32, Bool.false_eq_true, ↓reduceIte] at h64Chk; subst h64Chk
                  have hma : cv.toUInt32.toUInt64 = cv :=
                    toUInt32_toUInt64_of_masked32 hc32 hcMask
                  refine ⟨sG, 2, cv.toUInt32, stG, hmG, hpG, heG, by rw [hsG, hst1]; simp [encodeWasmVal, hc32],
                    hloG, hmeG, hcdG, hefG, ?_⟩
                  by_cases hcv0 : cv = 0
                  · subst hcv0; rfl
                  · have hne32 : cv.toUInt32 ≠ 0 := fun hz => hcv0 (by rw [← hma, hz]; rfl)
                    have h1 : (cv.toUInt32 != 0) = true := bne_iff_ne.mpr hne32
                    have h2 : (cv != 0) = true := bne_iff_ne.mpr hcv0
                    rw [h1, h2]
              obtain ⟨sCond, fCond, cWord, stC, hmCond, hpCond, heCond, hsC, hloC, hmeC, hcdC, hefC, hcondEq⟩ := hcondStep
              obtain ⟨sTraw, hmTraw, hpTraw⟩ := checkEdgeTransfer_matches_plain (MatchesAt_of_expectInstr hif).2.1 het
              obtain ⟨sEraw, hmEraw, hpEraw⟩ := checkEdgeTransfer_matches_plain (MatchesAt_of_expectInstr hel).2.1 hee
              have hshEq : sh = .brIf (segPre ++ sCond) sTraw sEraw := by
                have hmRaw : MatchesAt cb.body pos np (BlockShape.brIf (segPre ++ sCond) sTraw sEraw).toRaw := by
                  simpa [BlockShape.toRaw, List.append_assoc] using
                    ((((((hmPre.trans hmCond).trans (MatchesAt_of_expectInstr hif)).trans hmTraw).trans
                      (MatchesAt_of_expectInstr hel)).trans hmEraw).trans (MatchesAt_of_expectInstr hend))
                have hraw : sh.toRaw = (BlockShape.brIf (segPre ++ sCond) sTraw sEraw).toRaw :=
                  MatchesAt_unique hmSh hmRaw
                exact BlockShape_eq_of_toRaw_eq (cf.hshsPlain sh (List.mem_of_getElem? hsh))
                  ⟨IsPlain_append hpPre hpCond, hpTraw, hpEraw⟩ hraw
              have hdepthNat : (UInt32.ofNat (f.blocks.length - blockIdx)).toNat = (f.blocks.length - 1 - blockIdx) + 1 := by
                have hlt : f.blocks.length - blockIdx < 2 ^ 32 := by omega
                rw [UInt32.toNat_ofNat_of_lt' hlt]; omega
              cases f1 with
              | zero =>
                  simp at hevalTerm
                  rcases hresKind with ⟨_, _, _, hr⟩ | hr <;> rw [hr] at hevalTerm <;> cases hevalTerm
              | succ f1' =>
                  have hf1Lt : f1' < fuel := by omega
                  simp only [hcv] at hevalTerm
                  let stIfBody : ExecState :=
                    { stC with stack := [], ctrlDepth := stC.ctrlDepth + 1,
                               peakCtrl := max stC.peakCtrl (stC.ctrlDepth + 1), steps := stC.steps + 1 }
                  have hifStep : ∃ (target : Nat) (tb : BlockV2) (nextArgs nextEnv : List UInt64) (hold0' : List UInt32) (defB0 : List Bool) (stE : ExecState) (fBranch : Nat),
                      f.blocks[target]? = some tb ∧
                      (let (t, ea') := if cv != 0 then (tt, ta) else (et, ea)
                       target = t ∧ gatherArgs env1 ea' = .ok nextArgs ∧
                       bindParams f.valueTypes.length f.valueTypes tb.params nextArgs = .ok nextEnv) ∧
                      initBlockHoldingAt fp tb.params 0 (List.replicate fp.pcLocal.toNat noVal) = some hold0' ∧
                      (defB0 = (List.range f.valueTypes.length).map (fun i => tb.params.contains i)) ∧
                      EnvTyped f defB0 nextEnv ∧
                      LocalsMatch f fp defB0 hold0' nextEnv stE.locals ∧
                      (∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
                        ∃ (cur : WasmVal), stE.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty) ∧
                      stE.locals[fp.pcLocal.toNat]? = some (.i32 (UInt32.ofNat target)) ∧
                      stE.stack = [] ∧ stE.mem = st1.mem ∧ stE.effects = st1.effects ∧
                      execSInstrs funcs fBranch stIfBody (if cWord != 0 then sTraw.map .plain else sEraw.map .plain) =
                        .br ((f.blocks.length - 1 - blockIdx) + 1) stE := by
                    by_cases htake : (cv != 0) = true
                    · have hcTake : (cWord != 0) = true := hcondEq.trans htake
                      obtain ⟨tb, htb, _, _⟩ := checkEdgeArgs_types htaVal
                      obtain ⟨_, _, _, _, _, _, _, _, htbNd, htbLt, _⟩ := validateFunctionV2_target_params_ok cf.hfval htb
                      have hargDef := hargDefOf tt ta tb htaVal htb
                      obtain ⟨sE, fE, hmE, hpE, nextArgs, nextEnv, hold0', defB0, stE,
                        hgather, hbind, hihT, ⟨_, _, hdefB0Eq⟩, hEnvT', hlmE, hltysE, hpcE, hsE, hmE', _, hefE, heE⟩ :=
                        exec_edgeTransfer (funcs := funcs) cf.hnvLt cf.hnbLt (MatchesAt_of_expectInstr hif).2.1
                          (rfl : stIfBody.stack = []) htb hvalLocs (by dsimp only [stIfBody]; rw [hloC]; exact hlm1.2.1) (by dsimp only [stIfBody]; rw [hloC]; exact hpcCur1)
                          (by dsimp only [stIfBody]; rw [hloC]; exact hltys1) (by dsimp only [stIfBody]; rw [hloC]; exact hlm1)
                          hEnv1 hargDef htbNd htbLt het
                      have hEq : sE = sTraw := MatchesAt_unique hmE hmTraw
                      subst hEq
                      exact ⟨tt, tb, nextArgs, nextEnv, hold0', defB0, stE, fE, htb,
                        by rw [htake]; exact ⟨rfl, hgather, hbind⟩, hihT, hdefB0Eq, hEnvT', hlmE, hltysE, hpcE, hsE,
                        by rw [hmE']; dsimp only [stIfBody]; exact hmeC, by rw [hefE]; dsimp only [stIfBody]; exact hefC,
                        by rw [hcTake]; rw [hdepthNat] at heE; exact heE⟩
                    · have hcSkip : (cWord != 0) = false := by
                        cases h' : (cWord != 0)
                        · rfl
                        · exact absurd (hcondEq.symm.trans h') htake
                      obtain ⟨tb, htb, _, _⟩ := checkEdgeArgs_types heaVal
                      obtain ⟨_, _, _, _, _, _, _, _, htbNd, htbLt, _⟩ := validateFunctionV2_target_params_ok cf.hfval htb
                      have hargDef := hargDefOf et ea tb heaVal htb
                      obtain ⟨sE, fE, hmE, hpE, nextArgs, nextEnv, hold0', defB0, stE,
                        hgather, hbind, hihT, ⟨_, _, hdefB0Eq⟩, hEnvT', hlmE, hltysE, hpcE, hsE, hmE', _, hefE, heE⟩ :=
                        exec_edgeTransfer (funcs := funcs) cf.hnvLt cf.hnbLt (MatchesAt_of_expectInstr hel).2.1
                          (rfl : stIfBody.stack = []) htb hvalLocs (by dsimp only [stIfBody]; rw [hloC]; exact hlm1.2.1) (by dsimp only [stIfBody]; rw [hloC]; exact hpcCur1)
                          (by dsimp only [stIfBody]; rw [hloC]; exact hltys1) (by dsimp only [stIfBody]; rw [hloC]; exact hlm1)
                          hEnv1 hargDef htbNd htbLt hee
                      have hEq : sE = sEraw := MatchesAt_unique hmE hmEraw
                      subst hEq
                      exact ⟨et, tb, nextArgs, nextEnv, hold0', defB0, stE, fE, htb,
                        by simp only [htake, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, hgather, hbind⟩, hihT, hdefB0Eq, hEnvT', hlmE, hltysE, hpcE, hsE,
                        by rw [hmE']; dsimp only [stIfBody]; exact hmeC, by rw [hefE]; dsimp only [stIfBody]; exact hefC,
                        by rw [hcSkip]; rw [hdepthNat] at heE; exact heE⟩
                  obtain ⟨target, tb, nextArgs, nextEnv, hold0', defB0, stE, fBranch, htb, hbrEq,
                    hihT, hdefB0Eq, hEnvT', hlmE, hltysE, hpcE, hsE, hmE', hefE, heBr⟩ := hifStep
                  obtain ⟨tdG0, tdG1, tdB1, _, _, htdG0, htvp, _, _, _, _⟩ :=
                    validateFunctionV2_target_params_ok cf.hfval htb
                  have heIf := execSInstrs_ifElse_br hsC heBr
                  have hfB := execSInstrs_append_next (execSInstrs_append_next hePre heCond (by simp)) heIf (by simp)
                  obtain ⟨r', hwr, hwrD⟩ := hwrap (wPre + fCond + (fBranch + 1)) (.br 0 { stE with ctrlDepth := stC.ctrlDepth })
                    trivial (by
                      rw [hshEq]
                      have hshEq' : (BlockShape.brIf (segPre ++ sCond) sTraw sEraw).toSInstrs =
                          segPre.map .plain ++ sCond.map .plain ++ [.ifElse .empty (sTraw.map .plain) (sEraw.map .plain)] := by
                        simp [BlockShape.toSInstrs, List.map_append, List.append_assoc]
                      rw [hshEq']
                      dsimp only [brShift]
                      rw [hfB]
                      exact ⟨by rw [cf.hshsLen], rfl, rfl, rfl, rfl⟩)
                  cases r' <;> simp [SameDataResult] at hwrD
                  rename_i d' stJ; rcases hwrD with ⟨rfl, hsJ, hloJ, hmeJ, hefJ⟩
                  have hdB0Eq : tdB1 = defB0 := by rw [exec_edgeTransfer_defB_eq htdG0 htvp, hdefB0Eq]
                  subst hdB0Eq
                  have hstJMem : stJ.mem = (if opt.memSize == 0 then none else some (padMem opt.memSize mem1)) := by
                    rw [hmeJ, hmE', hpd1]
                  have hltysJ : ∀ (loc : UInt32) (ty : IntTy) (id : Nat), f.valueTypes[id]? = some ty → fp.valLocals[id]? = some loc →
                      ∃ (cur : WasmVal), stJ.locals[loc.toNat]? = some cur ∧ cur.ty = wasmValType ty := fun loc ty id hty hvl => by
                    rw [hloJ]; exact hltysE loc ty id hty hvl
                  have hevalNext : evalV2Core opt f1' mem1 (.block funcIdx target nextEnv) = res := by
                    by_cases htake : (cv != 0) = true
                    · simp only [htake, ↓reduceIte] at hbrEq hevalTerm
                      rcases hbrEq with ⟨rfl, hga, hbp⟩
                      simp only [htb, hga, hbp] at hevalTerm
                      rw [show evalV2Core opt f1' mem1 (.block funcIdx target nextEnv) = evalV2Core opt f1' mem1 (.instrs funcIdx target tb.instrs nextEnv) by simp [evalV2Core, hf, htb]]
                      exact hevalTerm
                    · simp only [htake, Bool.false_eq_true, ↓reduceIte] at hbrEq hevalTerm
                      rcases hbrEq with ⟨rfl, hga, hbp⟩
                      simp only [htb, hga, hbp] at hevalTerm
                      rw [show evalV2Core opt f1' mem1 (.block funcIdx target nextEnv) = evalV2Core opt f1' mem1 (.instrs funcIdx target tb.instrs nextEnv) by simp [evalV2Core, hf, htb]]
                      exact hevalTerm
                  rcases hresKind with ⟨rv, fm, rf, rfl⟩ | rfl
                  · obtain ⟨wrest, retSt, hremLe, hfmLen, hrvMask, hretMem, hretEff, hrest⟩ :=
                      (ih f1' hf1Lt).1 funcIdx target f fp cb fn cf tdG0 tdG1 tdB1 hold0' nextEnv mem1
                        { stJ with ctrlDepth := st.ctrlDepth } rv fm rf tb
                        hf htb hml1 hstJMem (hsJ.trans hsE) (by rw [hloJ]; exact hpcE) hltysJ hihT htdG0 htvp hEnvT'
                        (by rw [hloJ]; exact hlmE) hevalNext
                    exact Or.inl ⟨_, retSt, rv, fm, rf, rfl, by omega, hfmLen, hrvMask, hretMem,
                      by rw [hretEff, hefJ, hefE, hef1],
                      execSInstrs_loop_step_br0 hwr hrest (by simp)⟩
                  · obtain ⟨wrest, hrest⟩ :=
                      (ih f1' hf1Lt).2 funcIdx target f fp cb fn cf tdG0 tdG1 tdB1 hold0' nextEnv mem1
                        { stJ with ctrlDepth := st.ctrlDepth } tb
                        hf htb hml1 hstJMem (hsJ.trans hsE) (by rw [hloJ]; exact hpcE) hltysJ hihT htdG0 htvp hEnvT'
                        (by rw [hloJ]; exact hlmE) hevalNext
                    exact Or.inr ⟨_, rfl, execSInstrs_loop_step_br0 hwr hrest (by simp)⟩
      exact ⟨(fun funcIdx blockIdx f fp cb fn cf defG0 defG1 defB1 hold env mem st rv fm rf blk
          hf hblk hm hpd hst hpc hltys hih hdG0 hvp hEnvT hlm hev => by
        rcases hblkStep funcIdx blockIdx f fp cb fn cf defG0 defG1 defB1 hold env mem st
          (.ok (rv, fm, rf)) blk hf hblk hm hpd hst hpc hltys hih hdG0 hvp hEnvT hlm hev (Or.inl ⟨_, _, _, rfl⟩)
          with ⟨w, rs, rv', fm', rf', heq, hr⟩ | ⟨_, heq, _⟩
        · cases heq; exact ⟨w, rs, hr⟩
        · cases heq),
        (fun funcIdx blockIdx f fp cb fn cf defG0 defG1 defB1 hold env mem st blk
          hf hblk hm hpd hst hpc hltys hih hdG0 hvp hEnvT hlm hev => by
        rcases hblkStep funcIdx blockIdx f fp cb fn cf defG0 defG1 defB1 hold env mem st
          (.error .trapped) blk hf hblk hm hpd hst hpc hltys hih hdG0 hvp hEnvT hlm hev (Or.inr rfl)
          with ⟨_, _, _, _, _, heq, _⟩ | ⟨w, _, hw⟩
        · cases heq
        · exact ⟨w, hw⟩)⟩


theorem validateWasmV2_sound
    (opt : ModuleV2) (plan : WasmV2Plan) (wasmBytes : List UInt8)
    (args : List UInt64) (initMem finalMem : List UInt8) (irFuel : Nat) (retVal : UInt64)
    (hmem : opt.memSize ≤ 4294967296)
    (hval : validateWasmV2 opt plan wasmBytes = true)
    (heval : evalModuleV2 opt opt.entryFunc args initMem irFuel = .ok (retVal, finalMem)) :
    ∃ wasmMod inst f wasmFuel stats,
      decodeWasmV2Module wasmBytes = some wasmMod ∧
      validateModule wasmMod = true ∧
      opt.functions[opt.entryFunc]? = some f ∧
      instantiate emptyEnv wasmMod (padMem opt.memSize initMem) = some inst ∧
      invoke inst mainExportName (encodeWasmArgs f args) wasmFuel =
        .ok (encodeWasmVal f.retTy retVal)
          (if opt.memSize == 0 then none else some (padMem opt.memSize finalMem)) stats ∧
      stats.effects = [] := by
  obtain ⟨hopt, wm, hdec, hms, hplLen, hfuns⟩ := validateWasmV2_extract hval
  obtain ⟨wm', hdec', hvalid⟩ := validateWasmV2_valid_module opt plan wasmBytes hmem hval
  rw [hdec] at hdec'; cases hdec'
  -- Extract evalFuncV2 success from evalModuleV2
  unfold evalModuleV2 at heval
  simp only [hopt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
  cases hf : opt.functions[opt.entryFunc]? with
  | none => simp [hf] at heval
  | some f =>
      simp only [hf] at heval
      by_cases har : (args.length != f.paramCount) = true
      · simp [har] at heval
      · simp only [har, Bool.false_eq_true, ↓reduceIte] at heval
        have hargsLen : args.length = f.paramCount := by simpa [bne_eq_false_iff_eq] using har
        by_cases hml : (initMem.length != opt.memSize) = true
        · simp [hml] at heval
        · simp only [hml, Bool.false_eq_true, ↓reduceIte] at heval
          have hinitLen : initMem.length = opt.memSize := by simpa [bne_eq_false_iff_eq] using hml
          cases hfe : evalFuncV2 opt opt.entryFunc args initMem irFuel with
          | error e => rw [hfe] at heval; cases heval
          | ok pr =>
              rcases pr with ⟨rv, fm, remF⟩
              rw [hfe] at heval; cases heval
              cases irFuel with
              | zero => simp [evalFuncV2] at hfe
              | succ irFuel' =>
                  unfold evalFuncV2 at hfe; simp only [hf] at hfe
                  cases hcb0 : f.blocks[0]? with
                  | none => simp [hcb0] at hfe
                  | some cb0 =>
                      simp only [hcb0] at hfe
                      cases hbp : bindParams f.valueTypes.length f.valueTypes cb0.params args with
                      | error e => rw [hbp] at hfe; cases hfe
                      | ok cenv =>
                          rw [hbp] at hfe
                          obtain ⟨inst, hinst, hinstMem, hinstExp, hinstEff, hinstLen, hinstFn⟩ :=
                            instantiate_of_valid hmem hvalid hms hinitLen
                          have hcompiled : ∀ (fi : Nat) (cf2 : FunctionV2), opt.functions[fi]? = some cf2 →
                              ∃ (fp : WasmV2FuncPlan) (cb : CodeBody) (fn : FuncInstance), inst.funcs[fi]? = some fn ∧ Nonempty (CompiledFunc opt cf2 fp cb fn) := by
                            intro fi cf2 hcf2
                            have hlt := (List.getElem?_eq_some_iff.mp hcf2).1
                            obtain ⟨f', fp, cb, hf', hfp, hcb, hchk⟩ :=
                              checkFunctionsAt_spec hfuns fi (Nat.zero_le _) hlt
                            rw [hcf2] at hf'; cases hf'
                            obtain ⟨fn, ft, cb', extra, sbody, hfn, hft, hcb', hex, hst, hct, hfnEq⟩ :=
                              hinstFn fi cf2 hcf2
                            rw [hcb] at hcb'; cases hcb'
                            have hfval : validateFunctionV2 opt cf2 = true := by
                              unfold validateModuleV2 at hopt
                              simp only [Bool.and_eq_true, List.all_eq_true] at hopt
                              exact hopt.2 cf2 (List.mem_of_getElem? hcf2)
                            refine ⟨fp, cb, fn, hfn, checkFunctionBool_compile hfval
                              (by rw [hfnEq]; exact hct) (by rw [hfnEq]) hex (by rw [hfnEq]; exact hst) hchk⟩
                          have hfuncSig : ∀ (c : Nat) (cf2 : FunctionV2), opt.functions[c]? = some cf2 →
                              ∃ (fn : FuncInstance), inst.funcs[c]? = some fn ∧ fn.funcType.results = [wasmValType cf2.retTy] ∧
                                ∀ (b0 : BlockV2), cf2.blocks[0]? = some b0 →
                                  fn.funcType.params.length = b0.params.length ∧
                                  ∀ (k p : Nat) (ty : IntTy), b0.params[k]? = some p → cf2.valueTypes[p]? = some ty →
                                    fn.funcType.params[k]? = some (wasmValType ty) := by
                            intro c cf2 hcf2
                            obtain ⟨fn, ft, _, _, _, hfn, _, _, _, _, hct, hfnEq⟩ := hinstFn c cf2 hcf2
                            refine ⟨fn, hfn, ?_, ?_⟩; all_goals rw [hfnEq]
                            · unfold checkFuncType at hct; split at hct; · cases hct
                              split at hct; · cases hct
                              simp only [Bool.and_eq_true, beq_iff_eq] at hct; exact hct.2
                            · intro b0 hb0
                              unfold checkFuncType at hct; rw [hb0] at hct; dsimp only at hct
                              split at hct; · cases hct
                              rename_i hlen
                              simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hlen
                              simp only [Bool.and_eq_true] at hct
                              refine ⟨by dsimp only at *; omega, fun k p ty hp hty => ?_⟩
                              have hkLt := (List.getElem?_eq_some_iff.mp hp).1
                              obtain ⟨_, pid, fpt, ty', hb0', hp', hfpt, hty', heq⟩ :=
                                checkFuncTypeParamsAt_spec hct.1 k (Nat.zero_le _) (by omega)
                              rw [hb0] at hb0'; cases hb0'; rw [hp] at hp'; cases hp'; rw [hty] at hty'; cases hty'
                              rw [hfpt, heq]
                          obtain ⟨efp, ecb, efn, hefn, ⟨ecomp⟩⟩ := hcompiled opt.entryFunc f hf
                          have hfindMain : inst.exports.find? (fun ex => ex.name == mainExportName) =
                              some { name := mainExportName, desc := .func (UInt32.ofNat opt.entryFunc) } := by
                            rw [hinstExp]
                            obtain ⟨_, _, _, _, _, _, _, _, _, _, hmem0, hmemPos⟩ :=
                              checkModuleStructure_spec hmem hms
                            by_cases hmz : opt.memSize = 0
                            · obtain ⟨_, hexp⟩ := hmem0 hmz; simp [hexp]
                            · obtain ⟨_, _, _, _, hexp⟩ := hmemPos hmz; simp [hexp]
                          have hentryLt : opt.entryFunc < 2 ^ 32 := by
                            have hs := checkModuleStructure_spec hmem hms
                            exact (hs.2.2.2.2.2.1 opt.entryFunc hs.2.1).choose_spec.choose_spec.1
                          have hentryNat : (UInt32.ofNat opt.entryFunc).toNat = opt.entryFunc :=
                            Nat.mod_eq_of_lt hentryLt
                          have hcb0Lt : ∀ p ∈ cb0.params, p < f.valueTypes.length := by
                            obtain ⟨_, _, _, _, _, _, _, _, _, hlt, _⟩ := validateFunctionV2_target_params_ok ecomp.hfval hcb0
                            exact hlt
                          have hencEq : encodeWasmArgs f args =
                              List.zipWith (fun p v => match f.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params args := by
                            unfold encodeWasmArgs; rw [hcb0]; dsimp only
                            have hzw : ∀ (ps : List Nat) (vs : List UInt64),
                                (∀ p ∈ ps, p < f.valueTypes.length) →
                                (ps.zip vs).map (fun (pid, v) => match f.valueTypes[pid]? with | some ty => encodeWasmVal ty v | none => .i32 v.toUInt32) =
                                List.zipWith (fun p v => match f.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) ps vs := by
                              intro ps; induction ps with
                              | nil => intro vs _; simp
                              | cons p ps ihp =>
                                  intro vs hlt; cases vs with
                                  | nil => simp
                                  | cons v vs =>
                                      simp only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons]
                                      have hpLt := hlt p (by simp)
                                      have hty := List.getElem?_eq_getElem hpLt
                                      simp only [hty, ihp vs (fun q hq => hlt q (by simp [hq]))]
                            exact hzw cb0.params args hcb0Lt
                          obtain ⟨fn', hfn', hresEq, hsigE⟩ := hfuncSig opt.entryFunc f hf
                          rw [hefn] at hfn'; cases hfn'
                          obtain ⟨hparLen, hparTy⟩ := hsigE cb0 hcb0
                          have hb0Len : cb0.params.length = f.paramCount := by
                            have := ecomp.hfval; unfold validateFunctionV2 at this; split at this; · cases this
                            rw [hcb0] at this; dsimp only at this; split at this; · cases this
                            rename_i _ hlen; simpa [bne_eq_false_iff_eq] using hlen
                          have hencLen : (encodeWasmArgs f args).length = efn.funcType.params.length := by
                            rw [hencEq, List.length_zipWith, hparLen, hb0Len, hargsLen, Nat.min_self]
                          have hencTy : argsMatchTypes (encodeWasmArgs f args) efn.funcType.params = true := by
                            have haux : ∀ (xs : List WasmVal) (ys : List ValType), xs.length = ys.length →
                                (∀ (k : Nat) (x : WasmVal) (y : ValType), xs[k]? = some x → ys[k]? = some y → x.ty = y) →
                                argsMatchTypes xs ys = true := by
                              intro xs; induction xs with
                              | nil => intro ys hl _; cases ys <;> simp [argsMatchTypes] at hl ⊢
                              | cons x xs ihx =>
                                  intro ys hl hall; cases ys with
                                  | nil => simp at hl
                                  | cons y ys =>
                                      simp only [argsMatchTypes, Bool.and_eq_true, beq_iff_eq]
                                      exact ⟨hall 0 x y rfl rfl, ihx ys (by simpa using hl) (fun k a b ha hb => hall (k + 1) a b ha hb)⟩
                            apply haux _ _ hencLen
                            intro k x y hx hy
                            rw [hencEq, List.getElem?_zipWith] at hx
                            cases hp : cb0.params[k]? with
                            | none => simp [hp] at hx
                            | some pid =>
                                cases hv : args[k]? with
                                | none => simp [hp, hv] at hx
                                | some av =>
                                    simp only [hp, hv] at hx
                                    have hpidLt := hcb0Lt pid (List.mem_of_getElem? hp)
                                    have hty := List.getElem?_eq_getElem hpidLt
                                    simp only [hty, Option.some.injEq] at hx; subst hx
                                    rw [hparTy k pid _ hp hty] at hy; cases hy
                                    exact wasmVal_ty_encodeWasmVal _ av
                          let initSt : ExecState := {
                            stack := [], locals := encodeWasmArgs f args ++ efn.extraLocalTypes.map WasmVal.zero,
                            mem := inst.mem, ctrlDepth := 1, peakStack := 0, peakCtrl := 1, steps := 0, effects := inst.initEffects
                          }
                          obtain ⟨wmask, st1, hold0, defG1, defB1, heM, hs1, hme1, hcd1, hef1, hpc0, hltys1, hh0, hvp, hEnvT, hlm1⟩ :=
                            exec_entry_setup (funcs := inst.funcs) (st := initSt) ecomp hcb0 hinitLen hargsLen hbp rfl (by simp [initSt, hencEq])
                          obtain ⟨wloop, retSt, _, _, _, hretMem, hretEff, hloop⟩ :=
                            (evalV2Core_loop_sim hmem hcompiled hfuncSig irFuel').1
                              opt.entryFunc 0 f efp ecb efn ecomp _ defG1 defB1 hold0 cenv initMem st1 retVal finalMem remF cb0
                              hf hcb0 hinitLen (by dsimp only [initSt] at hme1; rw [hme1, hinstMem]) hs1 hpc0 hltys1 hh0 (by simp) hvp hEnvT hlm1 hfe
                          have heAll := execSInstrs_append_next heM (execSInstrs_append_term (s2 := [.plain .unreachable]) hloop (fun _ hc => by cases hc)) (by simp)
                          refine ⟨wm, inst, f, wmask + wloop,
                            { steps := retSt.steps, peakStack := retSt.peakStack, peakCtrl := retSt.peakCtrl, effects := retSt.effects },
                            hdec, hvalid, rfl, hinst, ?_, by rw [hretEff, hef1]; exact hinstEff⟩
                          unfold invoke
                          rw [hfindMain]; dsimp only
                          rw [hentryNat, hefn]; dsimp only
                          simp only [hencLen, bne_self_eq_false, hencTy, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          have heBody : execSInstrs inst.funcs (wmask + wloop) initSt efn.body = .ret (encodeWasmVal f.retTy retVal) retSt := by
                            rw [ecomp.hbody]; simpa [List.append_assoc] using heAll
                          change (match execSInstrs inst.funcs (wmask + wloop) initSt efn.body with
                            | .ret rv finalSt => match efn.funcType.results with | [rt] => if rv.ty == rt then InvokeOutcome.ok rv finalSt.mem { steps := finalSt.steps, peakStack := finalSt.peakStack, peakCtrl := finalSt.peakCtrl, effects := finalSt.effects } else InvokeOutcome.trap .typeMismatch | _ => InvokeOutcome.trap .unexpectedReturnStack
                            | .next finalSt => match efn.funcType.results, finalSt.stack with | [rt], [rv] => if rv.ty == rt then InvokeOutcome.ok rv finalSt.mem { steps := finalSt.steps, peakStack := finalSt.peakStack, peakCtrl := finalSt.peakCtrl, effects := finalSt.effects } else InvokeOutcome.trap .typeMismatch | _, _ => InvokeOutcome.trap .unexpectedReturnStack
                            | .br _ _ => InvokeOutcome.trap .invalidLabel | .trap r => InvokeOutcome.trap r | .outOfFuel => InvokeOutcome.outOfFuel) = _
                          rw [heBody, hresEq]; simp [wasmVal_ty_encodeWasmVal, hretMem]


/-- **Gate 2 Soundness Theorem (Trapping Executions):**
    For any `.wasm` binary accepted by `validateWasmV2`, any trapping execution of
    `evalModuleV2` on `opt.entryFunc` is matched by instantiating the strictly decoded
    WebAssembly Core 1.0 module in `emptyEnv` and invoking `"main"`, producing
    `.trap .unreachable`. -/
theorem validateWasmV2_sound_trapped
    (opt : ModuleV2) (plan : WasmV2Plan) (wasmBytes : List UInt8)
    (args : List UInt64) (initMem : List UInt8) (irFuel : Nat)
    (hmem : opt.memSize ≤ 4294967296)
    (hval : validateWasmV2 opt plan wasmBytes = true)
    (heval : evalModuleV2 opt opt.entryFunc args initMem irFuel = .error .trapped) :
    ∃ wasmMod inst f wasmFuel,
      decodeWasmV2Module wasmBytes = some wasmMod ∧
      validateModule wasmMod = true ∧
      opt.functions[opt.entryFunc]? = some f ∧
      instantiate emptyEnv wasmMod (padMem opt.memSize initMem) = some inst ∧
      invoke inst mainExportName (encodeWasmArgs f args) wasmFuel = .trap .unreachable := by
  obtain ⟨hopt, wm, hdec, hms, hplLen, hfuns⟩ := validateWasmV2_extract hval
  obtain ⟨wm', hdec', hvalid⟩ := validateWasmV2_valid_module opt plan wasmBytes hmem hval
  rw [hdec] at hdec'; cases hdec'
  unfold evalModuleV2 at heval
  simp only [hopt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
  cases hf : opt.functions[opt.entryFunc]? with
  | none => simp [hf] at heval
  | some f =>
      simp only [hf] at heval
      by_cases har : (args.length != f.paramCount) = true
      · simp [har] at heval
      · simp only [har, Bool.false_eq_true, ↓reduceIte] at heval
        have hargsLen : args.length = f.paramCount := by simpa [bne_eq_false_iff_eq] using har
        by_cases hml : (initMem.length != opt.memSize) = true
        · simp [hml] at heval
        · simp only [hml, Bool.false_eq_true, ↓reduceIte] at heval
          have hinitLen : initMem.length = opt.memSize := by simpa [bne_eq_false_iff_eq] using hml
          cases hfe : evalFuncV2 opt opt.entryFunc args initMem irFuel with
          | ok pr => rw [hfe] at heval; cases heval
          | error e =>
              rw [hfe] at heval; cases heval
              cases irFuel with
              | zero => simp [evalFuncV2] at hfe
              | succ irFuel' =>
                  unfold evalFuncV2 at hfe; simp only [hf] at hfe
                  cases hcb0 : f.blocks[0]? with
                  | none => simp [hcb0] at hfe
                  | some cb0 =>
                      simp only [hcb0] at hfe
                      cases hbp : bindParams f.valueTypes.length f.valueTypes cb0.params args with
                      | error e =>
                          rw [hbp] at hfe
                          have heInv : e = .internalInvariant := by
                            unfold bindParams at hbp; split at hbp
                            · cases hbp; rfl
                            · have hgoErr : ∀ ps vs acc e', bindParams.go f.valueTypes ps vs acc = .error e' → e' = .internalInvariant := by
                                intro ps; induction ps with
                                | nil => intro vs acc e' hh; cases vs <;> simp [bindParams.go] at hh; cases hh; rfl
                                | cons p ps ihp =>
                                    intro vs acc e' hh; cases vs with
                                    | nil => simp [bindParams.go] at hh; cases hh; rfl
                                    | cons v vs =>
                                        simp only [bindParams.go] at hh
                                        split at hh
                                        · split at hh; exact ihp _ _ _ hh; cases hh; rfl
                                        · cases hh; rfl
                              exact hgoErr _ _ _ _ hbp
                          subst heInv; cases hfe
                      | ok cenv =>
                          rw [hbp] at hfe
                          obtain ⟨inst, hinst, hinstMem, hinstExp, hinstEff, hinstLen, hinstFn⟩ :=
                            instantiate_of_valid hmem hvalid hms hinitLen
                          have hcompiled : ∀ (fi : Nat) (cf2 : FunctionV2), opt.functions[fi]? = some cf2 →
                              ∃ (fp : WasmV2FuncPlan) (cb : CodeBody) (fn : FuncInstance), inst.funcs[fi]? = some fn ∧ Nonempty (CompiledFunc opt cf2 fp cb fn) := by
                            intro fi cf2 hcf2
                            have hlt := (List.getElem?_eq_some_iff.mp hcf2).1
                            obtain ⟨f', fp, cb, hf', hfp, hcb, hchk⟩ :=
                              checkFunctionsAt_spec hfuns fi (Nat.zero_le _) hlt
                            rw [hcf2] at hf'; cases hf'
                            obtain ⟨fn, ft, cb', extra, sbody, hfn, hft, hcb', hex, hst, hct, hfnEq⟩ :=
                              hinstFn fi cf2 hcf2
                            rw [hcb] at hcb'; cases hcb'
                            have hfval : validateFunctionV2 opt cf2 = true := by
                              unfold validateModuleV2 at hopt
                              simp only [Bool.and_eq_true, List.all_eq_true] at hopt
                              exact hopt.2 cf2 (List.mem_of_getElem? hcf2)
                            refine ⟨fp, cb, fn, hfn, checkFunctionBool_compile hfval
                              (by rw [hfnEq]; exact hct) (by rw [hfnEq]) hex (by rw [hfnEq]; exact hst) hchk⟩
                          have hfuncSig : ∀ (c : Nat) (cf2 : FunctionV2), opt.functions[c]? = some cf2 →
                              ∃ (fn : FuncInstance), inst.funcs[c]? = some fn ∧ fn.funcType.results = [wasmValType cf2.retTy] ∧
                                ∀ (b0 : BlockV2), cf2.blocks[0]? = some b0 →
                                  fn.funcType.params.length = b0.params.length ∧
                                  ∀ (k p : Nat) (ty : IntTy), b0.params[k]? = some p → cf2.valueTypes[p]? = some ty →
                                    fn.funcType.params[k]? = some (wasmValType ty) := by
                            intro c cf2 hcf2
                            obtain ⟨fn, ft, _, _, _, hfn, _, _, _, _, hct, hfnEq⟩ := hinstFn c cf2 hcf2
                            refine ⟨fn, hfn, ?_, ?_⟩; all_goals rw [hfnEq]
                            · unfold checkFuncType at hct; split at hct; · cases hct
                              split at hct; · cases hct
                              simp only [Bool.and_eq_true, beq_iff_eq] at hct; exact hct.2
                            · intro b0 hb0
                              unfold checkFuncType at hct; rw [hb0] at hct; dsimp only at hct
                              split at hct; · cases hct
                              rename_i hlen
                              simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hlen
                              simp only [Bool.and_eq_true] at hct
                              refine ⟨by dsimp only at *; omega, fun k p ty hp hty => ?_⟩
                              have hkLt := (List.getElem?_eq_some_iff.mp hp).1
                              obtain ⟨_, pid, fpt, ty', hb0', hp', hfpt, hty', heq⟩ :=
                                checkFuncTypeParamsAt_spec hct.1 k (Nat.zero_le _) (by omega)
                              rw [hb0] at hb0'; cases hb0'; rw [hp] at hp'; cases hp'; rw [hty] at hty'; cases hty'
                              rw [hfpt, heq]
                          obtain ⟨efp, ecb, efn, hefn, ⟨ecomp⟩⟩ := hcompiled opt.entryFunc f hf
                          have hfindMain : inst.exports.find? (fun ex => ex.name == mainExportName) =
                              some { name := mainExportName, desc := .func (UInt32.ofNat opt.entryFunc) } := by
                            rw [hinstExp]
                            obtain ⟨_, _, _, _, _, _, _, _, _, _, hmem0, hmemPos⟩ :=
                              checkModuleStructure_spec hmem hms
                            by_cases hmz : opt.memSize = 0
                            · obtain ⟨_, hexp⟩ := hmem0 hmz; simp [hexp]
                            · obtain ⟨_, _, _, _, hexp⟩ := hmemPos hmz; simp [hexp]
                          have hentryLt : opt.entryFunc < 2 ^ 32 := by
                            have hs := checkModuleStructure_spec hmem hms
                            exact (hs.2.2.2.2.2.1 opt.entryFunc hs.2.1).choose_spec.choose_spec.1
                          have hentryNat : (UInt32.ofNat opt.entryFunc).toNat = opt.entryFunc :=
                            Nat.mod_eq_of_lt hentryLt
                          have hcb0Lt : ∀ p ∈ cb0.params, p < f.valueTypes.length := by
                            obtain ⟨_, _, _, _, _, _, _, _, _, hlt, _⟩ := validateFunctionV2_target_params_ok ecomp.hfval hcb0
                            exact hlt
                          have hencEq : encodeWasmArgs f args =
                              List.zipWith (fun p v => match f.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) cb0.params args := by
                            unfold encodeWasmArgs; rw [hcb0]; dsimp only
                            have hzw : ∀ (ps : List Nat) (vs : List UInt64),
                                (∀ p ∈ ps, p < f.valueTypes.length) →
                                (ps.zip vs).map (fun (pid, v) => match f.valueTypes[pid]? with | some ty => encodeWasmVal ty v | none => .i32 v.toUInt32) =
                                List.zipWith (fun p v => match f.valueTypes[p]? with | some ty => encodeWasmVal ty v | none => .i32 0) ps vs := by
                              intro ps; induction ps with
                              | nil => intro vs _; simp
                              | cons p ps ihp =>
                                  intro vs hlt; cases vs with
                                  | nil => simp
                                  | cons v vs =>
                                      simp only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons]
                                      have hpLt := hlt p (by simp)
                                      have hty := List.getElem?_eq_getElem hpLt
                                      simp only [hty, ihp vs (fun q hq => hlt q (by simp [hq]))]
                            exact hzw cb0.params args hcb0Lt
                          obtain ⟨fn', hfn', _, hsigE⟩ := hfuncSig opt.entryFunc f hf
                          rw [hefn] at hfn'; cases hfn'
                          obtain ⟨hparLen, hparTy⟩ := hsigE cb0 hcb0
                          have hb0Len : cb0.params.length = f.paramCount := by
                            have := ecomp.hfval; unfold validateFunctionV2 at this; split at this; · cases this
                            rw [hcb0] at this; dsimp only at this; split at this; · cases this
                            rename_i _ hlen; simpa [bne_eq_false_iff_eq] using hlen
                          have hencLen : (encodeWasmArgs f args).length = efn.funcType.params.length := by
                            rw [hencEq, List.length_zipWith, hparLen, hb0Len, hargsLen, Nat.min_self]
                          have hencTy : argsMatchTypes (encodeWasmArgs f args) efn.funcType.params = true := by
                            have haux : ∀ (xs : List WasmVal) (ys : List ValType), xs.length = ys.length →
                                (∀ (k : Nat) (x : WasmVal) (y : ValType), xs[k]? = some x → ys[k]? = some y → x.ty = y) →
                                argsMatchTypes xs ys = true := by
                              intro xs; induction xs with
                              | nil => intro ys hl _; cases ys <;> simp [argsMatchTypes] at hl ⊢
                              | cons x xs ihx =>
                                  intro ys hl hall; cases ys with
                                  | nil => simp at hl
                                  | cons y ys =>
                                      simp only [argsMatchTypes, Bool.and_eq_true, beq_iff_eq]
                                      exact ⟨hall 0 x y rfl rfl, ihx ys (by simpa using hl) (fun k a b ha hb => hall (k + 1) a b ha hb)⟩
                            apply haux _ _ hencLen
                            intro k x y hx hy
                            rw [hencEq, List.getElem?_zipWith] at hx
                            cases hp : cb0.params[k]? with
                            | none => simp [hp] at hx
                            | some pid =>
                                cases hv : args[k]? with
                                | none => simp [hp, hv] at hx
                                | some av =>
                                    simp only [hp, hv] at hx
                                    have hpidLt := hcb0Lt pid (List.mem_of_getElem? hp)
                                    have hty := List.getElem?_eq_getElem hpidLt
                                    simp only [hty, Option.some.injEq] at hx; subst hx
                                    rw [hparTy k pid _ hp hty] at hy; cases hy
                                    exact wasmVal_ty_encodeWasmVal _ av
                          let initSt : ExecState := {
                            stack := [], locals := encodeWasmArgs f args ++ efn.extraLocalTypes.map WasmVal.zero,
                            mem := inst.mem, ctrlDepth := 1, peakStack := 0, peakCtrl := 1, steps := 0, effects := inst.initEffects
                          }
                          obtain ⟨wmask, st1, hold0, defG1, defB1, heM, hs1, hme1, hcd1, hef1, hpc0, hltys1, hh0, hvp, hEnvT, hlm1⟩ :=
                            exec_entry_setup (funcs := inst.funcs) (st := initSt) ecomp hcb0 hinitLen hargsLen hbp rfl (by simp [initSt, hencEq])
                          obtain ⟨wloop, hloop⟩ :=
                            (evalV2Core_loop_sim hmem hcompiled hfuncSig irFuel').2
                              opt.entryFunc 0 f efp ecb efn ecomp _ defG1 defB1 hold0 cenv initMem st1 cb0
                              hf hcb0 hinitLen (by dsimp only [initSt] at hme1; rw [hme1, hinstMem]) hs1 hpc0 hltys1 hh0 (by simp) hvp hEnvT hlm1 hfe
                          have heAll := execSInstrs_append_next heM (execSInstrs_append_term (s2 := [.plain .unreachable]) hloop (fun _ hc => by cases hc)) (by simp)
                          refine ⟨wm, inst, f, wmask + wloop, hdec, hvalid, rfl, hinst, ?_⟩
                          unfold invoke
                          rw [hfindMain]; dsimp only
                          rw [hentryNat, hefn]; dsimp only
                          simp only [hencLen, bne_self_eq_false, hencTy, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          have heBody : execSInstrs inst.funcs (wmask + wloop) initSt efn.body = .trap .unreachable := by
                            rw [ecomp.hbody]; simpa [List.append_assoc] using heAll
                          change (match execSInstrs inst.funcs (wmask + wloop) initSt efn.body with
                            | .ret rv finalSt => match efn.funcType.results with | [rt] => if rv.ty == rt then InvokeOutcome.ok rv finalSt.mem { steps := finalSt.steps, peakStack := finalSt.peakStack, peakCtrl := finalSt.peakCtrl, effects := finalSt.effects } else InvokeOutcome.trap .typeMismatch | _ => InvokeOutcome.trap .unexpectedReturnStack
                            | .next finalSt => match efn.funcType.results, finalSt.stack with | [rt], [rv] => if rv.ty == rt then InvokeOutcome.ok rv finalSt.mem { steps := finalSt.steps, peakStack := finalSt.peakStack, peakCtrl := finalSt.peakCtrl, effects := finalSt.effects } else InvokeOutcome.trap .typeMismatch | _, _ => InvokeOutcome.trap .unexpectedReturnStack
                            | .br _ _ => InvokeOutcome.trap .invalidLabel | .trap r => InvokeOutcome.trap r | .outOfFuel => InvokeOutcome.outOfFuel) = _
                          rw [heBody]


end Magnetite.Proofs.WasmV2Validator
