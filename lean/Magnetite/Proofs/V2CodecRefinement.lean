import Aeneas
import Magnetite.Extracted.MagnetiteV2Core
import Magnetite.MiniIRv2.Codec
import Magnetite.Proofs.V2EvalRefinement
import Magnetite.Proofs.V2CodecRoundTrip

/-!
# Refinement of `magnetite-ir-v2` Binary Interchange Codec

Connects the Charon+Aeneas-extracted Rust codec (`magnetite_ir_v2.codec.encode_module_v2` and
`magnetite_ir_v2.codec.decode_module_v2`) in `Magnetite.Extracted.MagnetiteV2Core` directly to the
pure Lean 4 specification in `Magnetite.MiniIRv2.Codec`.

Composes with `Magnetite.Proofs.V2CodecRoundTrip` to establish end-to-end round-trip preservation
and fail-closed version / `feature_flags` rejection directly on the extracted Rust implementation.
-/

namespace Magnetite.Proofs.V2CodecRefinement

open Aeneas Aeneas.Std Result ControlFlow
open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.Codec
open Magnetite.Proofs.V2EvalRefinement
open Magnetite.Proofs.V2CodecRoundTrip

/-! ## 1. Scalar, Bit-Operation & Vec Helpers -/

private theorem u32ToUInt32_complement (x : Std.U32) :
    u32ToUInt32 (~~~ x) = ~~~ (u32ToUInt32 x) :=
  u32ToUInt32_of_bv _ _ (by simp [u32ToUInt32, UScalar.bv_not])

private theorem u32_cast_u8_eq (x : Std.U32) :
    u8ToUInt8 (UScalar.cast .U8 x) = (u32ToUInt32 x).toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq
  show (UScalar.cast .U8 x).bv = x.bv.setWidth 8
  exact UScalar.cast_bv_eq .U8 x

private theorem u8_cast_u32_eq (x : Std.U8) :
    u32ToUInt32 (UScalar.cast .U32 x) = (u8ToUInt8 x).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  show (UScalar.cast .U32 x).bv = x.bv.setWidth 32
  exact UScalar.cast_bv_eq .U32 x

private theorem usize_cast_u32_eq (x : Std.Usize) :
    u32ToUInt32 (UScalar.cast .U32 x) = UInt32.ofNat x.val := by
  apply UInt32.eq_of_toBitVec_eq
  show (UScalar.cast .U32 x).bv = BitVec.ofNat 32 x.val
  rw [UScalar.cast_bv_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  simp

private theorem u32_shr_i32_eq {a res : Std.U32} {sh : Std.I32} (h : a >>> sh = ok res)
    (hnonneg : 0 ≤ sh.val) (hlt : sh.val.toNat < 32) :
    u32ToUInt32 res = u32ToUInt32 a >>> UInt32.ofNat sh.val.toNat := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar] at h
  split at h
  · simp only [UScalar.shiftRight] at h
    split at h
    · simp only [ok.injEq] at h; subst h
      apply UInt32.eq_of_toBitVec_eq
      simp only [u32ToUInt32, UInt32.toBitVec_shiftRight]
      change a.bv.ushiftRight sh.val.toNat =
        a.bv >>> ((BitVec.ofNat 32 sh.val.toNat).toNat % 32)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh.val.toNat < 2 ^ 32),
          Nat.mod_eq_of_lt hlt]
      rfl
    · simp at h
  · exfalso; omega

private theorem u32_shl_i32_eq {a res : Std.U32} {sh : Std.I32} (h : a <<< sh = ok res)
    (hnonneg : 0 ≤ sh.val) (hlt : sh.val.toNat < 32) :
    u32ToUInt32 res = u32ToUInt32 a <<< UInt32.ofNat sh.val.toNat := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar] at h
  split at h
  · simp only [UScalar.shiftLeft] at h
    split at h
    · simp only [ok.injEq] at h; subst h
      apply UInt32.eq_of_toBitVec_eq
      simp only [u32ToUInt32, UInt32.toBitVec_shiftLeft]
      change a.bv.shiftLeft sh.val.toNat =
        a.bv <<< ((BitVec.ofNat 32 sh.val.toNat).toNat % 32)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh.val.toNat < 2 ^ 32),
          Nat.mod_eq_of_lt hlt]
      rfl
    · simp at h
  · exfalso; omega

private theorem u64_shr_i32_eq {a res : Std.U64} {sh : Std.I32} (h : a >>> sh = ok res)
    (hnonneg : 0 ≤ sh.val) (hlt : sh.val.toNat < 64) :
    u64ToUInt64 res = u64ToUInt64 a >>> UInt64.ofNat sh.val.toNat := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar] at h
  split at h
  · simp only [UScalar.shiftRight] at h
    split at h
    · simp only [ok.injEq] at h; subst h
      apply UInt64.eq_of_toBitVec_eq
      simp only [u64ToUInt64, UInt64.toBitVec_shiftRight]
      change a.bv.ushiftRight sh.val.toNat =
        a.bv >>> ((BitVec.ofNat 64 sh.val.toNat).toNat % 64)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh.val.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt hlt]
      rfl
    · simp at h
  · exfalso; omega

private theorem u64_shl_i32_eq {a res : Std.U64} {sh : Std.I32} (h : a <<< sh = ok res)
    (hnonneg : 0 ≤ sh.val) (hlt : sh.val.toNat < 64) :
    u64ToUInt64 res = u64ToUInt64 a <<< UInt64.ofNat sh.val.toNat := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar] at h
  split at h
  · simp only [UScalar.shiftLeft] at h
    split at h
    · simp only [ok.injEq] at h; subst h
      apply UInt64.eq_of_toBitVec_eq
      simp only [u64ToUInt64, UInt64.toBitVec_shiftLeft]
      change a.bv.shiftLeft sh.val.toNat =
        a.bv <<< ((BitVec.ofNat 64 sh.val.toNat).toNat % 64)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh.val.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt hlt]
      rfl
    · simp at h
  · exfalso; omega

private theorem bytesToList_getElem? (xs : List Std.U8) (i : Nat) :
    (bytesToList xs)[i]? = (xs[i]?).map u8ToUInt8 := by
  simp [bytesToList]

private theorem bytesToList_push {v v' : alloc.vec.Vec Std.U8} {b : Std.U8}
    (h : alloc.vec.Vec.push v b = ok v') :
    bytesToList v'.val = bytesToList v.val ++ [u8ToUInt8 b] := by
  rw [bytesToList, vec_push_ok h, List.map_append, List.map_cons, List.map_nil]
  rfl

private theorem usize_add_1_ok {i i1 : Std.Usize} (h : i + 1#usize = ok i1) :
    i1.val = i.val + 1 := by
  have ha := uscalar_add_ok h
  have h1 : (1#usize).val = 1 := rfl
  omega

private theorem usize_add_2_ok {i i1 : Std.Usize} (h : i + 2#usize = ok i1) :
    i1.val = i.val + 2 := by
  have ha := uscalar_add_ok h
  have h2 : (2#usize).val = 2 := rfl
  omega

private theorem usize_add_3_ok {i i1 : Std.Usize} (h : i + 3#usize = ok i1) :
    i1.val = i.val + 3 := by
  have ha := uscalar_add_ok h
  have h3 : (3#usize).val = 3 := rfl
  omega

private theorem usize_add_4_ok {i i1 : Std.Usize} (h : i + 4#usize = ok i1) :
    i1.val = i.val + 4 := by
  have ha := uscalar_add_ok h
  have h4 : (4#usize).val = 4 := rfl
  omega

private theorem u32_sub_1_ok {r r1 : Std.U32} (h : r - 1#u32 = ok r1) :
    1 ≤ r.val ∧ r1.val = r.val - 1 := by
  have ⟨hle, hs⟩ := uscalar_sub_ok h
  have h1 : (1#u32).val = 1 := rfl
  omega

private theorem u32ToUInt32_eq_ofNat_val (x : Std.U32) :
    u32ToUInt32 x = UInt32.ofNat x.val := by
  apply UInt32.eq_of_toBitVec_eq
  show x.bv = BitVec.ofNat 32 x.bv.toNat
  simp

private theorem vec_new_val {α : Type} : (alloc.vec.Vec.new α).val = [] := rfl

private theorem vec_deref_val {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

private theorem magic_len_val :
    magnetite_ir_v2.codec.MINI_IR_V2_MAGIC_LEN.val = 19 := by
  unfold magnetite_ir_v2.codec.MINI_IR_V2_MAGIC_LEN; rfl

private theorem u8_eq_of_val_eq {a b : Std.U8} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h

private theorem u32_eq_of_val_eq {a b : Std.U32} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h

/-! ## 2. Enum Tag Encoders & Decoders -/

private theorem encode_int_ty_spec (ty : magnetite_ir_v2.IntTy) {b : Std.U8}
    (h : magnetite_ir_v2.codec.encode_int_ty ty = ok b) :
    u8ToUInt8 b = encodeIntTy (liftIntTy ty) := by
  cases ty <;> simp [magnetite_ir_v2.codec.encode_int_ty] at h <;> subst h <;> rfl

private theorem decode_int_ty_spec (tag : Std.U8) {res : Option magnetite_ir_v2.IntTy}
    (h : magnetite_ir_v2.codec.decode_int_ty tag = ok res) :
    res.map liftIntTy = decodeIntTy (u8ToUInt8 tag) := by
  unfold magnetite_ir_v2.codec.decode_int_ty at h
  unfold decodeIntTy
  rw [u8ToUInt8_toNat]
  split at h <;> simp only [ok.injEq] at h <;> subst h
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i h0 h1 h2 h3 h4 h5 h6 h7
    match hv : tag.val with
    | 0 => exact absurd (u8_eq_of_val_eq hv) h0
    | 1 => exact absurd (u8_eq_of_val_eq hv) h1
    | 2 => exact absurd (u8_eq_of_val_eq hv) h2
    | 3 => exact absurd (u8_eq_of_val_eq hv) h3
    | 4 => exact absurd (u8_eq_of_val_eq hv) h4
    | 5 => exact absurd (u8_eq_of_val_eq hv) h5
    | 6 => exact absurd (u8_eq_of_val_eq hv) h6
    | 7 => exact absurd (u8_eq_of_val_eq hv) h7
    | _ + 8 => rfl

private theorem encode_binop_v2_spec (op : magnetite_ir_v2.BinOpV2) {b : Std.U8}
    (h : magnetite_ir_v2.codec.encode_binop_v2 op = ok b) :
    u8ToUInt8 b = encodeBinOpV2 (liftBinOpV2 op) := by
  cases op <;> simp [magnetite_ir_v2.codec.encode_binop_v2] at h <;> subst h <;> rfl

private theorem decode_binop_v2_spec (tag : Std.U8) {res : Option magnetite_ir_v2.BinOpV2}
    (h : magnetite_ir_v2.codec.decode_binop_v2 tag = ok res) :
    res.map liftBinOpV2 = decodeBinOpV2 (u8ToUInt8 tag) := by
  unfold magnetite_ir_v2.codec.decode_binop_v2 at h
  unfold decodeBinOpV2
  rw [u8ToUInt8_toNat]
  split at h <;> simp only [ok.injEq] at h <;> subst h
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    match hv : tag.val with
    | 0 => exact absurd (u8_eq_of_val_eq hv) h0
    | 1 => exact absurd (u8_eq_of_val_eq hv) h1
    | 2 => exact absurd (u8_eq_of_val_eq hv) h2
    | 3 => exact absurd (u8_eq_of_val_eq hv) h3
    | 4 => exact absurd (u8_eq_of_val_eq hv) h4
    | 5 => exact absurd (u8_eq_of_val_eq hv) h5
    | 6 => exact absurd (u8_eq_of_val_eq hv) h6
    | 7 => exact absurd (u8_eq_of_val_eq hv) h7
    | 8 => exact absurd (u8_eq_of_val_eq hv) h8
    | 9 => exact absurd (u8_eq_of_val_eq hv) h9
    | 10 => exact absurd (u8_eq_of_val_eq hv) h10
    | 11 => exact absurd (u8_eq_of_val_eq hv) h11
    | 12 => exact absurd (u8_eq_of_val_eq hv) h12
    | 13 => exact absurd (u8_eq_of_val_eq hv) h13
    | 14 => exact absurd (u8_eq_of_val_eq hv) h14
    | 15 => exact absurd (u8_eq_of_val_eq hv) h15
    | 16 => exact absurd (u8_eq_of_val_eq hv) h16
    | 17 => exact absurd (u8_eq_of_val_eq hv) h17
    | _ + 18 => rfl

private theorem encode_cast_op_spec (op : magnetite_ir_v2.CastOp) {b : Std.U8}
    (h : magnetite_ir_v2.codec.encode_cast_op op = ok b) :
    u8ToUInt8 b = encodeCastOp (liftCastOp op) := by
  cases op <;> simp [magnetite_ir_v2.codec.encode_cast_op] at h <;> subst h <;> rfl

private theorem decode_cast_op_spec (tag : Std.U8) {res : Option magnetite_ir_v2.CastOp}
    (h : magnetite_ir_v2.codec.decode_cast_op tag = ok res) :
    res.map liftCastOp = decodeCastOp (u8ToUInt8 tag) := by
  unfold magnetite_ir_v2.codec.decode_cast_op at h
  unfold decodeCastOp
  rw [u8ToUInt8_toNat]
  split at h <;> simp only [ok.injEq] at h <;> subst h
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i h0 h1 h2 h3
    match hv : tag.val with
    | 0 => exact absurd (u8_eq_of_val_eq hv) h0
    | 1 => exact absurd (u8_eq_of_val_eq hv) h1
    | 2 => exact absurd (u8_eq_of_val_eq hv) h2
    | 3 => exact absurd (u8_eq_of_val_eq hv) h3
    | _ + 4 => rfl

private theorem encode_mem_width_spec (w : magnetite_ir_v2.MemWidth) {b : Std.U8}
    (h : magnetite_ir_v2.codec.encode_mem_width w = ok b) :
    u8ToUInt8 b = encodeMemWidth (liftMemWidth w) := by
  cases w <;> simp [magnetite_ir_v2.codec.encode_mem_width] at h <;> subst h <;> rfl

private theorem decode_mem_width_spec (tag : Std.U8) {res : Option magnetite_ir_v2.MemWidth}
    (h : magnetite_ir_v2.codec.decode_mem_width tag = ok res) :
    res.map liftMemWidth = decodeMemWidth (u8ToUInt8 tag) := by
  unfold magnetite_ir_v2.codec.decode_mem_width at h
  unfold decodeMemWidth
  rw [u8ToUInt8_toNat]
  split at h <;> simp only [ok.injEq] at h <;> subst h
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i h0 h1 h2 h3
    match hv : tag.val with
    | 0 => exact absurd (u8_eq_of_val_eq hv) h0
    | 1 => exact absurd (u8_eq_of_val_eq hv) h1
    | 2 => exact absurd (u8_eq_of_val_eq hv) h2
    | 3 => exact absurd (u8_eq_of_val_eq hv) h3
    | _ + 4 => rfl

/-! ## 3. Encoder Refinement (`encode_module_v2`) -/

private theorem write_magic_spec {out out' : alloc.vec.Vec Std.U8}
    (h : magnetite_ir_v2.codec.write_magic out = ok out') :
    bytesToList out'.val = bytesToList out.val ++ miniIrV2Magic := by
  unfold magnetite_ir_v2.codec.write_magic at h
  rcases ok_bind_elim h with ⟨o1, h1, h⟩; rcases ok_bind_elim h with ⟨o2, h2, h⟩
  rcases ok_bind_elim h with ⟨o3, h3, h⟩; rcases ok_bind_elim h with ⟨o4, h4, h⟩
  rcases ok_bind_elim h with ⟨o5, h5, h⟩; rcases ok_bind_elim h with ⟨o6, h6, h⟩
  rcases ok_bind_elim h with ⟨o7, h7, h⟩; rcases ok_bind_elim h with ⟨o8, h8, h⟩
  rcases ok_bind_elim h with ⟨o9, h9, h⟩; rcases ok_bind_elim h with ⟨o10, h10, h⟩
  rcases ok_bind_elim h with ⟨o11, h11, h⟩; rcases ok_bind_elim h with ⟨o12, h12, h⟩
  rcases ok_bind_elim h with ⟨o13, h13, h⟩; rcases ok_bind_elim h with ⟨o14, h14, h⟩
  rcases ok_bind_elim h with ⟨o15, h15, h⟩; rcases ok_bind_elim h with ⟨o16, h16, h⟩
  rcases ok_bind_elim h with ⟨o17, h17, h⟩; rcases ok_bind_elim h with ⟨o18, h18, h19⟩
  rw [bytesToList_push h19, bytesToList_push h18, bytesToList_push h17, bytesToList_push h16,
      bytesToList_push h15, bytesToList_push h14, bytesToList_push h13, bytesToList_push h12,
      bytesToList_push h11, bytesToList_push h10, bytesToList_push h9, bytesToList_push h8,
      bytesToList_push h7, bytesToList_push h6, bytesToList_push h5, bytesToList_push h4,
      bytesToList_push h3, bytesToList_push h2, bytesToList_push h1]
  simp only [miniIrV2Magic, List.append_assoc, List.cons_append, List.nil_append]
  rfl

private theorem write_u32_le_spec {out out' : alloc.vec.Vec Std.U8} {v : Std.U32}
    (h : magnetite_ir_v2.codec.write_u32_le out v = ok out') :
    bytesToList out'.val = bytesToList out.val ++ encodeU32LE (u32ToUInt32 v) := by
  unfold magnetite_ir_v2.codec.write_u32_le at h
  simp only [ok_lift_bind] at h
  rcases ok_bind_elim h with ⟨o1, h1, h⟩
  rcases ok_bind_elim h with ⟨s1, hs1, h⟩; simp only [ok_lift_bind] at h
  rcases ok_bind_elim h with ⟨o2, h2, h⟩
  rcases ok_bind_elim h with ⟨s2, hs2, h⟩; simp only [ok_lift_bind] at h
  rcases ok_bind_elim h with ⟨o3, h3, h⟩
  rcases ok_bind_elim h with ⟨s3, hs3, h⟩; simp only [ok_lift_bind] at h
  have hs1' := u32_shr_i32_eq hs1 (by decide) (by decide)
  have hs2' := u32_shr_i32_eq hs2 (by decide) (by decide)
  have hs3' := u32_shr_i32_eq hs3 (by decide) (by decide)
  rw [bytesToList_push h, bytesToList_push h3, bytesToList_push h2, bytesToList_push h1]
  simp only [encodeU32LE, List.append_assoc, List.cons_append, List.nil_append,
    u32_cast_u8_eq, u32ToUInt32_and, hs1', hs2', hs3']
  rfl

private theorem write_u32_le_nat_spec {out out' : alloc.vec.Vec Std.U8} {v : Std.U32}
    (h : magnetite_ir_v2.codec.write_u32_le out v = ok out') :
    bytesToList out'.val = bytesToList out.val ++ encodeNat32LE v.val := by
  rw [write_u32_le_spec h, u32ToUInt32_eq_ofNat_val]; rfl

private theorem write_u64_le_spec {out out' : alloc.vec.Vec Std.U8} {v : Std.U64}
    (h : magnetite_ir_v2.codec.write_u64_le out v = ok out') :
    bytesToList out'.val = bytesToList out.val ++ encodeU64LE (u64ToUInt64 v) := by
  unfold magnetite_ir_v2.codec.write_u64_le at h
  simp only [ok_lift_bind] at h
  rcases ok_bind_elim h with ⟨hi64, hhi, h⟩
  simp only [ok_lift_bind] at h
  rcases ok_bind_elim h with ⟨o1, ho1, ho2⟩
  have h1 := write_u32_le_spec ho1
  have h2 := write_u32_le_spec ho2
  have hhi' := u64_shr_i32_eq hhi (by decide) (by decide)
  rw [h2, h1, List.append_assoc]
  congr 1
  simp only [encodeU64LE, u64_cast_u32_eq, u64ToUInt64_and, hhi']
  rfl

private theorem write_bytes_at_spec :
    ∀ (k : Nat) (out out' : alloc.vec.Vec Std.U8) (src : Slice Std.U8) (i : Std.Usize),
      src.val.length - i.val = k →
      magnetite_ir_v2.codec.write_bytes_at out src i = ok out' →
      bytesToList out'.val = bytesToList out.val ++ bytesToList (src.val.drop i.val)
  | 0, out, out', src, i, hk, h => by
      unfold magnetite_ir_v2.codec.write_bytes_at magnetite_ir_v2.codec.write_bytes_at_loop at h
      rw [loop] at h
      unfold magnetite_ir_v2.codec.write_bytes_at_loop.body at h
      have hnot : ¬ (i < Slice.len src) := by
        change ¬ (i.val < src.val.length); omega
      simp only [hnot, ↓reduceIte, bind_ok, ok.injEq] at h
      subst h
      have hd : src.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [hd, bytesToList]
  | k + 1, out, out', src, i, hk, h => by
      unfold magnetite_ir_v2.codec.write_bytes_at magnetite_ir_v2.codec.write_bytes_at_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.codec.write_bytes_at_loop.body at hcf
      have hlt : i < Slice.len src := by
        change i.val < src.val.length; omega
      simp only [hlt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨b, hb, hcf⟩
      rcases ok_bind_elim hcf with ⟨o1, ho1, hcf⟩
      rcases ok_bind_elim hcf with ⟨i1, hi1, hcf⟩
      simp only [ok.injEq] at hcf; subst hcf
      dsimp only at hloop
      have ⟨hlt', hget⟩ := slice_index_ok hb
      have hp := bytesToList_push ho1
      have hadd := usize_add_1_ok hi1
      have hih := write_bytes_at_spec k o1 out' src i1 (by omega) hloop
      have hdrop : src.val.drop i.val = b :: src.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt']
        have : src.val[i.val] = b := by
          have := List.getElem?_eq_getElem hlt'
          rw [hget] at this; exact Option.some.inj this.symm
        rw [this]
      rw [hih, hp, hadd, List.append_assoc, hdrop]
      rfl

private theorem write_u32_slice_at_spec :
    ∀ (k : Nat) (out out' : alloc.vec.Vec Std.U8) (src : Slice Std.U32) (i : Std.Usize),
      src.val.length - i.val = k →
      magnetite_ir_v2.codec.write_u32_slice_at out src i = ok out' →
      bytesToList out'.val =
        bytesToList out.val ++ encodeNat32List (u32sToNatList (src.val.drop i.val))
  | 0, out, out', src, i, hk, h => by
      unfold magnetite_ir_v2.codec.write_u32_slice_at magnetite_ir_v2.codec.write_u32_slice_at_loop at h
      rw [loop] at h
      unfold magnetite_ir_v2.codec.write_u32_slice_at_loop.body at h
      have hnot : ¬ (i < Slice.len src) := by
        change ¬ (i.val < src.val.length); omega
      simp only [hnot, ↓reduceIte, bind_ok, ok.injEq] at h
      subst h
      have hd : src.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [hd, u32sToNatList, encodeNat32List]
  | k + 1, out, out', src, i, hk, h => by
      unfold magnetite_ir_v2.codec.write_u32_slice_at magnetite_ir_v2.codec.write_u32_slice_at_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.codec.write_u32_slice_at_loop.body at hcf
      have hlt : i < Slice.len src := by
        change i.val < src.val.length; omega
      simp only [hlt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨v, hv, hcf⟩
      rcases ok_bind_elim hcf with ⟨o1, ho1, hcf⟩
      rcases ok_bind_elim hcf with ⟨i1, hi1, hcf⟩
      simp only [ok.injEq] at hcf; subst hcf
      dsimp only at hloop
      have ⟨hlt', hget⟩ := slice_index_ok hv
      have hw := write_u32_le_nat_spec ho1
      have hadd := usize_add_1_ok hi1
      have hih := write_u32_slice_at_spec k o1 out' src i1 (by omega) hloop
      have hdrop : src.val.drop i.val = v :: src.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt']
        have : src.val[i.val] = v := by
          have := List.getElem?_eq_getElem hlt'
          rw [hget] at this; exact Option.some.inj this.symm
        rw [this]
      rw [hih, hw, hadd, List.append_assoc, hdrop]
      rfl

private theorem write_int_ty_slice_at_spec :
    ∀ (k : Nat) (out out' : alloc.vec.Vec Std.U8) (src : Slice magnetite_ir_v2.IntTy) (i : Std.Usize),
      src.val.length - i.val = k →
      magnetite_ir_v2.codec.write_int_ty_slice_at out src i = ok out' →
      bytesToList out'.val =
        bytesToList out.val ++ encodeIntTyList ((src.val.drop i.val).map liftIntTy)
  | 0, out, out', src, i, hk, h => by
      unfold magnetite_ir_v2.codec.write_int_ty_slice_at magnetite_ir_v2.codec.write_int_ty_slice_at_loop at h
      rw [loop] at h
      unfold magnetite_ir_v2.codec.write_int_ty_slice_at_loop.body at h
      have hnot : ¬ (i < Slice.len src) := by
        change ¬ (i.val < src.val.length); omega
      simp only [hnot, ↓reduceIte, bind_ok, ok.injEq] at h
      subst h
      have hd : src.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [hd, encodeIntTyList]
  | k + 1, out, out', src, i, hk, h => by
      unfold magnetite_ir_v2.codec.write_int_ty_slice_at magnetite_ir_v2.codec.write_int_ty_slice_at_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.codec.write_int_ty_slice_at_loop.body at hcf
      have hlt : i < Slice.len src := by
        change i.val < src.val.length; omega
      simp only [hlt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨it, hit, hcf⟩
      rcases ok_bind_elim hcf with ⟨tb, htb, hcf⟩
      rcases ok_bind_elim hcf with ⟨o1, ho1, hcf⟩
      rcases ok_bind_elim hcf with ⟨i1, hi1, hcf⟩
      simp only [ok.injEq] at hcf; subst hcf
      dsimp only at hloop
      have ⟨hlt', hget⟩ := slice_index_ok hit
      have henc := encode_int_ty_spec it htb
      have hp := bytesToList_push ho1
      have hadd := usize_add_1_ok hi1
      have hih := write_int_ty_slice_at_spec k o1 out' src i1 (by omega) hloop
      have hdrop : src.val.drop i.val = it :: src.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt']
        have : src.val[i.val] = it := by
          have := List.getElem?_eq_getElem hlt'
          rw [hget] at this; exact Option.some.inj this.symm
        rw [this]
      rw [hih, hp, henc, hadd, List.append_assoc, hdrop]
      rfl

private theorem write_instr_v2_spec {out out' : alloc.vec.Vec Std.U8} {ins : magnetite_ir_v2.InstrV2}
    (h : magnetite_ir_v2.codec.write_instr_v2 out ins = ok out') :
    bytesToList out'.val = bytesToList out.val ++ encodeInstrV2 (liftInstrV2 ins) := by
  cases ins with
  | Const dst ty val =>
      unfold magnetite_ir_v2.codec.write_instr_v2 at h
      rcases ok_bind_elim h with ⟨o1, h1, h⟩
      rcases ok_bind_elim h with ⟨o2, h2, h⟩
      rcases ok_bind_elim h with ⟨tb, htb, h⟩
      rcases ok_bind_elim h with ⟨o3, h3, h4⟩
      rw [write_u64_le_spec h4, bytesToList_push h3, encode_int_ty_spec ty htb,
          write_u32_le_nat_spec h2, bytesToList_push h1]
      simp only [liftInstrV2, encodeInstrV2, List.append_assoc]
      rfl
  | Copy dst src =>
      unfold magnetite_ir_v2.codec.write_instr_v2 at h
      rcases ok_bind_elim h with ⟨o1, h1, h⟩
      rcases ok_bind_elim h with ⟨o2, h2, h3⟩
      rw [write_u32_le_nat_spec h3, write_u32_le_nat_spec h2, bytesToList_push h1]
      simp only [liftInstrV2, encodeInstrV2, List.append_assoc]
      rfl
  | Binary dst op op_ty lhs rhs =>
      unfold magnetite_ir_v2.codec.write_instr_v2 at h
      rcases ok_bind_elim h with ⟨o1, h1, h⟩
      rcases ok_bind_elim h with ⟨o2, h2, h⟩
      rcases ok_bind_elim h with ⟨ob, hob, h⟩
      rcases ok_bind_elim h with ⟨o3, h3, h⟩
      rcases ok_bind_elim h with ⟨tb, htb, h⟩
      rcases ok_bind_elim h with ⟨o4, h4, h⟩
      rcases ok_bind_elim h with ⟨o5, h5, h6⟩
      rw [write_u32_le_nat_spec h6, write_u32_le_nat_spec h5, bytesToList_push h4,
          encode_int_ty_spec op_ty htb, bytesToList_push h3, encode_binop_v2_spec op hob,
          write_u32_le_nat_spec h2, bytesToList_push h1]
      simp only [liftInstrV2, encodeInstrV2, List.append_assoc, List.cons_append, List.nil_append]
      rfl
  | Cast dst op src_ty dst_ty src =>
      unfold magnetite_ir_v2.codec.write_instr_v2 at h
      rcases ok_bind_elim h with ⟨o1, h1, h⟩
      rcases ok_bind_elim h with ⟨o2, h2, h⟩
      rcases ok_bind_elim h with ⟨ob, hob, h⟩
      rcases ok_bind_elim h with ⟨o3, h3, h⟩
      rcases ok_bind_elim h with ⟨tb1, htb1, h⟩
      rcases ok_bind_elim h with ⟨o4, h4, h⟩
      rcases ok_bind_elim h with ⟨tb2, htb2, h⟩
      rcases ok_bind_elim h with ⟨o5, h5, h6⟩
      rw [write_u32_le_nat_spec h6, bytesToList_push h5, encode_int_ty_spec dst_ty htb2,
          bytesToList_push h4, encode_int_ty_spec src_ty htb1, bytesToList_push h3,
          encode_cast_op_spec op hob, write_u32_le_nat_spec h2, bytesToList_push h1]
      simp only [liftInstrV2, encodeInstrV2, List.append_assoc, List.cons_append, List.nil_append]
      rfl
  | Load dst width signed dst_ty addr =>
      unfold magnetite_ir_v2.codec.write_instr_v2 at h
      rcases ok_bind_elim h with ⟨o1, h1, h⟩
      rcases ok_bind_elim h with ⟨o2, h2, h⟩
      rcases ok_bind_elim h with ⟨wb, hwb, h⟩
      rcases ok_bind_elim h with ⟨o3, h3, h⟩
      cases signed
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨o4, h4, h⟩
        rcases ok_bind_elim h with ⟨tb, htb, h⟩
        rcases ok_bind_elim h with ⟨o5, h5, h6⟩
        rw [write_u32_le_nat_spec h6, bytesToList_push h5, encode_int_ty_spec dst_ty htb,
            bytesToList_push h4, bytesToList_push h3, encode_mem_width_spec width hwb,
            write_u32_le_nat_spec h2, bytesToList_push h1]
        simp only [liftInstrV2, encodeInstrV2, Bool.false_eq_true, ↓reduceIte,
          List.append_assoc, List.cons_append, List.nil_append]
        rfl
      · simp only [↓reduceIte] at h
        rcases ok_bind_elim h with ⟨o4, h4, h⟩
        rcases ok_bind_elim h with ⟨tb, htb, h⟩
        rcases ok_bind_elim h with ⟨o5, h5, h6⟩
        rw [write_u32_le_nat_spec h6, bytesToList_push h5, encode_int_ty_spec dst_ty htb,
            bytesToList_push h4, bytesToList_push h3, encode_mem_width_spec width hwb,
            write_u32_le_nat_spec h2, bytesToList_push h1]
        simp only [liftInstrV2, encodeInstrV2, ↓reduceIte,
          List.append_assoc, List.cons_append, List.nil_append]
        rfl
  | Store width addr val =>
      unfold magnetite_ir_v2.codec.write_instr_v2 at h
      rcases ok_bind_elim h with ⟨o1, h1, h⟩
      rcases ok_bind_elim h with ⟨wb, hwb, h⟩
      rcases ok_bind_elim h with ⟨o2, h2, h⟩
      rcases ok_bind_elim h with ⟨o3, h3, h4⟩
      rw [write_u32_le_nat_spec h4, write_u32_le_nat_spec h3, bytesToList_push h2,
          encode_mem_width_spec width hwb, bytesToList_push h1]
      simp only [liftInstrV2, encodeInstrV2, List.append_assoc, List.cons_append, List.nil_append]
      rfl
  | Call dst callee args =>
      unfold magnetite_ir_v2.codec.write_instr_v2 at h
      rcases ok_bind_elim h with ⟨o1, h1, h⟩
      rcases ok_bind_elim h with ⟨o2, h2, h⟩
      rcases ok_bind_elim h with ⟨o3, h3, h⟩
      simp only [ok_lift_bind] at h
      rcases ok_bind_elim h with ⟨o4, h4, h5⟩
      have ho5 := write_u32_slice_at_spec args.val.length o4 out' (alloc.vec.Vec.deref args) 0#usize
        (by simp [vec_deref_val]) h5
      rw [ho5, write_u32_le_spec h4, write_u32_le_nat_spec h3, write_u32_le_nat_spec h2,
          bytesToList_push h1, usize_cast_u32_eq]
      simp only [liftInstrV2, encodeInstrV2, encodeNat32LE, u32sToNatList, vec_deref_val,
        alloc.vec.Vec.len, List.length_map, List.append_assoc]
      rfl

private theorem write_instrs_at_spec :
    ∀ (k : Nat) (out out' : alloc.vec.Vec Std.U8) (src : Slice magnetite_ir_v2.InstrV2) (i : Std.Usize),
      src.val.length - i.val = k →
      magnetite_ir_v2.codec.write_instrs_at out src i = ok out' →
      bytesToList out'.val =
        bytesToList out.val ++ encodeInstrList ((src.val.drop i.val).map liftInstrV2)
  | 0, out, out', src, i, hk, h => by
      unfold magnetite_ir_v2.codec.write_instrs_at magnetite_ir_v2.codec.write_instrs_at_loop at h
      rw [loop] at h
      unfold magnetite_ir_v2.codec.write_instrs_at_loop.body at h
      have hnot : ¬ (i < Slice.len src) := by
        change ¬ (i.val < src.val.length); omega
      simp only [hnot, ↓reduceIte, bind_ok, ok.injEq] at h
      subst h
      have hd : src.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [hd, encodeInstrList]
  | k + 1, out, out', src, i, hk, h => by
      unfold magnetite_ir_v2.codec.write_instrs_at magnetite_ir_v2.codec.write_instrs_at_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.codec.write_instrs_at_loop.body at hcf
      have hlt : i < Slice.len src := by
        change i.val < src.val.length; omega
      simp only [hlt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨iv, hiv, hcf⟩
      rcases ok_bind_elim hcf with ⟨o1, ho1, hcf⟩
      rcases ok_bind_elim hcf with ⟨i1, hi1, hcf⟩
      simp only [ok.injEq] at hcf; subst hcf
      dsimp only at hloop
      have ⟨hlt', hget⟩ := slice_index_ok hiv
      have hw := write_instr_v2_spec ho1
      have hadd := usize_add_1_ok hi1
      have hih := write_instrs_at_spec k o1 out' src i1 (by omega) hloop
      have hdrop : src.val.drop i.val = iv :: src.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt']
        have : src.val[i.val] = iv := by
          have := List.getElem?_eq_getElem hlt'
          rw [hget] at this; exact Option.some.inj this.symm
        rw [this]
      rw [hih, hw, hadd, List.append_assoc, hdrop]
      rfl

private theorem write_term_v2_spec {out out' : alloc.vec.Vec Std.U8} {term : magnetite_ir_v2.TermV2}
    (h : magnetite_ir_v2.codec.write_term_v2 out term = ok out') :
    bytesToList out'.val = bytesToList out.val ++ encodeTermV2 (liftTermV2 term) := by
  cases term with
  | Jump target args =>
      unfold magnetite_ir_v2.codec.write_term_v2 at h
      rcases ok_bind_elim h with ⟨o1, h1, h⟩
      rcases ok_bind_elim h with ⟨o2, h2, h⟩
      simp only [ok_lift_bind] at h
      rcases ok_bind_elim h with ⟨o3, h3, h4⟩
      have ho4 := write_u32_slice_at_spec args.val.length o3 out' (alloc.vec.Vec.deref args) 0#usize
        (by simp [vec_deref_val]) h4
      rw [ho4, write_u32_le_spec h3, write_u32_le_nat_spec h2, bytesToList_push h1, usize_cast_u32_eq]
      simp only [liftTermV2, encodeTermV2, encodeNat32LE, u32sToNatList, vec_deref_val,
        alloc.vec.Vec.len, List.length_map, List.append_assoc]
      rfl
  | BrIf cond tt ta et ea =>
      unfold magnetite_ir_v2.codec.write_term_v2 at h
      rcases ok_bind_elim h with ⟨o1, h1, h⟩
      rcases ok_bind_elim h with ⟨o2, h2, h⟩
      rcases ok_bind_elim h with ⟨o3, h3, h⟩
      simp only [ok_lift_bind] at h
      rcases ok_bind_elim h with ⟨o4, h4, h⟩
      rcases ok_bind_elim h with ⟨o5, h5, h⟩
      rcases ok_bind_elim h with ⟨o6, h6, h⟩
      simp only [ok_lift_bind] at h
      rcases ok_bind_elim h with ⟨o7, h7, h8⟩
      have ho5 := write_u32_slice_at_spec ta.val.length o4 o5 (alloc.vec.Vec.deref ta) 0#usize
        (by simp [vec_deref_val]) h5
      have ho8 := write_u32_slice_at_spec ea.val.length o7 out' (alloc.vec.Vec.deref ea) 0#usize
        (by simp [vec_deref_val]) h8
      rw [ho8, write_u32_le_spec h7, write_u32_le_nat_spec h6, ho5, write_u32_le_spec h4,
          write_u32_le_nat_spec h3, write_u32_le_nat_spec h2, bytesToList_push h1,
          usize_cast_u32_eq, usize_cast_u32_eq]
      simp only [liftTermV2, encodeTermV2, encodeNat32LE, u32sToNatList, vec_deref_val,
        alloc.vec.Vec.len, List.length_map, List.append_assoc]
      rfl
  | Return val =>
      unfold magnetite_ir_v2.codec.write_term_v2 at h
      rcases ok_bind_elim h with ⟨o1, h1, h2⟩
      rw [write_u32_le_nat_spec h2, bytesToList_push h1]
      simp only [liftTermV2, encodeTermV2, List.append_assoc]
      rfl
  | Trap =>
      unfold magnetite_ir_v2.codec.write_term_v2 at h
      rw [bytesToList_push h]
      simp only [liftTermV2, encodeTermV2]
      rfl

private theorem write_block_v2_spec {out out' : alloc.vec.Vec Std.U8} {b : magnetite_ir_v2.BlockV2}
    (h : magnetite_ir_v2.codec.write_block_v2 out b = ok out') :
    bytesToList out'.val = bytesToList out.val ++ encodeBlockV2 (liftBlockV2 b) := by
  unfold magnetite_ir_v2.codec.write_block_v2 at h
  simp only [ok_lift_bind] at h
  rcases ok_bind_elim h with ⟨o1, h1, h⟩
  rcases ok_bind_elim h with ⟨o2, h2, h⟩
  simp only [ok_lift_bind] at h
  rcases ok_bind_elim h with ⟨o3, h3, h⟩
  rcases ok_bind_elim h with ⟨o4, h4, h5⟩
  have ho2 := write_u32_slice_at_spec b.params.val.length o1 o2 (alloc.vec.Vec.deref b.params) 0#usize
    (by simp [vec_deref_val]) h2
  have ho4 := write_instrs_at_spec b.instrs.val.length o3 o4 (alloc.vec.Vec.deref b.instrs) 0#usize
    (by simp [vec_deref_val]) h4
  rw [write_term_v2_spec h5, ho4, write_u32_le_spec h3, ho2, write_u32_le_spec h1,
      usize_cast_u32_eq, usize_cast_u32_eq]
  simp [liftBlockV2, encodeBlockV2, encodeNat32LE, u32sToNatList, vec_deref_val,
    alloc.vec.Vec.len, List.append_assoc]

private theorem write_blocks_at_spec :
    ∀ (k : Nat) (out out' : alloc.vec.Vec Std.U8) (src : Slice magnetite_ir_v2.BlockV2) (i : Std.Usize),
      src.val.length - i.val = k →
      magnetite_ir_v2.codec.write_blocks_at out src i = ok out' →
      bytesToList out'.val =
        bytesToList out.val ++ encodeBlockList ((src.val.drop i.val).map liftBlockV2)
  | 0, out, out', src, i, hk, h => by
      unfold magnetite_ir_v2.codec.write_blocks_at magnetite_ir_v2.codec.write_blocks_at_loop at h
      rw [loop] at h
      unfold magnetite_ir_v2.codec.write_blocks_at_loop.body at h
      have hnot : ¬ (i < Slice.len src) := by
        change ¬ (i.val < src.val.length); omega
      simp only [hnot, ↓reduceIte, bind_ok, ok.injEq] at h
      subst h
      have hd : src.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [hd, encodeBlockList]
  | k + 1, out, out', src, i, hk, h => by
      unfold magnetite_ir_v2.codec.write_blocks_at magnetite_ir_v2.codec.write_blocks_at_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.codec.write_blocks_at_loop.body at hcf
      have hlt : i < Slice.len src := by
        change i.val < src.val.length; omega
      simp only [hlt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨bv, hbv, hcf⟩
      rcases ok_bind_elim hcf with ⟨o1, ho1, hcf⟩
      rcases ok_bind_elim hcf with ⟨i1, hi1, hcf⟩
      simp only [ok.injEq] at hcf; subst hcf
      dsimp only at hloop
      have ⟨hlt', hget⟩ := slice_index_ok hbv
      have hw := write_block_v2_spec ho1
      have hadd := usize_add_1_ok hi1
      have hih := write_blocks_at_spec k o1 out' src i1 (by omega) hloop
      have hdrop : src.val.drop i.val = bv :: src.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt']
        have : src.val[i.val] = bv := by
          have := List.getElem?_eq_getElem hlt'
          rw [hget] at this; exact Option.some.inj this.symm
        rw [this]
      rw [hih, hw, hadd, List.append_assoc, hdrop]
      rfl

private theorem write_function_v2_spec {out out' : alloc.vec.Vec Std.U8} {f : magnetite_ir_v2.FunctionV2}
    (h : magnetite_ir_v2.codec.write_function_v2 out f = ok out') :
    bytesToList out'.val = bytesToList out.val ++ encodeFunctionV2 (liftFunctionV2 f) := by
  unfold magnetite_ir_v2.codec.write_function_v2 at h
  simp only [ok_lift_bind] at h
  rcases ok_bind_elim h with ⟨o1, h1, h⟩
  rcases ok_bind_elim h with ⟨o2, h2, h⟩
  simp only [ok_lift_bind] at h
  rcases ok_bind_elim h with ⟨o3, h3, h⟩
  rcases ok_bind_elim h with ⟨o4, h4, h⟩
  rcases ok_bind_elim h with ⟨o5, h5, h⟩
  rcases ok_bind_elim h with ⟨rb, hrb, h⟩
  rcases ok_bind_elim h with ⟨o6, h6, h⟩
  simp only [ok_lift_bind] at h
  rcases ok_bind_elim h with ⟨o7, h7, h8⟩
  have ho2 := write_bytes_at_spec f.«name».val.length o1 o2 (alloc.vec.Vec.deref f.«name») 0#usize
    (by simp [vec_deref_val]) h2
  have ho4 := write_int_ty_slice_at_spec f.value_types.val.length o3 o4
    (alloc.vec.Vec.deref f.value_types) 0#usize (by simp [vec_deref_val]) h4
  have ho8 := write_blocks_at_spec f.blocks.val.length o7 out' (alloc.vec.Vec.deref f.blocks) 0#usize
    (by simp [vec_deref_val]) h8
  rw [ho8, write_u32_le_spec h7, bytesToList_push h6, encode_int_ty_spec f.ret_ty hrb,
      write_u32_le_nat_spec h5, ho4, write_u32_le_spec h3, ho2, write_u32_le_spec h1,
      usize_cast_u32_eq, usize_cast_u32_eq, usize_cast_u32_eq]
  simp [liftFunctionV2, encodeFunctionV2, encodeNat32LE, bytesToList, vec_deref_val,
    alloc.vec.Vec.len, List.append_assoc]

private theorem write_functions_at_spec :
    ∀ (k : Nat) (out out' : alloc.vec.Vec Std.U8) (src : Slice magnetite_ir_v2.FunctionV2) (i : Std.Usize),
      src.val.length - i.val = k →
      magnetite_ir_v2.codec.write_functions_at out src i = ok out' →
      bytesToList out'.val =
        bytesToList out.val ++ encodeFunctionList ((src.val.drop i.val).map liftFunctionV2)
  | 0, out, out', src, i, hk, h => by
      unfold magnetite_ir_v2.codec.write_functions_at magnetite_ir_v2.codec.write_functions_at_loop at h
      rw [loop] at h
      unfold magnetite_ir_v2.codec.write_functions_at_loop.body at h
      have hnot : ¬ (i < Slice.len src) := by
        change ¬ (i.val < src.val.length); omega
      simp only [hnot, ↓reduceIte, bind_ok, ok.injEq] at h
      subst h
      have hd : src.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [hd, encodeFunctionList]
  | k + 1, out, out', src, i, hk, h => by
      unfold magnetite_ir_v2.codec.write_functions_at magnetite_ir_v2.codec.write_functions_at_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.codec.write_functions_at_loop.body at hcf
      have hlt : i < Slice.len src := by
        change i.val < src.val.length; omega
      simp only [hlt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨fv, hfv, hcf⟩
      rcases ok_bind_elim hcf with ⟨o1, ho1, hcf⟩
      rcases ok_bind_elim hcf with ⟨i1, hi1, hcf⟩
      simp only [ok.injEq] at hcf; subst hcf
      dsimp only at hloop
      have ⟨hlt', hget⟩ := slice_index_ok hfv
      have hw := write_function_v2_spec ho1
      have hadd := usize_add_1_ok hi1
      have hih := write_functions_at_spec k o1 out' src i1 (by omega) hloop
      have hdrop : src.val.drop i.val = fv :: src.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt']
        have : src.val[i.val] = fv := by
          have := List.getElem?_eq_getElem hlt'
          rw [hget] at this; exact Option.some.inj this.symm
        rw [this]
      rw [hih, hw, hadd, List.append_assoc, hdrop]
      rfl

/-- Refinement theorem for the extracted Rust MiniIR v2 binary encoder. -/
theorem encode_module_v2_refines (m : magnetite_ir_v2.ModuleV2)
    {out : alloc.vec.Vec Std.U8}
    (h : magnetite_ir_v2.codec.encode_module_v2 m = ok out) :
    bytesToList out.val = encodeModuleV2 (liftModuleV2 m) := by
  unfold magnetite_ir_v2.codec.encode_module_v2 at h
  rcases ok_bind_elim h with ⟨o0, h0, h⟩
  rcases ok_bind_elim h with ⟨o1, h1, h⟩
  rcases ok_bind_elim h with ⟨o2, h2, h⟩
  rcases ok_bind_elim h with ⟨o3, h3, h⟩
  rcases ok_bind_elim h with ⟨o4, h4, h⟩
  simp only [ok_lift_bind] at h
  rcases ok_bind_elim h with ⟨o5, h5, h6⟩
  have ho6 := write_functions_at_spec m.functions.val.length o5 out
    (alloc.vec.Vec.deref m.functions) 0#usize (by simp [vec_deref_val]) h6
  rw [ho6, write_u32_le_spec h5, write_u32_le_nat_spec h4, write_u32_le_nat_spec h3,
      write_u32_le_nat_spec h2, write_u32_le_nat_spec h1, write_magic_spec h0, usize_cast_u32_eq]
  simp [liftModuleV2, encodeModuleV2, encodeNat32LE, bytesToList,
    vec_deref_val, alloc.vec.Vec.len, List.append_assoc]

/-! ## 4. Decoder Refinement (`decode_module_v2`) -/

private theorem magic_byte_spec (i : Std.Usize) {b : Std.U8} (hlt : i.val < 19)
    (h : magnetite_ir_v2.codec.magic_byte i = ok b) :
    miniIrV2Magic[i.val]? = some (u8ToUInt8 b) := by
  unfold magnetite_ir_v2.codec.magic_byte at h
  match hv : i.val with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
      rw [hv] at h; simp only [ok.injEq] at h; subst h; rfl
  | _ + 19 => omega

private theorem list_beq_drop_cons {α : Type} [BEq α] {xs ys : List α} {k : Nat}
    {x y : α} (hx : xs[k]? = some x) (hy : ys[k]? = some y) :
    ((xs.drop k) == (ys.drop k)) = ((x == y) && ((xs.drop (k + 1)) == (ys.drop (k + 1)))) := by
  have hlt1 : k < xs.length := (List.getElem?_eq_some_iff.mp hx).1
  have hlt2 : k < ys.length := (List.getElem?_eq_some_iff.mp hy).1
  have h1 : xs[k] = x := by
    have := List.getElem?_eq_getElem hlt1; rw [hx] at this; exact Option.some.inj this.symm
  have h2 : ys[k] = y := by
    have := List.getElem?_eq_getElem hlt2; rw [hy] at this; exact Option.some.inj this.symm
  rw [List.drop_eq_getElem_cons hlt1, List.drop_eq_getElem_cons hlt2, h1, h2]
  rfl

private theorem check_magic_at_spec :
    ∀ (k : Nat) (bytes : Slice Std.U8) (i : Std.Usize) (b : Bool),
      19 ≤ bytes.val.length →
      19 - i.val = k →
      magnetite_ir_v2.codec.check_magic_at bytes i = ok b →
      b = (((bytesToList bytes.val).take 19).drop i.val == miniIrV2Magic.drop i.val)
  | 0, bytes, i, b, hlen, hk, h => by
      rw [magnetite_ir_v2.codec.check_magic_at] at h
      have hge : i ≥ magnetite_ir_v2.codec.MINI_IR_V2_MAGIC_LEN := by
        show magnetite_ir_v2.codec.MINI_IR_V2_MAGIC_LEN.val ≤ i.val
        rw [magic_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h
      subst h
      have h1 : ((bytesToList bytes.val).take 19).drop i.val = [] :=
        List.drop_eq_nil_iff.mpr (by simp [bytesToList]; omega)
      have h2 : miniIrV2Magic.drop i.val = [] :=
        List.drop_eq_nil_iff.mpr (by simp [miniIrV2Magic]; omega)
      rw [h1, h2]; rfl
  | k + 1, bytes, i, b, hlen, hk, h => by
      rw [magnetite_ir_v2.codec.check_magic_at] at h
      have hnot : ¬ (i ≥ magnetite_ir_v2.codec.MINI_IR_V2_MAGIC_LEN) := by
        show ¬ (magnetite_ir_v2.codec.MINI_IR_V2_MAGIC_LEN.val ≤ i.val)
        rw [magic_len_val]; omega
      simp only [hnot, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i1, hi1, h⟩
      rcases ok_bind_elim h with ⟨i2, hi2, h⟩
      have ⟨hlt1, hget1⟩ := slice_index_ok hi1
      have hmb := magic_byte_spec i (by omega) hi2
      have hgetTake : ((bytesToList bytes.val).take 19)[i.val]? = some (u8ToUInt8 i1) := by
        rw [List.getElem?_take_of_lt (by omega), bytesToList_getElem?, hget1]; rfl
      rw [list_beq_drop_cons hgetTake hmb]
      by_cases hne : (i1 != i2) = true
      · simp only [hne, ↓reduceIte, ok.injEq] at h; subst h
        have hneq : u8ToUInt8 i1 ≠ u8ToUInt8 i2 := by
          intro heq
          have : i1 = i2 := by
            cases i1; cases i2; congr
            simpa [u8ToUInt8] using congrArg UInt8.toBitVec heq
          subst this; simp at hne
        have hbf : (u8ToUInt8 i1 == u8ToUInt8 i2) = false := beq_false_of_ne hneq
        simp [hbf]
      · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨i3, hi3, hrec⟩
        have hadd := usize_add_1_ok hi3
        have hih := check_magic_at_spec k bytes i3 b hlen (by omega) hrec
        have heq : i1 = i2 := by
          by_contra hneq
          have : (i1 != i2) = true := bne_iff_ne.mpr hneq
          exact hne this
        subst heq
        have hbt : (u8ToUInt8 i1 == u8ToUInt8 i1) = true := beq_self_eq_true _
        rw [hbt, Bool.true_and, ← hadd]
        exact hih

private theorem check_magic_spec {bytes : Slice Std.U8} {b : Bool}
    (h : magnetite_ir_v2.codec.check_magic bytes = ok b) :
    b = checkMagic (bytesToList bytes.val) := by
  unfold magnetite_ir_v2.codec.check_magic at h
  by_cases hge : Slice.len bytes ≥ magnetite_ir_v2.codec.MINI_IR_V2_MAGIC_LEN
  · simp only [hge, ↓reduceIte] at h
    have hlen : 19 ≤ bytes.val.length := by
      have : magnetite_ir_v2.codec.MINI_IR_V2_MAGIC_LEN.val ≤ (Slice.len bytes).val := hge
      rw [magic_len_val] at this; exact this
    have hc := check_magic_at_spec 19 bytes 0#usize b hlen (by decide) h
    simpa [checkMagic] using hc
  · simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
    have hlt : bytes.val.length < 19 := by
      have h' : ¬ (magnetite_ir_v2.codec.MINI_IR_V2_MAGIC_LEN.val ≤ (Slice.len bytes).val) := hge
      rw [magic_len_val] at h'
      change ¬ (19 ≤ bytes.val.length) at h'
      omega
    unfold checkMagic
    symm
    apply beq_false_of_ne
    intro heq
    have hlen := congrArg List.length heq
    simp [bytesToList, miniIrV2Magic] at hlen
    omega

private theorem read_u8_spec {bytes : Slice Std.U8} {pos : Std.Usize}
    {res : Option (Std.U8 × Std.Usize)}
    (h : magnetite_ir_v2.codec.read_u8 bytes pos = ok res) :
    (res.map fun (b, p) => (u8ToUInt8 b, p.val)) = readU8 (bytesToList bytes.val) pos.val := by
  unfold magnetite_ir_v2.codec.read_u8 at h
  unfold readU8
  rw [bytesToList_getElem?]
  by_cases hge : pos ≥ Slice.len bytes
  · simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
    have hnone : bytes.val[pos.val]? = none := List.getElem?_eq_none hge
    simp [hnone]
  · simp only [hge, ↓reduceIte] at h
    rcases ok_bind_elim h with ⟨b, hb, h⟩
    rcases ok_bind_elim h with ⟨p1, hp1, h⟩
    simp only [ok.injEq] at h; subst h
    have ⟨_, hget⟩ := slice_index_ok hb
    have hadd := usize_add_1_ok hp1
    simp [hget, hadd]

private theorem ok_eq_elim {α : Type*} {a b : α} (h : ok a = ok b) : a = b := by
  simpa [ok.injEq] using h

private theorem ok_lift_bind_elim {α β : Type*} {a : α} {f : α → Result β} {r : β}
    (h : (do let x ← lift a; f x) = ok r) : f a = ok r := by
  simpa [lift, bind_ok] using h

private theorem ite_true_eq {α : Type*} {b : Bool} {t e r : α} (hb : b = true)
    (h : (if b = true then t else e) = r) : t = r := by
  simpa [hb] using h

private theorem ite_false_eq {α : Type*} {b : Bool} {t e r : α} (hb : b = false)
    (h : (if b = true then t else e) = r) : e = r := by
  simpa [hb] using h

private theorem u8_match2_default {α : Type*} {tag : Std.U8} {b0 b1 d r : α}
    (h0 : tag ≠ 0#u8) (h1 : tag ≠ 1#u8)
    (h : (match tag with
          | 0#uscalar => b0 | 1#uscalar => b1 | _ => d) = r) : d = r := by
  split at h
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact h

private theorem u8_match7_default {α : Type*} {tag : Std.U8} {b1 b2 b3 b4 b5 b6 b7 d r : α}
    (h1 : tag ≠ 1#u8) (h2 : tag ≠ 2#u8) (h3 : tag ≠ 3#u8) (h4 : tag ≠ 4#u8)
    (h5 : tag ≠ 5#u8) (h6 : tag ≠ 6#u8) (h7 : tag ≠ 7#u8)
    (h : (match tag with
          | 1#uscalar => b1 | 2#uscalar => b2 | 3#uscalar => b3 | 4#uscalar => b4
          | 5#uscalar => b5 | 6#uscalar => b6 | 7#uscalar => b7 | _ => d) = r) : d = r := by
  split at h
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact absurd rfl h3
  · exact absurd rfl h4
  · exact absurd rfl h5
  · exact absurd rfl h6
  · exact absurd rfl h7
  · exact h

private theorem u8_match4_default {α : Type*} {tag : Std.U8} {b1 b2 b3 b4 d r : α}
    (h1 : tag ≠ 16#u8) (h2 : tag ≠ 17#u8) (h3 : tag ≠ 18#u8) (h4 : tag ≠ 19#u8)
    (h : (match tag with
          | 16#uscalar => b1 | 17#uscalar => b2 | 18#uscalar => b3 | 19#uscalar => b4 | _ => d) = r) : d = r := by
  split at h
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact absurd rfl h3
  · exact absurd rfl h4
  · exact h

private theorem u8_match3_default {α : Type*} {tag : Std.U8} {b1 b2 b3 d r : α}
    (h1 : tag ≠ 16#u8) (h2 : tag ≠ 17#u8) (h3 : tag ≠ 18#u8)
    (h : (match tag with
          | 16#uscalar => b1 | 17#uscalar => b2 | 18#uscalar => b3 | _ => d) = r) : d = r := by
  split at h
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact absurd rfl h3
  · exact h

private theorem read_bool_spec {bytes : Slice Std.U8} {pos : Std.Usize}
    {res : Option (Bool × Std.Usize)}
    (h : magnetite_ir_v2.codec.read_bool bytes pos = ok res) :
    (res.map fun (v, p) => (v, p.val)) = readBool (bytesToList bytes.val) pos.val := by
  unfold magnetite_ir_v2.codec.read_bool at h
  unfold readBool
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  rw [← read_u8_spec ho]
  cases o with
  | none => simp only [ok.injEq] at h; subst h; rfl
  | some bp =>
      rcases bp with ⟨b, p1⟩
      simp only [Option.map_some]
      by_cases h0 : b = 0#u8
      · subst h0
        have h' : some (false, p1) = res := ok_eq_elim h
        subst h'; rfl
      · by_cases h1 : b = 1#u8
        · subst h1
          have h' : some (true, p1) = res := ok_eq_elim h
          subst h'; rfl
        · have h' : none = res := ok_eq_elim (u8_match2_default h0 h1 h)
          subst h'
          have hne0 : u8ToUInt8 b ≠ 0 := by
            intro heq; apply h0; cases b; congr
            simpa [u8ToUInt8] using congrArg UInt8.toBitVec heq
          have hne1 : u8ToUInt8 b ≠ 1 := by
            intro heq; apply h1; cases b; congr
            simpa [u8ToUInt8] using congrArg UInt8.toBitVec heq
          simp only [Option.map_none]
          split
          · rename_i heq; exact absurd (Prod.mk.inj (Option.some.inj heq)).1 hne0
          · rename_i heq; exact absurd (Prod.mk.inj (Option.some.inj heq)).1 hne1
          · rfl

private theorem read_int_ty_spec {bytes : Slice Std.U8} {pos : Std.Usize}
    {res : Option (magnetite_ir_v2.IntTy × Std.Usize)}
    (h : magnetite_ir_v2.codec.read_int_ty bytes pos = ok res) :
    (res.map fun (t, p) => (liftIntTy t, p.val)) = readIntTy (bytesToList bytes.val) pos.val := by
  unfold magnetite_ir_v2.codec.read_int_ty at h
  unfold readIntTy
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  rw [← read_u8_spec ho]
  cases o with
  | none => simp only [ok.injEq] at h; subst h; rfl
  | some bp =>
      rcases bp with ⟨tag, p1⟩
      simp only [Option.map_some] at h ⊢
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩
      have hd := decode_int_ty_spec tag ho1
      cases o1 with
      | none => simp only [ok.injEq] at h; subst h; simp [← hd]
      | some ty => simp only [ok.injEq] at h; subst h; simp [← hd]

private theorem read_binop_v2_spec {bytes : Slice Std.U8} {pos : Std.Usize}
    {res : Option (magnetite_ir_v2.BinOpV2 × Std.Usize)}
    (h : magnetite_ir_v2.codec.read_binop_v2 bytes pos = ok res) :
    (res.map fun (op, p) => (liftBinOpV2 op, p.val)) = readBinOpV2 (bytesToList bytes.val) pos.val := by
  unfold magnetite_ir_v2.codec.read_binop_v2 at h
  unfold readBinOpV2
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  rw [← read_u8_spec ho]
  cases o with
  | none => simp only [ok.injEq] at h; subst h; rfl
  | some bp =>
      rcases bp with ⟨tag, p1⟩
      simp only [Option.map_some] at h ⊢
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩
      have hd := decode_binop_v2_spec tag ho1
      cases o1 with
      | none => simp only [ok.injEq] at h; subst h; simp [← hd]
      | some op => simp only [ok.injEq] at h; subst h; simp [← hd]

private theorem read_cast_op_spec {bytes : Slice Std.U8} {pos : Std.Usize}
    {res : Option (magnetite_ir_v2.CastOp × Std.Usize)}
    (h : magnetite_ir_v2.codec.read_cast_op bytes pos = ok res) :
    (res.map fun (op, p) => (liftCastOp op, p.val)) = readCastOp (bytesToList bytes.val) pos.val := by
  unfold magnetite_ir_v2.codec.read_cast_op at h
  unfold readCastOp
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  rw [← read_u8_spec ho]
  cases o with
  | none => simp only [ok.injEq] at h; subst h; rfl
  | some bp =>
      rcases bp with ⟨tag, p1⟩
      simp only [Option.map_some] at h ⊢
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩
      have hd := decode_cast_op_spec tag ho1
      cases o1 with
      | none => simp only [ok.injEq] at h; subst h; simp [← hd]
      | some op => simp only [ok.injEq] at h; subst h; simp [← hd]

private theorem read_mem_width_spec {bytes : Slice Std.U8} {pos : Std.Usize}
    {res : Option (magnetite_ir_v2.MemWidth × Std.Usize)}
    (h : magnetite_ir_v2.codec.read_mem_width bytes pos = ok res) :
    (res.map fun (w, p) => (liftMemWidth w, p.val)) = readMemWidth (bytesToList bytes.val) pos.val := by
  unfold magnetite_ir_v2.codec.read_mem_width at h
  unfold readMemWidth
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  rw [← read_u8_spec ho]
  cases o with
  | none => simp only [ok.injEq] at h; subst h; rfl
  | some bp =>
      rcases bp with ⟨tag, p1⟩
      simp only [Option.map_some] at h ⊢
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩
      have hd := decode_mem_width_spec tag ho1
      cases o1 with
      | none => simp only [ok.injEq] at h; subst h; simp [← hd]
      | some w => simp only [ok.injEq] at h; subst h; simp [← hd]

private theorem read_u32_le_spec {bytes : Slice Std.U8} {pos : Std.Usize}
    {res : Option (Std.U32 × Std.Usize)}
    (h : magnetite_ir_v2.codec.read_u32_le bytes pos = ok res) :
    (res.map fun (v, p) => (u32ToUInt32 v, p.val)) = readU32LE (bytesToList bytes.val) pos.val := by
  unfold magnetite_ir_v2.codec.read_u32_le at h
  unfold readU32LE
  simp only [bytesToList_getElem?]
  by_cases hgt : pos > Slice.len bytes
  · simp only [hgt, ↓reduceIte, ok.injEq] at h; subst h
    have hnone : bytes.val[pos.val]? = none := List.getElem?_eq_none (by change pos.val > bytes.val.length at hgt; omega)
    simp [hnone]
  · simp only [hgt, ↓reduceIte] at h
    rcases ok_bind_elim h with ⟨rem, hrem, h⟩
    have ⟨hle, hremv⟩ := uscalar_sub_ok hrem
    by_cases hlt4 : rem < 4#usize
    · simp only [hlt4, ↓reduceIte, ok.injEq] at h; subst h
      have hnone3 : bytes.val[pos.val + 3]? = none := by
        apply List.getElem?_eq_none
        have hlt4' : rem.val < 4 := hlt4
        have hlenv : (Slice.len bytes).val = bytes.val.length := rfl
        omega
      simp [hnone3]
    · simp only [hlt4, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i3, hi3, h⟩; simp only [ok_lift_bind] at h
      rcases ok_bind_elim h with ⟨p1, hp1, h⟩
      rcases ok_bind_elim h with ⟨i5, hi5, h⟩; simp only [ok_lift_bind] at h
      rcases ok_bind_elim h with ⟨p2, hp2, h⟩
      rcases ok_bind_elim h with ⟨i7, hi7, h⟩; simp only [ok_lift_bind] at h
      rcases ok_bind_elim h with ⟨p3, hp3, h⟩
      rcases ok_bind_elim h with ⟨i9, hi9, h⟩; simp only [ok_lift_bind] at h
      rcases ok_bind_elim h with ⟨s1, hs1, h⟩; simp only [ok_lift_bind] at h
      rcases ok_bind_elim h with ⟨s2, hs2, h⟩; simp only [ok_lift_bind] at h
      rcases ok_bind_elim h with ⟨s3, hs3, h⟩; simp only [ok_lift_bind] at h
      rcases ok_bind_elim h with ⟨p4, hp4, h⟩
      simp only [ok.injEq] at h; subst h
      have ⟨_, hg0⟩ := slice_index_ok hi3
      have ⟨_, hg1⟩ := slice_index_ok hi5
      have ⟨_, hg2⟩ := slice_index_ok hi7
      have ⟨_, hg3⟩ := slice_index_ok hi9
      have hp1v := usize_add_1_ok hp1
      have hp2v := usize_add_2_ok hp2
      have hp3v := usize_add_3_ok hp3
      have hp4v := usize_add_4_ok hp4
      have hs1' := u32_shl_i32_eq hs1 (by decide) (by decide)
      have hs2' := u32_shl_i32_eq hs2 (by decide) (by decide)
      have hs3' := u32_shl_i32_eq hs3 (by decide) (by decide)
      rw [hp1v] at hg1; rw [hp2v] at hg2; rw [hp3v] at hg3
      simp only [hg0, hg1, hg2, hg3, Option.map_some, hp4v, u32ToUInt32_or, hs1', hs2', hs3',
        u8_cast_u32_eq]
      rfl

private theorem read_u32_le_nat_spec {bytes : Slice Std.U8} {pos : Std.Usize}
    {res : Option (Std.U32 × Std.Usize)}
    (h : magnetite_ir_v2.codec.read_u32_le bytes pos = ok res) :
    (res.map fun (v, p) => (v.val, p.val)) = readNat32LE (bytesToList bytes.val) pos.val := by
  unfold readNat32LE
  rw [← read_u32_le_spec h]
  cases res with
  | none => rfl
  | some vp => rfl

private theorem read_u64_le_spec {bytes : Slice Std.U8} {pos : Std.Usize}
    {res : Option (Std.U64 × Std.Usize)}
    (h : magnetite_ir_v2.codec.read_u64_le bytes pos = ok res) :
    (res.map fun (v, p) => (u64ToUInt64 v, p.val)) = readU64LE (bytesToList bytes.val) pos.val := by
  unfold magnetite_ir_v2.codec.read_u64_le at h
  unfold readU64LE
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  rw [← read_u32_le_spec ho]
  cases o with
  | none => simp only [ok.injEq] at h; subst h; rfl
  | some vp =>
      rcases vp with ⟨lo, p1⟩
      simp only [Option.map_some] at h ⊢
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩
      rw [← read_u32_le_spec ho1]
      cases o1 with
      | none => simp only [ok.injEq] at h; subst h; rfl
      | some vp2 =>
          rcases vp2 with ⟨hi, p2⟩
          have h := ok_lift_bind_elim h
          have h := ok_lift_bind_elim h
          simp only [Option.map_some]
          rcases ok_bind_elim h with ⟨s1, hs1, h⟩
          have h := ok_lift_bind_elim h
          have h := ok_eq_elim h; subst h
          have hs1' := u64_shl_i32_eq hs1 (by decide) (by decide)
          simp only [Option.map_some, u64ToUInt64_or, hs1', u32_cast_u64_eq]
          rfl

private theorem read_bytes_n_spec :
    ∀ (n : Nat) (bytes : Slice Std.U8) (pos : Std.Usize) (rem : Std.U32)
      (out : alloc.vec.Vec Std.U8) (res : Option (alloc.vec.Vec Std.U8 × Std.Usize)),
      rem.val = n →
      magnetite_ir_v2.codec.read_bytes_n bytes pos rem out = ok res →
      (res.map fun (v, p) => (bytesToList v.val, p.val)) =
      (readBytesN (bytesToList bytes.val) pos.val n).map fun (xs, p) =>
        (bytesToList out.val ++ xs, p)
  | 0, bytes, pos, rem, out, res, hrem, h => by
      unfold magnetite_ir_v2.codec.read_bytes_n magnetite_ir_v2.codec.read_bytes_n_loop at h
      rw [loop] at h
      unfold magnetite_ir_v2.codec.read_bytes_n_loop.body at h
      have hnot : ¬ (rem > 0#u32) := by show ¬ (0 < rem.val); omega
      simp only [hnot, ↓reduceIte, bind_ok, ok.injEq] at h; subst h
      simp [readBytesN]
  | n + 1, bytes, pos, rem, out, res, hrem, h => by
      unfold magnetite_ir_v2.codec.read_bytes_n magnetite_ir_v2.codec.read_bytes_n_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.codec.read_bytes_n_loop.body at hcf
      have hgt : rem > 0#u32 := by show 0 < rem.val; omega
      simp only [hgt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨o, ho, hcf⟩
      unfold readBytesN
      rw [← read_u8_spec ho]
      cases o with
      | none =>
          simp only [ok.injEq] at hcf; subst hcf
          simp only [ok.injEq] at hloop; subst hloop; rfl
      | some bp =>
          rcases bp with ⟨b, p1⟩
          dsimp only at hcf
          simp only [Option.map_some]
          rcases ok_bind_elim hcf with ⟨out1, hout1, hcf⟩
          rcases ok_bind_elim hcf with ⟨rem1, hrem1, hcf⟩
          simp only [ok.injEq] at hcf; subst hcf
          dsimp only at hloop
          have hp := bytesToList_push hout1
          have ⟨_, hsub⟩ := u32_sub_1_ok hrem1
          have hih := read_bytes_n_spec n bytes p1 rem1 out1 res (by omega) hloop
          rw [hih]
          cases hr : readBytesN (bytesToList bytes.val) p1.val n with
          | none => rfl
          | some xp =>
              rcases xp with ⟨xs, p2⟩
              simp [hp, List.append_assoc]

private theorem read_u32_vec_n_spec :
    ∀ (n : Nat) (bytes : Slice Std.U8) (pos : Std.Usize) (rem : Std.U32)
      (out : alloc.vec.Vec Std.U32) (res : Option (alloc.vec.Vec Std.U32 × Std.Usize)),
      rem.val = n →
      magnetite_ir_v2.codec.read_u32_vec_n bytes pos rem out = ok res →
      (res.map fun (v, p) => (u32sToNatList v.val, p.val)) =
      (readNat32ListN (bytesToList bytes.val) pos.val n).map fun (xs, p) =>
        (u32sToNatList out.val ++ xs, p)
  | 0, bytes, pos, rem, out, res, hrem, h => by
      unfold magnetite_ir_v2.codec.read_u32_vec_n magnetite_ir_v2.codec.read_u32_vec_n_loop at h
      rw [loop] at h
      unfold magnetite_ir_v2.codec.read_u32_vec_n_loop.body at h
      have hnot : ¬ (rem > 0#u32) := by show ¬ (0 < rem.val); omega
      simp only [hnot, ↓reduceIte, bind_ok, ok.injEq] at h; subst h
      simp [readNat32ListN]
  | n + 1, bytes, pos, rem, out, res, hrem, h => by
      unfold magnetite_ir_v2.codec.read_u32_vec_n magnetite_ir_v2.codec.read_u32_vec_n_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.codec.read_u32_vec_n_loop.body at hcf
      have hgt : rem > 0#u32 := by show 0 < rem.val; omega
      simp only [hgt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨o, ho, hcf⟩
      unfold readNat32ListN
      rw [← read_u32_le_nat_spec ho]
      cases o with
      | none =>
          simp only [ok.injEq] at hcf; subst hcf
          simp only [ok.injEq] at hloop; subst hloop; rfl
      | some vp =>
          rcases vp with ⟨v, p1⟩
          dsimp only at hcf
          simp only [Option.map_some]
          rcases ok_bind_elim hcf with ⟨out1, hout1, hcf⟩
          rcases ok_bind_elim hcf with ⟨rem1, hrem1, hcf⟩
          simp only [ok.injEq] at hcf; subst hcf
          dsimp only at hloop
          have hp := vec_push_ok hout1
          have ⟨_, hsub⟩ := u32_sub_1_ok hrem1
          have hih := read_u32_vec_n_spec n bytes p1 rem1 out1 res (by omega) hloop
          rw [hih]
          cases hr : readNat32ListN (bytesToList bytes.val) p1.val n with
          | none => rfl
          | some xp =>
              rcases xp with ⟨xs, p2⟩
              simp [u32sToNatList, hp, List.append_assoc]

private theorem read_u32_vec_spec {bytes : Slice Std.U8} {pos : Std.Usize}
    {res : Option (alloc.vec.Vec Std.U32 × Std.Usize)}
    (h : magnetite_ir_v2.codec.read_u32_vec bytes pos = ok res) :
    (res.map fun (v, p) => (u32sToNatList v.val, p.val)) =
      readNat32Vec (bytesToList bytes.val) pos.val := by
  unfold magnetite_ir_v2.codec.read_u32_vec at h
  unfold readNat32Vec
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  rw [← read_u32_le_nat_spec ho]
  cases o with
  | none => simp only [ok.injEq] at h; subst h; rfl
  | some np =>
      rcases np with ⟨n, p1⟩
      simp only [Option.map_some] at h ⊢
      have hvec := read_u32_vec_n_spec n.val bytes p1 n (alloc.vec.Vec.new Std.U32) res rfl h
      rw [hvec]
      cases readNat32ListN (bytesToList bytes.val) p1.val n.val with
      | none => rfl
      | some xp => simp [u32sToNatList]

private theorem read_int_ty_vec_n_spec :
    ∀ (n : Nat) (bytes : Slice Std.U8) (pos : Std.Usize) (rem : Std.U32)
      (out : alloc.vec.Vec magnetite_ir_v2.IntTy)
      (res : Option (alloc.vec.Vec magnetite_ir_v2.IntTy × Std.Usize)),
      rem.val = n →
      magnetite_ir_v2.codec.read_int_ty_vec_n bytes pos rem out = ok res →
      (res.map fun (v, p) => (v.val.map liftIntTy, p.val)) =
      (readIntTyListN (bytesToList bytes.val) pos.val n).map fun (xs, p) =>
        (out.val.map liftIntTy ++ xs, p)
  | 0, bytes, pos, rem, out, res, hrem, h => by
      unfold magnetite_ir_v2.codec.read_int_ty_vec_n magnetite_ir_v2.codec.read_int_ty_vec_n_loop at h
      rw [loop] at h
      unfold magnetite_ir_v2.codec.read_int_ty_vec_n_loop.body at h
      have hnot : ¬ (rem > 0#u32) := by show ¬ (0 < rem.val); omega
      simp only [hnot, ↓reduceIte, bind_ok, ok.injEq] at h; subst h
      simp [readIntTyListN]
  | n + 1, bytes, pos, rem, out, res, hrem, h => by
      unfold magnetite_ir_v2.codec.read_int_ty_vec_n magnetite_ir_v2.codec.read_int_ty_vec_n_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.codec.read_int_ty_vec_n_loop.body at hcf
      have hgt : rem > 0#u32 := by show 0 < rem.val; omega
      simp only [hgt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨o, ho, hcf⟩
      unfold readIntTyListN
      rw [← read_int_ty_spec ho]
      cases o with
      | none =>
          simp only [ok.injEq] at hcf; subst hcf
          simp only [ok.injEq] at hloop; subst hloop; rfl
      | some tp =>
          rcases tp with ⟨ty, p1⟩
          dsimp only at hcf
          simp only [Option.map_some]
          rcases ok_bind_elim hcf with ⟨out1, hout1, hcf⟩
          rcases ok_bind_elim hcf with ⟨rem1, hrem1, hcf⟩
          simp only [ok.injEq] at hcf; subst hcf
          dsimp only at hloop
          have hp := vec_push_ok hout1
          have ⟨_, hsub⟩ := u32_sub_1_ok hrem1
          have hih := read_int_ty_vec_n_spec n bytes p1 rem1 out1 res (by omega) hloop
          rw [hih]
          cases hr : readIntTyListN (bytesToList bytes.val) p1.val n with
          | none => rfl
          | some xp =>
              rcases xp with ⟨xs, p2⟩
              simp [hp, List.append_assoc]

private theorem u8ToUInt8_ne_of_ne_lit {a b : Std.U8} (hne : a ≠ b) :
    u8ToUInt8 a ≠ u8ToUInt8 b := by
  intro heq
  apply hne
  cases a; cases b; congr
  simpa [u8ToUInt8] using congrArg UInt8.toBitVec heq

private theorem read_instr_v2_spec {bytes : Slice Std.U8} {pos : Std.Usize}
    {res : Option (magnetite_ir_v2.InstrV2 × Std.Usize)}
    (h : magnetite_ir_v2.codec.read_instr_v2 bytes pos = ok res) :
    (res.map fun (ins, p) => (liftInstrV2 ins, p.val)) =
      readInstrV2 (bytesToList bytes.val) pos.val := by
  unfold magnetite_ir_v2.codec.read_instr_v2 at h
  unfold readInstrV2
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  rw [← read_u8_spec ho]
  cases o with
  | none => simp only [ok.injEq] at h; subst h; rfl
  | some tp =>
      rcases tp with ⟨tag, p0⟩
      simp only [Option.map_some]
      by_cases h1 : tag = 1#u8
      · subst h1
        change _ = readInstrV2Body (0x01 : UInt8) (bytesToList bytes.val) p0.val
        unfold readInstrV2Body
        rcases ok_bind_elim h with ⟨o1, h1, h⟩; rw [← read_u32_le_nat_spec h1]
        cases o1 with
        | none => simp only [ok.injEq] at h; subst h; rfl
        | some v1 =>
            rcases v1 with ⟨dst, p1⟩; simp only [Option.map_some] at h ⊢
            rcases ok_bind_elim h with ⟨o2, h2, h⟩; rw [← read_int_ty_spec h2]
            cases o2 with
            | none => simp only [ok.injEq] at h; subst h; rfl
            | some v2 =>
                rcases v2 with ⟨ty, p2⟩; simp only [Option.map_some] at h ⊢
                rcases ok_bind_elim h with ⟨o3, h3, h⟩; rw [← read_u64_le_spec h3]
                cases o3 with
                | none => simp only [ok.injEq] at h; subst h; rfl
                | some v3 =>
                    rcases v3 with ⟨val, p3⟩; simp only [Option.map_some] at h ⊢
                    have h := ok_eq_elim h; subst h; rfl
      · by_cases h2 : tag = 2#u8
        · subst h2
          change _ = readInstrV2Body (0x02 : UInt8) (bytesToList bytes.val) p0.val
          unfold readInstrV2Body
          rcases ok_bind_elim h with ⟨o1, h1, h⟩; rw [← read_u32_le_nat_spec h1]
          cases o1 with
          | none => simp only [ok.injEq] at h; subst h; rfl
          | some v1 =>
              rcases v1 with ⟨dst, p1⟩; simp only [Option.map_some] at h ⊢
              rcases ok_bind_elim h with ⟨o2, h2, h⟩; rw [← read_u32_le_nat_spec h2]
              cases o2 with
              | none => simp only [ok.injEq] at h; subst h; rfl
              | some v2 =>
                  rcases v2 with ⟨src, p2⟩; simp only [Option.map_some] at h ⊢
                  have h := ok_eq_elim h; subst h; rfl
        · by_cases h3 : tag = 3#u8
          · subst h3
            change _ = readInstrV2Body (0x03 : UInt8) (bytesToList bytes.val) p0.val
            unfold readInstrV2Body
            rcases ok_bind_elim h with ⟨o1, h1, h⟩; rw [← read_u32_le_nat_spec h1]
            cases o1 with
            | none => simp only [ok.injEq] at h; subst h; rfl
            | some v1 =>
                rcases v1 with ⟨dst, p1⟩; simp only [Option.map_some] at h ⊢
                rcases ok_bind_elim h with ⟨o2, h2, h⟩; rw [← read_binop_v2_spec h2]
                cases o2 with
                | none => simp only [ok.injEq] at h; subst h; rfl
                | some v2 =>
                    rcases v2 with ⟨op, p2⟩; simp only [Option.map_some] at h ⊢
                    rcases ok_bind_elim h with ⟨o3, h3, h⟩; rw [← read_int_ty_spec h3]
                    cases o3 with
                    | none => simp only [ok.injEq] at h; subst h; rfl
                    | some v3 =>
                        rcases v3 with ⟨op_ty, p3⟩; simp only [Option.map_some] at h ⊢
                        rcases ok_bind_elim h with ⟨o4, h4, h⟩; rw [← read_u32_le_nat_spec h4]
                        cases o4 with
                        | none => simp only [ok.injEq] at h; subst h; rfl
                        | some v4 =>
                            rcases v4 with ⟨lhs, p4⟩; simp only [Option.map_some] at h ⊢
                            rcases ok_bind_elim h with ⟨o5, h5, h⟩; rw [← read_u32_le_nat_spec h5]
                            cases o5 with
                            | none => simp only [ok.injEq] at h; subst h; rfl
                            | some v5 =>
                                rcases v5 with ⟨rhs, p5⟩; simp only [Option.map_some] at h ⊢
                                have h := ok_eq_elim h; subst h; rfl
          · by_cases h4 : tag = 4#u8
            · subst h4
              change _ = readInstrV2Body (0x04 : UInt8) (bytesToList bytes.val) p0.val
              unfold readInstrV2Body
              rcases ok_bind_elim h with ⟨o1, h1, h⟩; rw [← read_u32_le_nat_spec h1]
              cases o1 with
              | none => simp only [ok.injEq] at h; subst h; rfl
              | some v1 =>
                  rcases v1 with ⟨dst, p1⟩; simp only [Option.map_some] at h ⊢
                  rcases ok_bind_elim h with ⟨o2, h2, h⟩; rw [← read_cast_op_spec h2]
                  cases o2 with
                  | none => simp only [ok.injEq] at h; subst h; rfl
                  | some v2 =>
                      rcases v2 with ⟨op, p2⟩; simp only [Option.map_some] at h ⊢
                      rcases ok_bind_elim h with ⟨o3, h3, h⟩; rw [← read_int_ty_spec h3]
                      cases o3 with
                      | none => simp only [ok.injEq] at h; subst h; rfl
                      | some v3 =>
                          rcases v3 with ⟨sTy, p3⟩; simp only [Option.map_some] at h ⊢
                          rcases ok_bind_elim h with ⟨o4, h4, h⟩; rw [← read_int_ty_spec h4]
                          cases o4 with
                          | none => simp only [ok.injEq] at h; subst h; rfl
                          | some v4 =>
                              rcases v4 with ⟨dTy, p4⟩; simp only [Option.map_some] at h ⊢
                              rcases ok_bind_elim h with ⟨o5, h5, h⟩; rw [← read_u32_le_nat_spec h5]
                              cases o5 with
                              | none => simp only [ok.injEq] at h; subst h; rfl
                              | some v5 =>
                                  rcases v5 with ⟨src, p5⟩; simp only [Option.map_some] at h ⊢
                                  have h := ok_eq_elim h; subst h; rfl
            · by_cases h5 : tag = 5#u8
              · subst h5
                change _ = readInstrV2Body (0x05 : UInt8) (bytesToList bytes.val) p0.val
                unfold readInstrV2Body
                rcases ok_bind_elim h with ⟨o1, h1, h⟩; rw [← read_u32_le_nat_spec h1]
                cases o1 with
                | none => simp only [ok.injEq] at h; subst h; rfl
                | some v1 =>
                    rcases v1 with ⟨dst, p1⟩; simp only [Option.map_some] at h ⊢
                    rcases ok_bind_elim h with ⟨o2, h2, h⟩; rw [← read_mem_width_spec h2]
                    cases o2 with
                    | none => simp only [ok.injEq] at h; subst h; rfl
                    | some v2 =>
                        rcases v2 with ⟨w, p2⟩; simp only [Option.map_some] at h ⊢
                        rcases ok_bind_elim h with ⟨o3, h3, h⟩; rw [← read_bool_spec h3]
                        cases o3 with
                        | none => simp only [ok.injEq] at h; subst h; rfl
                        | some v3 =>
                            rcases v3 with ⟨sgn, p3⟩; simp only [Option.map_some] at h ⊢
                            rcases ok_bind_elim h with ⟨o4, h4, h⟩; rw [← read_int_ty_spec h4]
                            cases o4 with
                            | none => simp only [ok.injEq] at h; subst h; rfl
                            | some v4 =>
                                rcases v4 with ⟨dTy, p4⟩; simp only [Option.map_some] at h ⊢
                                rcases ok_bind_elim h with ⟨o5, h5, h⟩; rw [← read_u32_le_nat_spec h5]
                                cases o5 with
                                | none => simp only [ok.injEq] at h; subst h; rfl
                                | some v5 =>
                                    rcases v5 with ⟨addr, p5⟩; simp only [Option.map_some] at h ⊢
                                    have h := ok_eq_elim h; subst h; rfl
              · by_cases h6 : tag = 6#u8
                · subst h6
                  change _ = readInstrV2Body (0x06 : UInt8) (bytesToList bytes.val) p0.val
                  unfold readInstrV2Body
                  rcases ok_bind_elim h with ⟨o1, h1, h⟩; rw [← read_mem_width_spec h1]
                  cases o1 with
                  | none => simp only [ok.injEq] at h; subst h; rfl
                  | some v1 =>
                      rcases v1 with ⟨w, p1⟩; simp only [Option.map_some] at h ⊢
                      rcases ok_bind_elim h with ⟨o2, h2, h⟩; rw [← read_u32_le_nat_spec h2]
                      cases o2 with
                      | none => simp only [ok.injEq] at h; subst h; rfl
                      | some v2 =>
                          rcases v2 with ⟨addr, p2⟩; simp only [Option.map_some] at h ⊢
                          rcases ok_bind_elim h with ⟨o3, h3, h⟩; rw [← read_u32_le_nat_spec h3]
                          cases o3 with
                          | none => simp only [ok.injEq] at h; subst h; rfl
                          | some v3 =>
                              rcases v3 with ⟨val, p3⟩; simp only [Option.map_some] at h ⊢
                              have h := ok_eq_elim h; subst h; rfl
                · by_cases h7 : tag = 7#u8
                  · subst h7
                    change _ = readInstrV2Body (0x07 : UInt8) (bytesToList bytes.val) p0.val
                    unfold readInstrV2Body
                    rcases ok_bind_elim h with ⟨o1, h1, h⟩; rw [← read_u32_le_nat_spec h1]
                    cases o1 with
                    | none => simp only [ok.injEq] at h; subst h; rfl
                    | some v1 =>
                        rcases v1 with ⟨dst, p1⟩; simp only [Option.map_some] at h ⊢
                        rcases ok_bind_elim h with ⟨o2, h2, h⟩; rw [← read_u32_le_nat_spec h2]
                        cases o2 with
                        | none => simp only [ok.injEq] at h; subst h; rfl
                        | some v2 =>
                            rcases v2 with ⟨callee, p2⟩; simp only [Option.map_some] at h ⊢
                            rcases ok_bind_elim h with ⟨o3, h3, h⟩; rw [← read_u32_vec_spec h3]
                            cases o3 with
                            | none => simp only [ok.injEq] at h; subst h; rfl
                            | some v3 =>
                                rcases v3 with ⟨args, p3⟩; simp only [Option.map_some] at h ⊢
                                have h := ok_eq_elim h; subst h; rfl
                  · have hres := ok_eq_elim (u8_match7_default h1 h2 h3 h4 h5 h6 h7 h)
                    subst hres
                    have hn1 : u8ToUInt8 tag ≠ 0x01 := u8ToUInt8_ne_of_ne_lit h1
                    have hn2 : u8ToUInt8 tag ≠ 0x02 := u8ToUInt8_ne_of_ne_lit h2
                    have hn3 : u8ToUInt8 tag ≠ 0x03 := u8ToUInt8_ne_of_ne_lit h3
                    have hn4 : u8ToUInt8 tag ≠ 0x04 := u8ToUInt8_ne_of_ne_lit h4
                    have hn5 : u8ToUInt8 tag ≠ 0x05 := u8ToUInt8_ne_of_ne_lit h5
                    have hn6 : u8ToUInt8 tag ≠ 0x06 := u8ToUInt8_ne_of_ne_lit h6
                    have hn7 : u8ToUInt8 tag ≠ 0x07 := u8ToUInt8_ne_of_ne_lit h7
                    unfold readInstrV2Body
                    split
                    · rename_i heq; exact absurd heq hn1
                    · rename_i heq; exact absurd heq hn2
                    · rename_i heq; exact absurd heq hn3
                    · rename_i heq; exact absurd heq hn4
                    · rename_i heq; exact absurd heq hn5
                    · rename_i heq; exact absurd heq hn6
                    · rename_i heq; exact absurd heq hn7
                    · rfl

private theorem read_instrs_n_spec :
    ∀ (n : Nat) (bytes : Slice Std.U8) (pos : Std.Usize) (rem : Std.U32)
      (out : alloc.vec.Vec magnetite_ir_v2.InstrV2)
      (res : Option (alloc.vec.Vec magnetite_ir_v2.InstrV2 × Std.Usize)),
      rem.val = n →
      magnetite_ir_v2.codec.read_instrs_n bytes pos rem out = ok res →
      (res.map fun (v, p) => (v.val.map liftInstrV2, p.val)) =
      (readInstrListN (bytesToList bytes.val) pos.val n).map fun (xs, p) =>
        (out.val.map liftInstrV2 ++ xs, p)
  | 0, bytes, pos, rem, out, res, hrem, h => by
      unfold magnetite_ir_v2.codec.read_instrs_n magnetite_ir_v2.codec.read_instrs_n_loop at h
      rw [loop] at h
      unfold magnetite_ir_v2.codec.read_instrs_n_loop.body at h
      have hnot : ¬ (rem > 0#u32) := by show ¬ (0 < rem.val); omega
      simp only [hnot, ↓reduceIte, bind_ok, ok.injEq] at h; subst h
      simp [readInstrListN]
  | n + 1, bytes, pos, rem, out, res, hrem, h => by
      unfold magnetite_ir_v2.codec.read_instrs_n magnetite_ir_v2.codec.read_instrs_n_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.codec.read_instrs_n_loop.body at hcf
      have hgt : rem > 0#u32 := by show 0 < rem.val; omega
      simp only [hgt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨o, ho, hcf⟩
      unfold readInstrListN
      rw [← read_instr_v2_spec ho]
      cases o with
      | none =>
          simp only [ok.injEq] at hcf; subst hcf
          simp only [ok.injEq] at hloop; subst hloop; rfl
      | some ip =>
          rcases ip with ⟨ins, p1⟩
          dsimp only at hcf
          simp only [Option.map_some]
          rcases ok_bind_elim hcf with ⟨out1, hout1, hcf⟩
          rcases ok_bind_elim hcf with ⟨rem1, hrem1, hcf⟩
          simp only [ok.injEq] at hcf; subst hcf
          dsimp only at hloop
          have hp := vec_push_ok hout1
          have ⟨_, hsub⟩ := u32_sub_1_ok hrem1
          have hih := read_instrs_n_spec n bytes p1 rem1 out1 res (by omega) hloop
          rw [hih]
          cases hr : readInstrListN (bytesToList bytes.val) p1.val n with
          | none => rfl
          | some xp =>
              rcases xp with ⟨xs, p2⟩
              simp [hp, List.append_assoc]

private theorem read_term_v2_spec {bytes : Slice Std.U8} {pos : Std.Usize}
    {res : Option (magnetite_ir_v2.TermV2 × Std.Usize)}
    (h : magnetite_ir_v2.codec.read_term_v2 bytes pos = ok res) :
    (res.map fun (t, p) => (liftTermV2 t, p.val)) =
      readTermV2 (bytesToList bytes.val) pos.val := by
  unfold magnetite_ir_v2.codec.read_term_v2 at h
  unfold readTermV2
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  rw [← read_u8_spec ho]
  cases o with
  | none => simp only [ok.injEq] at h; subst h; rfl
  | some tp =>
      rcases tp with ⟨tag, p0⟩
      simp only [Option.map_some]
      by_cases h16 : tag = 16#u8
      · subst h16
        change _ = readTermV2Body (0x10 : UInt8) (bytesToList bytes.val) p0.val
        unfold readTermV2Body
        rcases ok_bind_elim h with ⟨o1, h1, h⟩; rw [← read_u32_le_nat_spec h1]
        cases o1 with
        | none => simp only [ok.injEq] at h; subst h; rfl
        | some v1 =>
            rcases v1 with ⟨target, p1⟩; simp only [Option.map_some] at h ⊢
            rcases ok_bind_elim h with ⟨o2, h2, h⟩; rw [← read_u32_vec_spec h2]
            cases o2 with
            | none => simp only [ok.injEq] at h; subst h; rfl
            | some v2 =>
                rcases v2 with ⟨args, p2⟩; simp only [Option.map_some] at h ⊢
                have h := ok_eq_elim h; subst h; rfl
      · by_cases h17 : tag = 17#u8
        · subst h17
          change _ = readTermV2Body (0x11 : UInt8) (bytesToList bytes.val) p0.val
          unfold readTermV2Body
          rcases ok_bind_elim h with ⟨o1, h1, h⟩; rw [← read_u32_le_nat_spec h1]
          cases o1 with
          | none => simp only [ok.injEq] at h; subst h; rfl
          | some v1 =>
              rcases v1 with ⟨cond, p1⟩; simp only [Option.map_some] at h ⊢
              rcases ok_bind_elim h with ⟨o2, h2, h⟩; rw [← read_u32_le_nat_spec h2]
              cases o2 with
              | none => simp only [ok.injEq] at h; subst h; rfl
              | some v2 =>
                  rcases v2 with ⟨tt, p2⟩; simp only [Option.map_some] at h ⊢
                  rcases ok_bind_elim h with ⟨o3, h3, h⟩; rw [← read_u32_vec_spec h3]
                  cases o3 with
                  | none => simp only [ok.injEq] at h; subst h; rfl
                  | some v3 =>
                      rcases v3 with ⟨ta, p3⟩; simp only [Option.map_some] at h ⊢
                      rcases ok_bind_elim h with ⟨o4, h4, h⟩; rw [← read_u32_le_nat_spec h4]
                      cases o4 with
                      | none => simp only [ok.injEq] at h; subst h; rfl
                      | some v4 =>
                          rcases v4 with ⟨et, p4⟩; simp only [Option.map_some] at h ⊢
                          rcases ok_bind_elim h with ⟨o5, h5, h⟩; rw [← read_u32_vec_spec h5]
                          cases o5 with
                          | none => simp only [ok.injEq] at h; subst h; rfl
                          | some v5 =>
                              rcases v5 with ⟨ea, p5⟩; simp only [Option.map_some] at h ⊢
                              have h := ok_eq_elim h; subst h; rfl
        · by_cases h18 : tag = 18#u8
          · subst h18
            change _ = readTermV2Body (0x12 : UInt8) (bytesToList bytes.val) p0.val
            unfold readTermV2Body
            rcases ok_bind_elim h with ⟨o1, h1, h⟩; rw [← read_u32_le_nat_spec h1]
            cases o1 with
            | none => simp only [ok.injEq] at h; subst h; rfl
            | some v1 =>
                rcases v1 with ⟨val, p1⟩; simp only [Option.map_some] at h ⊢
                have h := ok_eq_elim h; subst h; rfl
          · by_cases h19 : tag = 19#u8
            · subst h19
              change _ = readTermV2Body (0x13 : UInt8) (bytesToList bytes.val) p0.val
              unfold readTermV2Body
              have h := ok_eq_elim h; subst h; rfl
            · have hres := ok_eq_elim (u8_match4_default h16 h17 h18 h19 h)
              subst hres
              have hn16 : u8ToUInt8 tag ≠ 0x10 := u8ToUInt8_ne_of_ne_lit h16
              have hn17 : u8ToUInt8 tag ≠ 0x11 := u8ToUInt8_ne_of_ne_lit h17
              have hn18 : u8ToUInt8 tag ≠ 0x12 := u8ToUInt8_ne_of_ne_lit h18
              have hn19 : u8ToUInt8 tag ≠ 0x13 := u8ToUInt8_ne_of_ne_lit h19
              unfold readTermV2Body
              split
              · rename_i heq; exact absurd heq hn16
              · rename_i heq; exact absurd heq hn17
              · rename_i heq; exact absurd heq hn18
              · rename_i heq; exact absurd heq hn19
              · rfl

private theorem read_block_v2_spec {bytes : Slice Std.U8} {pos : Std.Usize}
    {res : Option (magnetite_ir_v2.BlockV2 × Std.Usize)}
    (h : magnetite_ir_v2.codec.read_block_v2 bytes pos = ok res) :
    (res.map fun (b, p) => (liftBlockV2 b, p.val)) =
      readBlockV2 (bytesToList bytes.val) pos.val := by
  unfold magnetite_ir_v2.codec.read_block_v2 at h
  unfold readBlockV2
  rcases ok_bind_elim h with ⟨o, ho, h⟩; rw [← read_u32_vec_spec ho]
  cases o with
  | none => simp only [ok.injEq] at h; subst h; rfl
  | some v =>
      rcases v with ⟨params, p1⟩; simp only [Option.map_some] at h ⊢
      rcases ok_bind_elim h with ⟨o1, h1, h⟩; rw [← read_u32_le_nat_spec h1]
      cases o1 with
      | none => simp only [ok.injEq] at h; subst h; rfl
      | some v1 =>
          rcases v1 with ⟨ic, p2⟩; simp only [Option.map_some] at h ⊢
          rcases ok_bind_elim h with ⟨o2, h2, h⟩
          have hi := read_instrs_n_spec ic.val bytes p2 ic (alloc.vec.Vec.new _) o2 rfl h2
          cases o2 with
          | none =>
              simp only [ok.injEq] at h; subst h
              cases hr : readInstrListN (bytesToList bytes.val) p2.val ic.val with
              | none => rfl
              | some _ => rw [hr] at hi; simp at hi
          | some v2 =>
              rcases v2 with ⟨instrs, p3⟩
              cases hr : readInstrListN (bytesToList bytes.val) p2.val ic.val with
              | none => rw [hr] at hi; simp at hi
              | some xp =>
                  rcases xp with ⟨xs, p3'⟩
                  rw [hr] at hi
                  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, vec_new_val,
                    List.map_nil, List.nil_append] at hi
                  rcases hi with ⟨hxs, hp3⟩
                  subst hp3
                  dsimp only
                  rcases ok_bind_elim h with ⟨o3, h3, h⟩
                  rw [← read_term_v2_spec h3]
                  cases o3 with
                  | none => simp only [ok.injEq] at h; subst h; rfl
                  | some v3 =>
                      rcases v3 with ⟨term, p4⟩
                      have h := ok_eq_elim h; subst h
                      simp [liftBlockV2, hxs]

private theorem read_blocks_n_spec :
    ∀ (n : Nat) (bytes : Slice Std.U8) (pos : Std.Usize) (rem : Std.U32)
      (out : alloc.vec.Vec magnetite_ir_v2.BlockV2)
      (res : Option (alloc.vec.Vec magnetite_ir_v2.BlockV2 × Std.Usize)),
      rem.val = n →
      magnetite_ir_v2.codec.read_blocks_n bytes pos rem out = ok res →
      (res.map fun (v, p) => (v.val.map liftBlockV2, p.val)) =
      (readBlockListN (bytesToList bytes.val) pos.val n).map fun (xs, p) =>
        (out.val.map liftBlockV2 ++ xs, p)
  | 0, bytes, pos, rem, out, res, hrem, h => by
      unfold magnetite_ir_v2.codec.read_blocks_n magnetite_ir_v2.codec.read_blocks_n_loop at h
      rw [loop] at h
      unfold magnetite_ir_v2.codec.read_blocks_n_loop.body at h
      have hnot : ¬ (rem > 0#u32) := by show ¬ (0 < rem.val); omega
      simp only [hnot, ↓reduceIte, bind_ok, ok.injEq] at h; subst h
      simp [readBlockListN]
  | n + 1, bytes, pos, rem, out, res, hrem, h => by
      unfold magnetite_ir_v2.codec.read_blocks_n magnetite_ir_v2.codec.read_blocks_n_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.codec.read_blocks_n_loop.body at hcf
      have hgt : rem > 0#u32 := by show 0 < rem.val; omega
      simp only [hgt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨o, ho, hcf⟩
      unfold readBlockListN
      rw [← read_block_v2_spec ho]
      cases o with
      | none =>
          simp only [ok.injEq] at hcf; subst hcf
          simp only [ok.injEq] at hloop; subst hloop; rfl
      | some bp =>
          rcases bp with ⟨b, p1⟩
          dsimp only at hcf
          simp only [Option.map_some]
          rcases ok_bind_elim hcf with ⟨out1, hout1, hcf⟩
          rcases ok_bind_elim hcf with ⟨rem1, hrem1, hcf⟩
          simp only [ok.injEq] at hcf; subst hcf
          dsimp only at hloop
          have hp := vec_push_ok hout1
          have ⟨_, hsub⟩ := u32_sub_1_ok hrem1
          have hih := read_blocks_n_spec n bytes p1 rem1 out1 res (by omega) hloop
          rw [hih]
          cases hr : readBlockListN (bytesToList bytes.val) p1.val n with
          | none => rfl
          | some xp =>
              rcases xp with ⟨xs, p2⟩
              simp [hp, List.append_assoc]

private theorem read_function_v2_spec {bytes : Slice Std.U8} {pos : Std.Usize}
    {res : Option (magnetite_ir_v2.FunctionV2 × Std.Usize)}
    (h : magnetite_ir_v2.codec.read_function_v2 bytes pos = ok res) :
    (res.map fun (f, p) => (liftFunctionV2 f, p.val)) =
      readFunctionV2 (bytesToList bytes.val) pos.val := by
  unfold magnetite_ir_v2.codec.read_function_v2 at h
  unfold readFunctionV2
  rcases ok_bind_elim h with ⟨o, ho, h⟩; rw [← read_u32_le_nat_spec ho]
  cases o with
  | none => simp only [ok.injEq] at h; subst h; rfl
  | some v =>
      rcases v with ⟨nameLen, p1⟩; simp only [Option.map_some] at h ⊢
      rcases ok_bind_elim h with ⟨o1, h1, h⟩
      have hn := read_bytes_n_spec nameLen.val bytes p1 nameLen (alloc.vec.Vec.new _) o1 rfl h1
      cases o1 with
      | none =>
          simp only [ok.injEq] at h; subst h
          cases hr : readBytesN (bytesToList bytes.val) p1.val nameLen.val with
          | none => rfl
          | some _ => rw [hr] at hn; simp at hn
      | some v1 =>
          rcases v1 with ⟨nm, p2⟩
          cases hr : readBytesN (bytesToList bytes.val) p1.val nameLen.val with
          | none => rw [hr] at hn; simp at hn
          | some xp =>
              rcases xp with ⟨xs, p2'⟩
              rw [hr] at hn
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, vec_new_val,
                bytesToList, List.map_nil, List.nil_append] at hn
              rcases hn with ⟨hxs, hp2⟩; subst hp2
              dsimp only
              rcases ok_bind_elim h with ⟨o2, h2, h⟩; rw [← read_u32_le_nat_spec h2]
              cases o2 with
              | none => simp only [ok.injEq] at h; subst h; rfl
              | some v2 =>
                  rcases v2 with ⟨vtLen, p3⟩; simp only [Option.map_some] at h ⊢
                  rcases ok_bind_elim h with ⟨o3, h3, h⟩
                  have hvt := read_int_ty_vec_n_spec vtLen.val bytes p3 vtLen (alloc.vec.Vec.new _) o3 rfl h3
                  cases o3 with
                  | none =>
                      simp only [ok.injEq] at h; subst h
                      cases hr2 : readIntTyListN (bytesToList bytes.val) p3.val vtLen.val with
                      | none => rfl
                      | some _ => rw [hr2] at hvt; simp at hvt
                  | some v3 =>
                      rcases v3 with ⟨vts, p4⟩
                      cases hr2 : readIntTyListN (bytesToList bytes.val) p3.val vtLen.val with
                      | none => rw [hr2] at hvt; simp at hvt
                      | some xp2 =>
                          rcases xp2 with ⟨xs2, p4'⟩
                          rw [hr2] at hvt
                          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, vec_new_val,
                            List.map_nil, List.nil_append] at hvt
                          rcases hvt with ⟨hxs2, hp4⟩; subst hp4
                          dsimp only
                          rcases ok_bind_elim h with ⟨o4, h4, h⟩; rw [← read_u32_le_nat_spec h4]
                          cases o4 with
                          | none => simp only [ok.injEq] at h; subst h; rfl
                          | some v4 =>
                              rcases v4 with ⟨pc, p5⟩; simp only [Option.map_some] at h ⊢
                              rcases ok_bind_elim h with ⟨o5, h5, h⟩; rw [← read_int_ty_spec h5]
                              cases o5 with
                              | none => simp only [ok.injEq] at h; subst h; rfl
                              | some v5 =>
                                  rcases v5 with ⟨rt, p6⟩; simp only [Option.map_some] at h ⊢
                                  rcases ok_bind_elim h with ⟨o6, h6, h⟩; rw [← read_u32_le_nat_spec h6]
                                  cases o6 with
                                  | none => simp only [ok.injEq] at h; subst h; rfl
                                  | some v6 =>
                                      rcases v6 with ⟨bc, p7⟩; simp only [Option.map_some] at h ⊢
                                      rcases ok_bind_elim h with ⟨o7, h7, h⟩
                                      have hbl := read_blocks_n_spec bc.val bytes p7 bc (alloc.vec.Vec.new _) o7 rfl h7
                                      cases o7 with
                                      | none =>
                                          simp only [ok.injEq] at h; subst h
                                          cases hr3 : readBlockListN (bytesToList bytes.val) p7.val bc.val with
                                          | none => rfl
                                          | some _ => rw [hr3] at hbl; simp at hbl
                                      | some v7 =>
                                          rcases v7 with ⟨bls, p8⟩
                                          cases hr3 : readBlockListN (bytesToList bytes.val) p7.val bc.val with
                                          | none => rw [hr3] at hbl; simp at hbl
                                          | some xp3 =>
                                              rcases xp3 with ⟨xs3, p8'⟩
                                              rw [hr3] at hbl
                                              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq,
                                                vec_new_val, List.map_nil, List.nil_append] at hbl
                                              rcases hbl with ⟨hxs3, hp8⟩; subst hp8
                                              dsimp only
                                              have h := ok_eq_elim h; subst h
                                              simp [liftFunctionV2, bytesToList, hxs, hxs2, hxs3]

private theorem read_functions_n_spec :
    ∀ (n : Nat) (bytes : Slice Std.U8) (pos : Std.Usize) (rem : Std.U32)
      (out : alloc.vec.Vec magnetite_ir_v2.FunctionV2)
      (res : Option (alloc.vec.Vec magnetite_ir_v2.FunctionV2 × Std.Usize)),
      rem.val = n →
      magnetite_ir_v2.codec.read_functions_n bytes pos rem out = ok res →
      (res.map fun (v, p) => (v.val.map liftFunctionV2, p.val)) =
      (readFunctionListN (bytesToList bytes.val) pos.val n).map fun (xs, p) =>
        (out.val.map liftFunctionV2 ++ xs, p)
  | 0, bytes, pos, rem, out, res, hrem, h => by
      unfold magnetite_ir_v2.codec.read_functions_n magnetite_ir_v2.codec.read_functions_n_loop at h
      rw [loop] at h
      unfold magnetite_ir_v2.codec.read_functions_n_loop.body at h
      have hnot : ¬ (rem > 0#u32) := by show ¬ (0 < rem.val); omega
      simp only [hnot, ↓reduceIte, bind_ok, ok.injEq] at h; subst h
      simp [readFunctionListN]
  | n + 1, bytes, pos, rem, out, res, hrem, h => by
      unfold magnetite_ir_v2.codec.read_functions_n magnetite_ir_v2.codec.read_functions_n_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.codec.read_functions_n_loop.body at hcf
      have hgt : rem > 0#u32 := by show 0 < rem.val; omega
      simp only [hgt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨o, ho, hcf⟩
      unfold readFunctionListN
      rw [← read_function_v2_spec ho]
      cases o with
      | none =>
          simp only [ok.injEq] at hcf; subst hcf
          simp only [ok.injEq] at hloop; subst hloop; rfl
      | some fp =>
          rcases fp with ⟨f, p1⟩
          dsimp only at hcf
          simp only [Option.map_some]
          rcases ok_bind_elim hcf with ⟨out1, hout1, hcf⟩
          rcases ok_bind_elim hcf with ⟨rem1, hrem1, hcf⟩
          simp only [ok.injEq] at hcf; subst hcf
          dsimp only at hloop
          have hp := vec_push_ok hout1
          have ⟨_, hsub⟩ := u32_sub_1_ok hrem1
          have hih := read_functions_n_spec n bytes p1 rem1 out1 res (by omega) hloop
          rw [hih]
          cases hr : readFunctionListN (bytesToList bytes.val) p1.val n with
          | none => rfl
          | some xp =>
              rcases xp with ⟨xs, p2⟩
              simp [hp, List.append_assoc]

/-- Refinement theorem for the extracted Rust MiniIR v2 binary decoder (both acceptance and
fail-closed rejection). -/
theorem decode_module_v2_refines (bytes : Slice Std.U8)
    {res : Option magnetite_ir_v2.ModuleV2}
    (h : magnetite_ir_v2.codec.decode_module_v2 bytes = ok res) :
    res.map liftModuleV2 = decodeModuleV2 (bytesToList bytes.val) := by
  unfold magnetite_ir_v2.codec.decode_module_v2 at h
  unfold decodeModuleV2
  rcases ok_bind_elim h with ⟨bm, hbm, h⟩
  have hcm := check_magic_spec hbm
  rw [← hcm]
  cases bm with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; rfl
  | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
      rcases ok_bind_elim h with ⟨o, ho, h⟩
      have hr0 := read_u32_le_spec ho
      rw [magic_len_val] at hr0
      rw [← hr0]
      cases o with
      | none => simp only [ok.injEq] at h; subst h; rfl
      | some v =>
          rcases v with ⟨ver, p1⟩
          simp only [Option.map_some]
          have hver : (ver != magnetite_ir_v2.MINI_IR_V2_VERSION) = ((u32ToUInt32 ver).toNat != miniIrV2Version) := by
            rw [u32ToUInt32_toNat]
            have hmv : magnetite_ir_v2.MINI_IR_V2_VERSION.val = 2 := by
              unfold magnetite_ir_v2.MINI_IR_V2_VERSION; rfl
            by_cases heq : ver.val = 2
            · have hv2 : ver = magnetite_ir_v2.MINI_IR_V2_VERSION :=
                u32_eq_of_val_eq (by rw [heq, hmv])
              simp [hv2, hmv, miniIrV2Version]
            · have hne : ver ≠ magnetite_ir_v2.MINI_IR_V2_VERSION := by
                intro h'; subst h'; exact heq hmv
              simp [bne_iff_ne.mpr hne, bne_iff_ne.mpr heq, miniIrV2Version]
          rw [← hver]
          cases hv : (ver != magnetite_ir_v2.MINI_IR_V2_VERSION) with
          | true =>
              have h := ok_eq_elim (ite_true_eq hv h); subst h; rfl
          | false =>
              have h := ite_false_eq hv h
              simp only [Bool.false_eq_true, ↓reduceIte]
              rcases ok_bind_elim h with ⟨o1, h1, h⟩
              rw [← read_u32_le_spec h1]
              cases o1 with
              | none => simp only [ok.injEq] at h; subst h; rfl
              | some v1 =>
                  rcases v1 with ⟨flags, p2⟩
                  have h := ok_lift_bind_elim h
                  have h := ok_lift_bind_elim h
                  simp only [Option.map_some]
                  have hfl :
                      ((flags &&& ~~~magnetite_ir_v2.codec.MINI_IR_V2_KNOWN_FEATURE_FLAGS) != 0#u32) =
                      ((u32ToUInt32 flags &&& ~~~miniIrV2KnownFeatureFlags) != 0) := by
                    have hknown : u32ToUInt32 magnetite_ir_v2.codec.MINI_IR_V2_KNOWN_FEATURE_FLAGS =
                        miniIrV2KnownFeatureFlags := by
                      unfold magnetite_ir_v2.codec.MINI_IR_V2_KNOWN_FEATURE_FLAGS
                        magnetite_ir_v2.codec.MINI_IR_V2_FEATURE_TRAP miniIrV2KnownFeatureFlags
                      rfl
                    have hmask : u32ToUInt32 (flags &&& ~~~magnetite_ir_v2.codec.MINI_IR_V2_KNOWN_FEATURE_FLAGS) =
                        u32ToUInt32 flags &&& ~~~miniIrV2KnownFeatureFlags := by
                      rw [u32ToUInt32_and, u32ToUInt32_complement, hknown]
                    rw [← hmask]
                    have hz : u32ToUInt32 0#u32 = 0 := rfl
                    rw [← hz]
                    by_cases heq : flags &&& ~~~magnetite_ir_v2.codec.MINI_IR_V2_KNOWN_FEATURE_FLAGS = 0#u32
                    · simp [heq]
                    · have hne' : u32ToUInt32 (flags &&& ~~~magnetite_ir_v2.codec.MINI_IR_V2_KNOWN_FEATURE_FLAGS) ≠ u32ToUInt32 0#u32 :=
                        fun hc => heq (u32ToUInt32_inj.mp hc)
                      simp [bne_iff_ne.mpr heq, bne_iff_ne.mpr hne']
                  rw [← hfl]
                  cases hf : ((flags &&& ~~~magnetite_ir_v2.codec.MINI_IR_V2_KNOWN_FEATURE_FLAGS) != 0#u32) with
                  | true =>
                      have h := ok_eq_elim (ite_true_eq hf h); subst h; rfl
                  | false =>
                      have h := ite_false_eq hf h
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      rcases ok_bind_elim h with ⟨o2, h2, h⟩; rw [← read_u32_le_nat_spec h2]
                      cases o2 with
                      | none => simp only [ok.injEq] at h; subst h; rfl
                      | some v2 =>
                          rcases v2 with ⟨memSize, p3⟩; simp only [Option.map_some] at h ⊢
                          rcases ok_bind_elim h with ⟨o3, h3, h⟩; rw [← read_u32_le_nat_spec h3]
                          cases o3 with
                          | none => simp only [ok.injEq] at h; subst h; rfl
                          | some v3 =>
                              rcases v3 with ⟨entryFunc, p4⟩; simp only [Option.map_some] at h ⊢
                              rcases ok_bind_elim h with ⟨o4, h4, h⟩; rw [← read_u32_le_nat_spec h4]
                              cases o4 with
                              | none => simp only [ok.injEq] at h; subst h; rfl
                              | some v4 =>
                                  rcases v4 with ⟨fnCount, p5⟩; simp only [Option.map_some] at h ⊢
                                  rcases ok_bind_elim h with ⟨o5, h5, h⟩
                                  have hfn := read_functions_n_spec fnCount.val bytes p5 fnCount
                                    (alloc.vec.Vec.new _) o5 rfl h5
                                  cases o5 with
                                  | none =>
                                      simp only [ok.injEq] at h; subst h
                                      cases hr : readFunctionListN (bytesToList bytes.val) p5.val fnCount.val with
                                      | none => rfl
                                      | some _ => rw [hr] at hfn; simp at hfn
                                  | some v5 =>
                                      rcases v5 with ⟨funcs, p6⟩
                                      cases hr : readFunctionListN (bytesToList bytes.val) p5.val fnCount.val with
                                      | none => rw [hr] at hfn; simp at hfn
                                      | some xp =>
                                          rcases xp with ⟨xs, p6'⟩
                                          rw [hr] at hfn
                                          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq,
                                            vec_new_val, List.map_nil, List.nil_append] at hfn
                                          rcases hfn with ⟨hxs, hp6⟩; subst hp6
                                          dsimp only
                                          have hlenEq : (p6 != Slice.len bytes) =
                                              (p6.val != (bytesToList bytes.val).length) := by
                                            have hl : (bytesToList bytes.val).length = (Slice.len bytes).val := by
                                              simp [bytesToList, Slice.len]
                                            rw [hl]
                                            by_cases heq : p6 = Slice.len bytes
                                            · simp [heq]
                                            · have hne : p6.val ≠ (Slice.len bytes).val := by
                                                intro hc; apply heq
                                                exact UScalar.eq_of_val_eq hc
                                              rw [bne_iff_ne.mpr heq, bne_iff_ne.mpr hne]
                                          rw [← hlenEq]
                                          cases hl : (p6 != Slice.len bytes) with
                                          | true =>
                                              have h := ok_eq_elim (ite_true_eq hl h); subst h; rfl
                                          | false =>
                                              have h := ok_eq_elim (ite_false_eq hl h); subst h
                                              simp [liftModuleV2, hxs, u32ToUInt32_toNat]

/-! ## 5. End-to-End Rust Codec Theorems -/

/-- End-to-end round-trip preservation on the extracted Rust MiniIR v2 binary codec. -/
theorem rust_codec_round_trip (m : magnetite_ir_v2.ModuleV2)
    (hBound : moduleWireBounded (liftModuleV2 m))
    {encoded : alloc.vec.Vec Std.U8}
    (hEnc : magnetite_ir_v2.codec.encode_module_v2 m = ok encoded)
    {decoded : Option magnetite_ir_v2.ModuleV2}
    (hDec : magnetite_ir_v2.codec.decode_module_v2 (alloc.vec.Vec.deref encoded) = ok decoded) :
    decoded.map liftModuleV2 = some (liftModuleV2 m) := by
  rw [decode_module_v2_refines (alloc.vec.Vec.deref encoded) hDec]
  rw [vec_deref_val, encode_module_v2_refines m hEnc]
  exact decodeModuleV2_encodeModuleV2 (liftModuleV2 m) hBound

/-- End-to-end fail-closed rejection of unknown format versions in extracted Rust `decode_module_v2`. -/
theorem rust_codec_rejects_unknown_version (m : magnetite_ir_v2.ModuleV2)
    (hVer : m.version.val ≠ miniIrV2Version)
    {encoded : alloc.vec.Vec Std.U8}
    (hEnc : magnetite_ir_v2.codec.encode_module_v2 m = ok encoded)
    {decoded : Option magnetite_ir_v2.ModuleV2}
    (hDec : magnetite_ir_v2.codec.decode_module_v2 (alloc.vec.Vec.deref encoded) = ok decoded) :
    decoded = none := by
  have hRef := decode_module_v2_refines (alloc.vec.Vec.deref encoded) hDec
  rw [vec_deref_val, encode_module_v2_refines m hEnc] at hRef
  have hNone := decodeModuleV2_rejects_unknown_version (liftModuleV2 m) m.version.hBounds hVer
  rw [hNone] at hRef
  cases decoded with
  | none => rfl
  | some _ => simp at hRef

/-- End-to-end fail-closed rejection of unknown `feature_flags` bits in extracted Rust `decode_module_v2`. -/
theorem rust_codec_rejects_unknown_feature_flags (m : magnetite_ir_v2.ModuleV2)
    (hFlags : 1 < m.feature_flags.val)
    {encoded : alloc.vec.Vec Std.U8}
    (hEnc : magnetite_ir_v2.codec.encode_module_v2 m = ok encoded)
    {decoded : Option magnetite_ir_v2.ModuleV2}
    (hDec : magnetite_ir_v2.codec.decode_module_v2 (alloc.vec.Vec.deref encoded) = ok decoded) :
    decoded = none := by
  have hRef := decode_module_v2_refines (alloc.vec.Vec.deref encoded) hDec
  rw [vec_deref_val, encode_module_v2_refines m hEnc] at hRef
  have hNone := decodeModuleV2_rejects_unknown_feature_flags (liftModuleV2 m) m.feature_flags.hBounds hFlags
  rw [hNone] at hRef
  cases decoded with
  | none => rfl
  | some _ => simp at hRef

end Magnetite.Proofs.V2CodecRefinement
