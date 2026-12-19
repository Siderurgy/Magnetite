import Aeneas
import Magnetite.Extracted.MagnetiteV2Core
import Magnetite.MiniIRv2.Spec
import Magnetite.Proofs.Rv32iV2Lowering

/-!
# Refinement of `magnetite-ir-v2` (Extracted Rust `validate_v2_module` & `eval_v2_module`)

Connects the Charon+Aeneas-extracted Rust reference validator and evaluator
(`magnetite_ir_v2.validate_v2_module`, `magnetite_ir_v2.eval_v2_module`) in
`Magnetite.Extracted.MagnetiteV2Core` directly to the pure Lean 4 specification
(`Magnetite.MiniIRv2.validateModuleV2`, `Magnetite.MiniIRv2.evalModuleV2`).

Provides reusable Aeneas scalar/slice/vec lifting helpers shared with
`Magnetite.Proofs.V2ValidatorRefinement`.
-/

namespace Magnetite.Proofs.V2EvalRefinement

open Aeneas Aeneas.Std Result ControlFlow
open Magnetite.MiniIRv2

/-! ## 1. Scalar & AST Bridges (`magnetite_ir_v2.*` → `Magnetite.MiniIRv2.*`) -/

def u8ToUInt8 (x : Std.U8) : UInt8 := UInt8.ofBitVec x.bv
def u32ToUInt32 (x : Std.U32) : UInt32 := UInt32.ofBitVec x.bv
def u64ToUInt64 (x : Std.U64) : UInt64 := UInt64.ofBitVec x.bv
def bytesToList (xs : List Std.U8) : List UInt8 := xs.map u8ToUInt8
def u32sToNatList (xs : List Std.U32) : List Nat := xs.map (fun x => x.val)
def u64sToList (xs : List Std.U64) : List UInt64 := xs.map u64ToUInt64

def liftIntTy : magnetite_ir_v2.IntTy → IntTy
  | .U8 => .u8
  | .I8 => .i8
  | .U16 => .u16
  | .I16 => .i16
  | .U32 => .u32
  | .I32 => .i32
  | .U64 => .u64
  | .I64 => .i64

def liftBinOpV2 : magnetite_ir_v2.BinOpV2 → BinOpV2
  | .Add => .add
  | .Sub => .sub
  | .And => .and
  | .Or => .or
  | .Xor => .xor
  | .Shl => .shl
  | .ShrU => .shrU
  | .ShrS => .shrS
  | .Eq => .eq
  | .Ne => .ne
  | .LtU => .ltU
  | .LeU => .leU
  | .GtU => .gtU
  | .GeU => .geU
  | .LtS => .ltS
  | .LeS => .leS
  | .GtS => .gtS
  | .GeS => .geS

def liftCastOp : magnetite_ir_v2.CastOp → CastOp
  | .ZExt => .zext
  | .SExt => .sext
  | .Trunc => .trunc
  | .Bitcast => .bitcast

def liftMemWidth : magnetite_ir_v2.MemWidth → MemWidth
  | .Byte => .byte
  | .Half => .half
  | .Word => .word
  | .DWord => .dword

def liftInstrV2 : magnetite_ir_v2.InstrV2 → InstrV2
  | .Const dst ty val => .const dst.val (liftIntTy ty) (u64ToUInt64 val)
  | .Copy dst src => .copy dst.val src.val
  | .Binary dst op opTy lhs rhs => .binary dst.val (liftBinOpV2 op) (liftIntTy opTy) lhs.val rhs.val
  | .Cast dst op sTy dTy src => .cast dst.val (liftCastOp op) (liftIntTy sTy) (liftIntTy dTy) src.val
  | .Load dst w sgn dTy addr => .load dst.val (liftMemWidth w) sgn (liftIntTy dTy) addr.val
  | .Store w addr val => .store (liftMemWidth w) addr.val val.val
  | .Call dst callee args => .call dst.val callee.val (u32sToNatList args.val)

def liftTermV2 : magnetite_ir_v2.TermV2 → TermV2
  | .Jump target args => .jump target.val (u32sToNatList args.val)
  | .BrIf cond tt ta et ea => .brIf cond.val tt.val (u32sToNatList ta.val) et.val (u32sToNatList ea.val)
  | .Return val => .ret val.val
  | .Trap => .trap

def liftBlockV2 (b : magnetite_ir_v2.BlockV2) : BlockV2 :=
  { params := u32sToNatList b.params.val
    instrs := b.instrs.val.map liftInstrV2
    term := liftTermV2 b.term }

def liftFunctionV2 (f : magnetite_ir_v2.FunctionV2) : FunctionV2 :=
  { «name» := bytesToList f.«name».val
    valueTypes := f.value_types.val.map liftIntTy
    paramCount := f.param_count.val
    retTy := liftIntTy f.ret_ty
    blocks := f.blocks.val.map liftBlockV2 }

def liftModuleV2 (m : magnetite_ir_v2.ModuleV2) : ModuleV2 :=
  { version := m.version.val
    featureFlags := m.feature_flags.val
    memSize := m.mem_size.val
    entryFunc := m.entry_func.val
    functions := m.functions.val.map liftFunctionV2 }

/-! ## 2. Generic Aeneas `Result` / Scalar / Slice / Vec Lemmas -/

theorem ok_bind_iff {α β : Type} {f : Result α} {g : α → Result β} {y : β} :
    (do let a ← f; g a) = ok y ↔ ∃ a, f = ok a ∧ g a = ok y := by
  cases f with
  | ret a => simp [bind_ok]
  | vis e k => simp [bind_vis]
  | div => simp [bind_div]

theorem ok_bind_elim {α β : Type} {f : Result α} {g : α → Result β} {y : β}
    (h : (do let a ← f; g a) = ok y) : ∃ a, f = ok a ∧ g a = ok y :=
  ok_bind_iff.mp h

theorem ok_lift_bind {α β : Type} {x : α} {g : α → Result β} {y : β} :
    (do let a ← lift x; g a) = ok y ↔ g x = ok y := by
  simp [lift, bind_ok]

theorem u8ToUInt8_toNat (x : Std.U8) : (u8ToUInt8 x).toNat = x.val := rfl
theorem u32ToUInt32_toNat (x : Std.U32) : (u32ToUInt32 x).toNat = x.val := rfl
theorem u64ToUInt64_toNat (x : Std.U64) : (u64ToUInt64 x).toNat = x.val := rfl

theorem u32ToUInt32_of_bv (x : Std.U32) (y : UInt32) (h : x.bv = y.toBitVec) :
    u32ToUInt32 x = y :=
  UInt32.eq_of_toBitVec_eq h

theorem u64ToUInt64_of_bv (x : Std.U64) (y : UInt64) (h : x.bv = y.toBitVec) :
    u64ToUInt64 x = y :=
  UInt64.eq_of_toBitVec_eq h

theorem u8ToUInt8_of_bv (x : Std.U8) (y : UInt8) (h : x.bv = y.toBitVec) :
    u8ToUInt8 x = y :=
  UInt8.eq_of_toBitVec_eq h

theorem u64ToUInt64_inj {x y : Std.U64} : u64ToUInt64 x = u64ToUInt64 y ↔ x = y := by
  constructor
  · intro h; cases x; cases y; congr; simpa [u64ToUInt64] using congrArg UInt64.toBitVec h
  · intro h; rw [h]

theorem u32ToUInt32_inj {x y : Std.U32} : u32ToUInt32 x = u32ToUInt32 y ↔ x = y := by
  constructor
  · intro h; cases x; cases y; congr; simpa [u32ToUInt32] using congrArg UInt32.toBitVec h
  · intro h; rw [h]

theorem u64ToUInt64_and (x y : Std.U64) : u64ToUInt64 (x &&& y) = u64ToUInt64 x &&& u64ToUInt64 y :=
  u64ToUInt64_of_bv _ _ (by simp [u64ToUInt64, UScalar.bv_and])

theorem u64ToUInt64_or (x y : Std.U64) : u64ToUInt64 (x ||| y) = u64ToUInt64 x ||| u64ToUInt64 y :=
  u64ToUInt64_of_bv _ _ (by simp [u64ToUInt64, UScalar.bv_or])

theorem u64ToUInt64_xor (x y : Std.U64) : u64ToUInt64 (x ^^^ y) = u64ToUInt64 x ^^^ u64ToUInt64 y :=
  u64ToUInt64_of_bv _ _ (by simp [u64ToUInt64, UScalar.bv_xor])

theorem u64ToUInt64_complement (x : Std.U64) : u64ToUInt64 (~~~ x) = ~~~ (u64ToUInt64 x) :=
  u64ToUInt64_of_bv _ _ (by simp [u64ToUInt64, UScalar.bv_not])

theorem u64ToUInt64_wrapping_add (x y : Std.U64) :
    u64ToUInt64 (core.num.U64.wrapping_add x y) = u64ToUInt64 x + u64ToUInt64 y :=
  u64ToUInt64_of_bv _ _ (by simp [u64ToUInt64])

theorem u64ToUInt64_wrapping_sub (x y : Std.U64) :
    u64ToUInt64 (core.num.U64.wrapping_sub x y) = u64ToUInt64 x - u64ToUInt64 y :=
  u64ToUInt64_of_bv _ _ (by simp [u64ToUInt64])

theorem u64ToUInt64_lt (x y : Std.U64) : u64ToUInt64 x < u64ToUInt64 y ↔ x.val < y.val := by
  rw [UInt64.lt_iff_toNat_lt, u64ToUInt64_toNat, u64ToUInt64_toNat]

theorem u64ToUInt64_le (x y : Std.U64) : u64ToUInt64 x ≤ u64ToUInt64 y ↔ x.val ≤ y.val := by
  rw [UInt64.le_iff_toNat_le, u64ToUInt64_toNat, u64ToUInt64_toNat]

theorem u32ToUInt32_and (x y : Std.U32) : u32ToUInt32 (x &&& y) = u32ToUInt32 x &&& u32ToUInt32 y :=
  u32ToUInt32_of_bv _ _ (by simp [u32ToUInt32, UScalar.bv_and])

theorem u32ToUInt32_or (x y : Std.U32) : u32ToUInt32 (x ||| y) = u32ToUInt32 x ||| u32ToUInt32 y :=
  u32ToUInt32_of_bv _ _ (by simp [u32ToUInt32, UScalar.bv_or])

theorem u32ToUInt32_xor (x y : Std.U32) : u32ToUInt32 (x ^^^ y) = u32ToUInt32 x ^^^ u32ToUInt32 y :=
  u32ToUInt32_of_bv _ _ (by simp [u32ToUInt32, UScalar.bv_xor])

theorem u64_cast_u32_eq (x : Std.U64) :
    u32ToUInt32 (UScalar.cast .U32 x) = (u64ToUInt64 x).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  show (UScalar.cast .U32 x).bv = x.bv.setWidth 32
  exact UScalar.cast_bv_eq .U32 x

theorem u32_cast_u64_eq (x : Std.U32) :
    u64ToUInt64 (UScalar.cast .U64 x) = (u32ToUInt32 x).toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  show (UScalar.cast .U64 x).bv = x.bv.setWidth 64
  exact UScalar.cast_bv_eq .U64 x

theorem u8_cast_u64_eq (x : Std.U8) :
    u64ToUInt64 (UScalar.cast .U64 x) = (u8ToUInt8 x).toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  show (UScalar.cast .U64 x).bv = x.bv.setWidth 64
  exact UScalar.cast_bv_eq .U64 x

theorem u64_cast_u8_eq (x : Std.U64) :
    u8ToUInt8 (UScalar.cast .U8 x) = (u64ToUInt64 x).toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq
  show (UScalar.cast .U8 x).bv = x.bv.setWidth 8
  exact UScalar.cast_bv_eq .U8 x

theorem u64_shl_u32_eq {a res : Std.U64} {sh : Std.U32} (h : a <<< sh = ok res) :
    sh.val < 64 ∧ u64ToUInt64 res = u64ToUInt64 a <<< (u32ToUInt32 sh).toUInt64 := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft] at h
  split at h
  · rename_i h64
    simp only [ok.injEq] at h; subst h
    refine ⟨h64, ?_⟩
    apply UInt64.eq_of_toBitVec_eq
    simp only [u64ToUInt64, u32ToUInt32, UInt64.toBitVec_shiftLeft]
    have hm : ((u32ToUInt32 sh).toUInt64.toBitVec.toNat) % 64 = sh.val := by
      show (sh.bv.setWidth 64).toNat % 64 = sh.val
      rw [BitVec.toNat_setWidth]
      have hlt2 : sh.bv.toNat < 2 ^ 64 := by have := sh.hBounds; omega
      rw [Nat.mod_eq_of_lt hlt2]; exact Nat.mod_eq_of_lt h64
    change a.bv.shiftLeft sh.val = a.bv <<< ((u32ToUInt32 sh).toUInt64.toBitVec.toNat % 64)
    rw [hm]; rfl
  · simp at h

theorem u64_shr_u32_eq {a res : Std.U64} {sh : Std.U32} (h : a >>> sh = ok res) :
    sh.val < 64 ∧ u64ToUInt64 res = u64ToUInt64 a >>> (u32ToUInt32 sh).toUInt64 := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight] at h
  split at h
  · rename_i h64
    simp only [ok.injEq] at h; subst h
    refine ⟨h64, ?_⟩
    apply UInt64.eq_of_toBitVec_eq
    simp only [u64ToUInt64, u32ToUInt32, UInt64.toBitVec_shiftRight]
    have hm : ((u32ToUInt32 sh).toUInt64.toBitVec.toNat) % 64 = sh.val := by
      show (sh.bv.setWidth 64).toNat % 64 = sh.val
      rw [BitVec.toNat_setWidth]
      have hlt2 : sh.bv.toNat < 2 ^ 64 := by have := sh.hBounds; omega
      rw [Nat.mod_eq_of_lt hlt2]; exact Nat.mod_eq_of_lt h64
    change a.bv.ushiftRight sh.val = a.bv >>> ((u32ToUInt32 sh).toUInt64.toBitVec.toNat % 64)
    rw [hm]; rfl
  · simp at h

theorem slice_index_ok {α : Type} {s : Slice α} {i : Std.Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : i.val < s.val.length ∧ s.val[i.val]? = some x := by
  change (match s.val[i.val]? with | none => fail Error.arrayOutOfBounds | some y => ok y) = ok x at h
  cases hg : s.val[i.val]? with
  | none => rw [hg] at h; simp at h
  | some y =>
      rw [hg] at h; simp only [ok.injEq] at h; subst h
      exact ⟨(List.getElem?_eq_some_iff.mp hg).1, rfl⟩

theorem vec_index_ok {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    i.val < v.val.length ∧ v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index] at h
  exact slice_index_ok h

theorem slice_update_ok {α : Type} {s s' : Slice α} {i : Std.Usize} {x : α}
    (h : Slice.update s i x = ok s') : i.val < s.val.length ∧ s'.val = s.val.set i.val x := by
  unfold Slice.update at h
  cases hg : s.val[i.val]? with
  | none => rw [hg] at h; simp at h
  | some y =>
      rw [hg] at h; simp only [ok.injEq] at h; subst h
      exact ⟨(List.getElem?_eq_some_iff.mp hg).1, by simp⟩

theorem vec_index_mut_ok {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    i.val < v.val.length ∧ v.val[i.val]? = some x ∧
    ∀ y, (back y).val = v.val.set i.val y := by
  unfold alloc.vec.Vec.index_mut at h
  dsimp only [core.slice.index.SliceIndexUsizeSlice] at h
  rcases ok_bind_elim h with ⟨⟨a, sback⟩, hp, hok⟩
  unfold core.slice.index.Usize.index_mut Slice.index_mut_usize at hp
  rcases ok_bind_elim hp with ⟨a', ha, hok1⟩
  have ⟨hlt, hg⟩ := slice_index_ok ha
  simp only [ok.injEq, Prod.mk.injEq] at hok1
  rcases hok1 with ⟨rfl, rfl⟩
  simp only [Pure.pure, ok.injEq, Prod.mk.injEq] at hok
  rcases hok with ⟨rfl, rfl⟩
  exact ⟨hlt, hg, fun y => by simp [Slice.set, Slice.setAtNat, alloc.vec.Vec.val]⟩

theorem vec_push_ok {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · simp only [ok.injEq] at h; subst h; simp [List.concat_eq_append]
  · simp at h

theorem vec_from_elem_ok {α : Type} {cl : core.clone.Clone α} {x : α} {n : Std.Usize}
    {v : alloc.vec.Vec α} (hCl : cl.clone x = ok x)
    (h : alloc.vec.from_elem_global cl x n = ok v) : v.val = List.replicate n.val x := by
  have hs := alloc.vec.from_elem_global_spec cl x n hCl
  rw [h, WP.spec_ok] at hs
  exact hs.1

theorem uscalar_add_ok {ty : UScalarTy} {a b c : UScalar ty} (h : a + b = ok c) :
    c.val = a.val + b.val := by
  by_cases hle : a.val + b.val ≤ UScalar.max ty
  · have hs := UScalar.add_spec (x := a) (y := b) hle
    rw [h, WP.spec_ok] at hs; exact hs
  · simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt] at h
    split at h
    · rename_i hok
      simp only [UScalar.check_bounds, decide_eq_true_eq] at hok
      change a.val + b.val < 2 ^ ty.numBits at hok
      simp only [UScalar.max] at hle
      exfalso; omega
    · simp at h

theorem uscalar_sub_ok {ty : UScalarTy} {a b c : UScalar ty} (h : a - b = ok c) :
    b.val ≤ a.val ∧ c.val = a.val - b.val := by
  simp only [HSub.hSub, UScalar.sub] at h
  split at h
  · simp at h
  · rename_i hge
    simp only [ok.injEq] at h; subst h
    have hle : b.val ≤ a.val := by omega
    refine ⟨hle, ?_⟩
    change (BitVec.ofNat ty.numBits (a.val - b.val)).toNat = a.val - b.val
    rw [BitVec.toNat_ofNat]
    have ha := a.hBounds
    exact Nat.mod_eq_of_lt (by omega)

theorem uscalar_mul_ok {ty : UScalarTy} {a b c : UScalar ty} (h : a * b = ok c) :
    c.val = a.val * b.val := by
  by_cases hle : a.val * b.val ≤ UScalar.max ty
  · have hs := UScalar.mul_spec (x := a) (y := b) hle
    rw [h, WP.spec_ok] at hs; exact hs
  · simp only [HMul.hMul, UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt] at h
    split at h
    · rename_i hok
      simp only [UScalar.check_bounds, decide_eq_true_eq] at hok
      change a.val * b.val < 2 ^ ty.numBits at hok
      simp only [UScalar.max] at hle
      exfalso; omega
    · simp at h

theorem uscalar_rem_ok {ty : UScalarTy} {a b c : UScalar ty} (h : a % b = ok c) :
    b.val ≠ 0 ∧ c.val = a.val % b.val := by
  simp only [HMod.hMod, UScalar.rem] at h
  split at h
  · rename_i hnz
    simp only [ok.injEq] at h; subst h
    have hne : b.val ≠ 0 := by simpa using hnz
    exact ⟨hne, BitVec.toNat_umod⟩
  · simp at h

theorem uscalar_lt_iff {ty : UScalarTy} (a b : UScalar ty) : (a < b) ↔ (a.val < b.val) :=
  Iff.rfl

theorem uscalar_le_iff {ty : UScalarTy} (a b : UScalar ty) : (a ≤ b) ↔ (a.val ≤ b.val) :=
  Iff.rfl

theorem uscalar_eq_iff {ty : UScalarTy} (a b : UScalar ty) : (a = b) ↔ (a.val = b.val) :=
  ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩

theorem uscalar_bne_true {ty : UScalarTy} {a b : UScalar ty} (h : (a != b) = true) :
    a.val ≠ b.val :=
  fun he => by have : a = b := UScalar.eq_of_val_eq he; simp [this] at h

theorem uscalar_bne_false {ty : UScalarTy} {a b : UScalar ty} (h : ¬((a != b) = true)) :
    a.val = b.val := by
  cases hc : (a == b) with
  | true => exact congrArg UScalar.val (beq_iff_eq.mp hc)
  | false => simp [bne, hc] at h

theorem slice_len_val {α : Type} (s : Slice α) : (Slice.len s).val = s.val.length := rfl
theorem vec_len_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := rfl
theorem vec_deref_eq {α : Type} (v : alloc.vec.Vec α) : alloc.vec.Vec.deref v = v.slice := by
  cases v with | mk s => simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
@[simp] theorem vec_slice_val {α : Type} (v : alloc.vec.Vec α) : v.slice.val = v.val := rfl

/-! ## 3. Type, Operator, and Expression Semantics Refinement -/

private theorem isize_val_eq_iff (a b : Std.Isize) : (a = b) ↔ (a.val = b.val) :=
  ⟨fun h => by rw [h], fun h => IScalar.eq_of_val_eq h⟩

private def intTyTag : IntTy → Nat
  | .u8 => 0 | .i8 => 1 | .u16 => 2 | .i16 => 3
  | .u32 => 4 | .i32 => 5 | .u64 => 6 | .i64 => 7

private theorem intTyTag_inj {x y : IntTy} (h : intTyTag x = intTyTag y) : x = y := by
  cases x <;> cases y <;> simp [intTyTag] at h <;> rfl

private theorem intTy_disc_val (a : magnetite_ir_v2.IntTy) :
    (a.read_discriminant).val = Int.ofNat (intTyTag (liftIntTy a)) := by
  cases a <;> simp [magnetite_ir_v2.IntTy.read_discriminant, intTyTag, liftIntTy]

theorem intTy_eq_spec (a b : magnetite_ir_v2.IntTy) :
    magnetite_ir_v2.IntTy.Insts.CoreCmpPartialEqIntTy.eq a b = ok (liftIntTy a == liftIntTy b) := by
  unfold magnetite_ir_v2.IntTy.Insts.CoreCmpPartialEqIntTy.eq
  dsimp only; congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, beq_iff_eq, isize_val_eq_iff, intTy_disc_val, intTy_disc_val]
  exact ⟨fun h => intTyTag_inj (Int.ofNat.inj h), fun h => by rw [h]⟩

theorem intTy_ne_spec (a b : magnetite_ir_v2.IntTy) :
    core.cmp.PartialEq.ne.trait_default magnetite_ir_v2.IntTy.Insts.CoreCmpPartialEqIntTy a b =
      ok (liftIntTy a != liftIntTy b) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, intTy_eq_spec, bne]
  cases liftIntTy a == liftIntTy b <;> simp

private def binOpV2Tag : BinOpV2 → Nat
  | .add => 0 | .sub => 1 | .and => 2 | .or => 3 | .xor => 4
  | .shl => 5 | .shrU => 6 | .shrS => 7 | .eq => 8 | .ne => 9
  | .ltU => 10 | .leU => 11 | .gtU => 12 | .geU => 13
  | .ltS => 14 | .leS => 15 | .gtS => 16 | .geS => 17

private def binOpV2OfTag : Nat → BinOpV2
  | 0 => .add | 1 => .sub | 2 => .and | 3 => .or | 4 => .xor
  | 5 => .shl | 6 => .shrU | 7 => .shrS | 8 => .eq | 9 => .ne
  | 10 => .ltU | 11 => .leU | 12 => .gtU | 13 => .geU
  | 14 => .ltS | 15 => .leS | 16 => .gtS | _ => .geS

private theorem binOpV2_ofTag_tag (x : BinOpV2) : binOpV2OfTag (binOpV2Tag x) = x := by
  cases x <;> rfl

private theorem binOpV2Tag_inj {x y : BinOpV2} (h : binOpV2Tag x = binOpV2Tag y) : x = y := by
  have := congrArg binOpV2OfTag h
  rwa [binOpV2_ofTag_tag, binOpV2_ofTag_tag] at this

private theorem binOpV2_disc_val (a : magnetite_ir_v2.BinOpV2) :
    (a.read_discriminant).val = Int.ofNat (binOpV2Tag (liftBinOpV2 a)) := by
  cases a <;> simp [magnetite_ir_v2.BinOpV2.read_discriminant, binOpV2Tag, liftBinOpV2]

theorem binOpV2_eq_spec (a b : magnetite_ir_v2.BinOpV2) :
    magnetite_ir_v2.BinOpV2.Insts.CoreCmpPartialEqBinOpV2.eq a b = ok (liftBinOpV2 a == liftBinOpV2 b) := by
  unfold magnetite_ir_v2.BinOpV2.Insts.CoreCmpPartialEqBinOpV2.eq
  dsimp only; congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, beq_iff_eq, isize_val_eq_iff, binOpV2_disc_val, binOpV2_disc_val]
  exact ⟨fun h => binOpV2Tag_inj (Int.ofNat.inj h), fun h => by rw [h]⟩

private def castOpTag : CastOp → Nat
  | .zext => 0 | .sext => 1 | .trunc => 2 | .bitcast => 3

private theorem castOp_disc_val (a : magnetite_ir_v2.CastOp) :
    (a.read_discriminant).val = Int.ofNat (castOpTag (liftCastOp a)) := by
  cases a <;> simp [magnetite_ir_v2.CastOp.read_discriminant, castOpTag, liftCastOp]

theorem castOp_eq_spec (a b : magnetite_ir_v2.CastOp) :
    magnetite_ir_v2.CastOp.Insts.CoreCmpPartialEqCastOp.eq a b = ok (liftCastOp a == liftCastOp b) := by
  unfold magnetite_ir_v2.CastOp.Insts.CoreCmpPartialEqCastOp.eq
  dsimp only; congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, beq_iff_eq, isize_val_eq_iff, castOp_disc_val, castOp_disc_val]
  constructor
  · intro h; have h' := Int.ofNat.inj h
    cases a <;> cases b <;> simp [castOpTag, liftCastOp] at h' ⊢
  · intro h; rw [h]

private def memWidthTag : MemWidth → Nat
  | .byte => 0 | .half => 1 | .word => 2 | .dword => 3

private theorem memWidth_disc_val (a : magnetite_ir_v2.MemWidth) :
    (a.read_discriminant).val = Int.ofNat (memWidthTag (liftMemWidth a)) := by
  cases a <;> simp [magnetite_ir_v2.MemWidth.read_discriminant, memWidthTag, liftMemWidth]

theorem memWidth_eq_spec (a b : magnetite_ir_v2.MemWidth) :
    magnetite_ir_v2.MemWidth.Insts.CoreCmpPartialEqMemWidth.eq a b = ok (liftMemWidth a == liftMemWidth b) := by
  unfold magnetite_ir_v2.MemWidth.Insts.CoreCmpPartialEqMemWidth.eq
  dsimp only; congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, beq_iff_eq, isize_val_eq_iff, memWidth_disc_val, memWidth_disc_val]
  constructor
  · intro h; have h' := Int.ofNat.inj h
    cases a <;> cases b <;> simp [memWidthTag, liftMemWidth] at h' ⊢
  · intro h; rw [h]

theorem intTy_bit_width_spec (ty : magnetite_ir_v2.IntTy) :
    ∃ r, magnetite_ir_v2.IntTy.bit_width ty = ok r ∧ r.val = (liftIntTy ty).bitWidth := by
  cases ty <;> exact ⟨_, rfl, rfl⟩

theorem intTy_is_64_spec (ty : magnetite_ir_v2.IntTy) :
    magnetite_ir_v2.IntTy.is_64 ty = ok (liftIntTy ty).is64 := by
  cases ty <;> rfl

theorem intTy_mask_spec (ty : magnetite_ir_v2.IntTy) :
    ∃ r, magnetite_ir_v2.IntTy.mask ty = ok r ∧ u64ToUInt64 r = (liftIntTy ty).mask := by
  cases ty <;> refine ⟨_, rfl, u64ToUInt64_of_bv _ _ rfl⟩

theorem intTy_sign_bit_spec (ty : magnetite_ir_v2.IntTy) :
    ∃ r, magnetite_ir_v2.IntTy.sign_bit ty = ok r ∧ u64ToUInt64 r = (liftIntTy ty).signBit := by
  cases ty <;> refine ⟨_, rfl, u64ToUInt64_of_bv _ _ rfl⟩

theorem intTy_shift_mask_spec (ty : magnetite_ir_v2.IntTy) :
    ∃ r, magnetite_ir_v2.IntTy.shift_mask ty = ok r ∧ u32ToUInt32 r = (liftIntTy ty).shiftMask := by
  cases ty <;> refine ⟨_, rfl, u32ToUInt32_of_bv _ _ rfl⟩

theorem binOpV2_is_comparison_spec (op : magnetite_ir_v2.BinOpV2) :
    magnetite_ir_v2.BinOpV2.is_comparison op = ok (liftBinOpV2 op).isComparison := by
  cases op <;> rfl

theorem binOpV2_result_ty_spec (op : magnetite_ir_v2.BinOpV2) (opTy : magnetite_ir_v2.IntTy) :
    ∃ r, magnetite_ir_v2.BinOpV2.result_ty op opTy = ok r ∧ liftIntTy r = (liftBinOpV2 op).resultTy (liftIntTy opTy) := by
  refine ⟨if (liftBinOpV2 op).isComparison then .U32 else opTy, ?_, ?_⟩
  · unfold magnetite_ir_v2.BinOpV2.result_ty
    rw [binOpV2_is_comparison_spec]; simp only [bind_ok]
    cases (liftBinOpV2 op).isComparison <;> rfl
  · unfold BinOpV2.resultTy; cases (liftBinOpV2 op).isComparison <;> rfl

theorem memWidth_bytes_spec (w : magnetite_ir_v2.MemWidth) :
    ∃ r, magnetite_ir_v2.MemWidth.bytes w = ok r ∧ r.val = (liftMemWidth w).bytes := by
  cases w <;> exact ⟨_, rfl, rfl⟩

theorem memWidth_bits_spec (w : magnetite_ir_v2.MemWidth) :
    ∃ r, magnetite_ir_v2.MemWidth.bits w = ok r ∧ r.val = (liftMemWidth w).bits := by
  cases w <;> exact ⟨_, rfl, rfl⟩

theorem memWidth_as_int_ty_spec (w : magnetite_ir_v2.MemWidth) :
    ∃ r, magnetite_ir_v2.MemWidth.as_int_ty w = ok r ∧ liftIntTy r = (liftMemWidth w).asIntTy := by
  cases w <;> exact ⟨_, rfl, rfl⟩

theorem mask_val_spec (ty : magnetite_ir_v2.IntTy) (val : Std.U64) :
    ∃ r, magnetite_ir_v2.mask_val ty val = ok r ∧ u64ToUInt64 r = maskVal (liftIntTy ty) (u64ToUInt64 val) := by
  rcases intTy_mask_spec ty with ⟨m, hm, hmeq⟩
  refine ⟨val &&& m, ?_, ?_⟩
  · unfold magnetite_ir_v2.mask_val; rw [hm]; simp only [bind_ok]
  · rw [u64ToUInt64_and, hmeq]; rfl

theorem sext_to_u64_spec (ty : magnetite_ir_v2.IntTy) (val : Std.U64) :
    ∃ r, magnetite_ir_v2.sext_to_u64 ty val = ok r ∧ u64ToUInt64 r = sextToU64 (liftIntTy ty) (u64ToUInt64 val) := by
  rcases intTy_mask_spec ty with ⟨m, hm, hmeq⟩
  rcases intTy_sign_bit_spec ty with ⟨sb, hsb, hsbeq⟩
  unfold magnetite_ir_v2.sext_to_u64 sextToU64
  rw [hm, hsb]; simp only [lift, bind_ok]
  have hcond : (((val &&& m) &&& sb) != 0#u64) = (((u64ToUInt64 val &&& (liftIntTy ty).mask) &&& (liftIntTy ty).signBit) != 0) := by
    rw [← hmeq, ← hsbeq, ← u64ToUInt64_and, ← u64ToUInt64_and]
    cases h : ((val &&& m) &&& sb == 0#u64) with
    | true =>
        have heq : (val &&& m) &&& sb = 0#u64 := beq_iff_eq.mp h
        rw [heq]; rfl
    | false =>
        have hne : (val &&& m) &&& sb ≠ 0#u64 := by intro he; rw [he] at h; cases h
        have hne' : u64ToUInt64 ((val &&& m) &&& sb) ≠ 0 := by
          intro he; apply hne; exact u64ToUInt64_inj.mp (he.trans (u64ToUInt64_of_bv 0#u64 0 rfl).symm)
        simp [bne, beq_false_of_ne hne, beq_false_of_ne hne']
  rw [hcond]
  split
  · refine ⟨(val &&& m) ||| (~~~ m), rfl, ?_⟩
    rw [u64ToUInt64_or, u64ToUInt64_and, u64ToUInt64_complement, hmeq]
  · refine ⟨val &&& m, rfl, ?_⟩
    rw [u64ToUInt64_and, hmeq]

theorem signed_lt_spec (ty : magnetite_ir_v2.IntTy) (a b : Std.U64) :
    magnetite_ir_v2.signed_lt ty a b = ok (signedLt (liftIntTy ty) (u64ToUInt64 a) (u64ToUInt64 b)) := by
  rcases intTy_mask_spec ty with ⟨m, hm, hmeq⟩
  rcases intTy_sign_bit_spec ty with ⟨sb, hsb, hsbeq⟩
  unfold magnetite_ir_v2.signed_lt signedLt
  rw [hsb, hm]; simp only [lift, bind_ok, ok.injEq]
  rw [← hmeq, ← hsbeq, ← u64ToUInt64_and, ← u64ToUInt64_and, ← u64ToUInt64_xor, ← u64ToUInt64_xor]
  simp only [decide_eq_decide]
  exact (u64ToUInt64_lt _ _).symm

theorem shr_s_val_spec (ty : magnetite_ir_v2.IntTy) (a b r : Std.U64)
    (h : magnetite_ir_v2.shr_s_val ty a b = ok r) :
    u64ToUInt64 r = shrSVal (liftIntTy ty) (u64ToUInt64 a) (u64ToUInt64 b) := by
  rcases intTy_shift_mask_spec ty with ⟨sm, hsm, hsmeq⟩
  rcases sext_to_u64_spec ty a with ⟨s, hs, hseq⟩
  rcases intTy_mask_spec ty with ⟨m, hm, hmeq⟩
  unfold magnetite_ir_v2.shr_s_val at h
  rw [hsm, hs] at h
  simp only [lift, bind_ok] at h
  have hshEq : u32ToUInt32 (UScalar.cast .U32 b &&& sm) = (u64ToUInt64 b).toUInt32 &&& (liftIntTy ty).shiftMask := by
    rw [u32ToUInt32_and, u64_cast_u32_eq, hsmeq]
  have hshZero : ((UScalar.cast .U32 b &&& sm) = 0#u32) ↔
      (((u64ToUInt64 b).toUInt32 &&& (liftIntTy ty).shiftMask).toUInt64 = 0) := by
    rw [← hshEq]
    constructor
    · intro hz; rw [hz]; rfl
    · intro hz
      apply u32ToUInt32_inj.mp
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      have htn := congrArg UInt64.toNat hz
      have hcast : (u32ToUInt32 (UScalar.cast .U32 b &&& sm)).toUInt64.toNat =
          (u32ToUInt32 (UScalar.cast .U32 b &&& sm)).toNat := UInt32.toNat_toUInt64 _
      rw [hcast] at htn; exact htn
  unfold shrSVal; dsimp only
  split at h
  · rename_i hz
    rw [hm] at h; simp only [bind_ok, ok.injEq] at h; subst h
    have hz' : (((u64ToUInt64 b).toUInt32 &&& (liftIntTy ty).shiftMask).toUInt64 == 0) = true :=
      beq_iff_eq.mpr (hshZero.mp hz)
    simp only [hz', ↓reduceIte, u64ToUInt64_and, hseq, hmeq]
  · rename_i hnz
    have hnz' : (((u64ToUInt64 b).toUInt32 &&& (liftIntTy ty).shiftMask).toUInt64 == 0) = false :=
      beq_false_of_ne (fun hc => hnz (hshZero.mpr hc))
    simp only [hnz', Bool.false_eq_true, ↓reduceIte]
    have hsbEq : ((s &&& 9223372036854775808#u64) != 0#u64) = ((u64ToUInt64 s &&& 0x8000000000000000) != 0) := by
      have hconst : u64ToUInt64 9223372036854775808#u64 = 0x8000000000000000 := u64ToUInt64_of_bv _ _ rfl
      rw [← hconst, ← u64ToUInt64_and]
      cases hc : (s &&& 9223372036854775808#u64 == 0#u64) with
      | true => rw [beq_iff_eq.mp hc]; rfl
      | false =>
          have hne : s &&& 9223372036854775808#u64 ≠ 0#u64 := by intro he; rw [he] at hc; cases hc
          have hne' : u64ToUInt64 (s &&& 9223372036854775808#u64) ≠ 0 := by
            intro he; exact hne (u64ToUInt64_inj.mp (he.trans (u64ToUInt64_of_bv 0#u64 0 rfl).symm))
          simp [bne, beq_false_of_ne hne, beq_false_of_ne hne']
    rw [← hseq, ← hsbEq]
    split at h
    · rename_i hneg
      simp only [hneg, ↓reduceIte]
      rcases ok_bind_elim h with ⟨shifted, hSh, h1⟩
      rcases ok_bind_elim h1 with ⟨fsh, hSub, h2⟩
      rcases ok_bind_elim h2 with ⟨fill, hFill, h3⟩
      rw [hm] at h3; simp only [bind_ok, ok.injEq] at h3; subst h3
      have ⟨hlt64, hShEq⟩ := u64_shr_u32_eq hSh
      have ⟨_, hSubVal⟩ := uscalar_sub_ok hSub
      have ⟨_, hFillEq⟩ := u64_shl_u32_eq hFill
      have hSubU64 : (u32ToUInt32 fsh).toUInt64 = 64 - ((u64ToUInt64 b).toUInt32 &&& (liftIntTy ty).shiftMask).toUInt64 := by
        rw [← hshEq]
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        show (u32ToUInt32 fsh).toUInt64.toNat =
          (64 - (u32ToUInt32 (UScalar.cast .U32 b &&& sm)).toUInt64).toNat
        have hlv : (u32ToUInt32 fsh).toUInt64.toNat = fsh.val := UInt32.toNat_toUInt64 _
        have hrv : (u32ToUInt32 (UScalar.cast .U32 b &&& sm)).toUInt64.toNat = (UScalar.cast .U32 b &&& sm).val :=
          UInt32.toNat_toUInt64 _
        rw [hlv, hSubVal, UInt64.toNat_sub_of_le]
        · rw [hrv]; rfl
        · rw [UInt64.le_iff_toNat_le, hrv]; exact Nat.le_of_lt hlt64
      have hNot0 : u64ToUInt64 (~~~ 0#u64) = 0xFFFFFFFFFFFFFFFF := u64ToUInt64_of_bv _ _ rfl
      rw [u64ToUInt64_and, u64ToUInt64_or, hShEq, hFillEq, hNot0, hSubU64, hshEq, hmeq]
    · rename_i hpos
      have hposF : ((s &&& 9223372036854775808#u64) != 0#u64) = false := Bool.eq_false_iff.mpr hpos
      simp only [hposF, Bool.false_eq_true, ↓reduceIte]
      rcases ok_bind_elim h with ⟨shifted, hSh, h1⟩
      rw [hm] at h1; simp only [bind_ok, ok.injEq] at h1; subst h1
      have ⟨_, hShEq⟩ := u64_shr_u32_eq hSh
      rw [u64ToUInt64_and, hShEq, hshEq, hmeq]

theorem eval_binop_v2_spec (op : magnetite_ir_v2.BinOpV2) (opTy : magnetite_ir_v2.IntTy)
    (lhs rhs r : Std.U64) (h : magnetite_ir_v2.eval_binop_v2 op opTy lhs rhs = ok r) :
    u64ToUInt64 r = evalBinOpV2 (liftBinOpV2 op) (liftIntTy opTy) (u64ToUInt64 lhs) (u64ToUInt64 rhs) := by
  rcases mask_val_spec opTy lhs with ⟨a, ha, haeq⟩
  rcases mask_val_spec opTy rhs with ⟨b, hb, hbeq⟩
  rcases intTy_shift_mask_spec opTy with ⟨sm, hsm, hsmeq⟩
  unfold magnetite_ir_v2.eval_binop_v2 at h
  rw [ha, hb, hsm] at h; simp only [lift, bind_ok] at h
  have hshEq : u32ToUInt32 (UScalar.cast .U32 b &&& sm) =
      (maskVal (liftIntTy opTy) (u64ToUInt64 rhs)).toUInt32 &&& (liftIntTy opTy).shiftMask := by
    rw [u32ToUInt32_and, u64_cast_u32_eq, hbeq, hsmeq]
  have h1 : u64ToUInt64 1#u64 = 1 := u64ToUInt64_of_bv _ _ rfl
  have h0 : u64ToUInt64 0#u64 = 0 := u64ToUInt64_of_bv _ _ rfl
  cases op with
  | Add =>
      dsimp only at h
      rcases mask_val_spec opTy (core.num.U64.wrapping_add a b) with ⟨res, hres, hreseq⟩
      rw [hres] at h; simp only [ok.injEq] at h; subst h
      rw [hreseq, u64ToUInt64_wrapping_add, haeq, hbeq]; rfl
  | Sub =>
      dsimp only at h
      rcases mask_val_spec opTy (core.num.U64.wrapping_sub a b) with ⟨res, hres, hreseq⟩
      rw [hres] at h; simp only [ok.injEq] at h; subst h
      rw [hreseq, u64ToUInt64_wrapping_sub, haeq, hbeq]; rfl
  | And => dsimp only at h; simp only [ok.injEq] at h; subst h; rw [u64ToUInt64_and, haeq, hbeq]; rfl
  | Or  => dsimp only at h; simp only [ok.injEq] at h; subst h; rw [u64ToUInt64_or, haeq, hbeq]; rfl
  | Xor => dsimp only at h; simp only [ok.injEq] at h; subst h; rw [u64ToUInt64_xor, haeq, hbeq]; rfl
  | Shl =>
      dsimp only at h
      rcases ok_bind_elim h with ⟨s, hs, hm⟩
      rcases mask_val_spec opTy s with ⟨res, hres, hreseq⟩
      rw [hres] at hm; simp only [ok.injEq] at hm; subst hm
      have ⟨_, hsEq⟩ := u64_shl_u32_eq hs
      rw [hreseq, hsEq, haeq, hshEq]; rfl
  | ShrU =>
      dsimp only at h
      rcases ok_bind_elim h with ⟨s, hs, hm⟩
      rcases mask_val_spec opTy s with ⟨res, hres, hreseq⟩
      rw [hres] at hm; simp only [ok.injEq] at hm; subst hm
      have ⟨_, hsEq⟩ := u64_shr_u32_eq hs
      rw [hreseq, hsEq, haeq, hshEq]; rfl
  | ShrS =>
      dsimp only at h
      have hss := shr_s_val_spec opTy a b r h
      rw [hss, haeq, hbeq]; rfl
  | Eq =>
      dsimp only at h
      unfold liftBinOpV2 evalBinOpV2; dsimp only; rw [← haeq, ← hbeq]
      split at h <;> (simp only [ok.injEq] at h; subst h)
      · rename_i heq; subst heq; simp [h1]
      · rename_i hne; simp [h0, show u64ToUInt64 a ≠ u64ToUInt64 b from fun hc => hne (u64ToUInt64_inj.mp hc)]
  | Ne =>
      dsimp only at h
      unfold liftBinOpV2 evalBinOpV2; dsimp only; rw [← haeq, ← hbeq]
      split at h <;> (simp only [ok.injEq] at h; subst h)
      · rename_i hne
        have hne' : u64ToUInt64 a ≠ u64ToUInt64 b := fun hc => by
          have := u64ToUInt64_inj.mp hc; subst this; simp at hne
        simp [h1, hne']
      · rename_i heq
        have heq' : a = b := by
          cases hcmp : (a == b) with
          | true => exact beq_iff_eq.mp hcmp
          | false => simp [bne, hcmp] at heq
        subst heq'; simp [h0]
  | LtU =>
      dsimp only at h
      unfold liftBinOpV2 evalBinOpV2; dsimp only; rw [← haeq, ← hbeq]
      split at h <;> (simp only [ok.injEq] at h; subst h)
      · rename_i hlt; simp [h1, (u64ToUInt64_lt a b).mpr hlt]
      · rename_i hge; simp [h0, show ¬(u64ToUInt64 a < u64ToUInt64 b) from fun hc => hge ((u64ToUInt64_lt a b).mp hc)]
  | LeU =>
      dsimp only at h
      unfold liftBinOpV2 evalBinOpV2; dsimp only; rw [← haeq, ← hbeq]
      split at h <;> (simp only [ok.injEq] at h; subst h)
      · rename_i hle; simp [h1, (u64ToUInt64_le a b).mpr hle]
      · rename_i hgt; simp [h0, show ¬(u64ToUInt64 a ≤ u64ToUInt64 b) from fun hc => hgt ((u64ToUInt64_le a b).mp hc)]
  | GtU =>
      dsimp only at h
      unfold liftBinOpV2 evalBinOpV2; dsimp only; rw [← haeq, ← hbeq]
      split at h <;> (simp only [ok.injEq] at h; subst h)
      · rename_i hgt; simp [h1, (u64ToUInt64_lt b a).mpr hgt]
      · rename_i hle; simp [h0, show ¬(u64ToUInt64 b < u64ToUInt64 a) from fun hc => hle ((u64ToUInt64_lt b a).mp hc)]
  | GeU =>
      dsimp only at h
      unfold liftBinOpV2 evalBinOpV2; dsimp only; rw [← haeq, ← hbeq]
      split at h <;> (simp only [ok.injEq] at h; subst h)
      · rename_i hge; simp [h1, (u64ToUInt64_le b a).mpr hge]
      · rename_i hlt; simp [h0, show ¬(u64ToUInt64 b ≤ u64ToUInt64 a) from fun hc => hlt ((u64ToUInt64_le b a).mp hc)]
  | LtS =>
      dsimp only at h; rw [signed_lt_spec] at h; simp only [bind_ok] at h
      unfold liftBinOpV2 evalBinOpV2; dsimp only; rw [← haeq, ← hbeq]
      split at h
      · simp only [ok.injEq] at h; subst h; simp_all
      · simp only [ok.injEq] at h; subst h; simp_all
  | LeS =>
      dsimp only at h; rw [signed_lt_spec] at h; simp only [bind_ok] at h
      unfold liftBinOpV2 evalBinOpV2; dsimp only; rw [← haeq, ← hbeq]
      split at h
      · simp only [ok.injEq] at h; subst h; simp_all
      · simp only [ok.injEq] at h; subst h; simp_all
  | GtS =>
      dsimp only at h; rw [signed_lt_spec] at h; simp only [bind_ok] at h
      unfold liftBinOpV2 evalBinOpV2; dsimp only; rw [← haeq, ← hbeq]
      split at h
      · simp only [ok.injEq] at h; subst h; simp_all
      · simp only [ok.injEq] at h; subst h; simp_all
  | GeS =>
      dsimp only at h; rw [signed_lt_spec] at h; simp only [bind_ok] at h
      unfold liftBinOpV2 evalBinOpV2; dsimp only; rw [← haeq, ← hbeq]
      split at h
      · simp only [ok.injEq] at h; subst h; simp_all
      · simp only [ok.injEq] at h; subst h; simp_all

theorem eval_cast_v2_spec (op : magnetite_ir_v2.CastOp) (srcTy dstTy : magnetite_ir_v2.IntTy)
    (val r : Std.U64) (h : magnetite_ir_v2.eval_cast_v2 op srcTy dstTy val = ok r) :
    u64ToUInt64 r = evalCastV2 (liftCastOp op) (liftIntTy srcTy) (liftIntTy dstTy) (u64ToUInt64 val) := by
  unfold magnetite_ir_v2.eval_cast_v2 at h
  cases op with
  | ZExt =>
      dsimp only at h
      rcases mask_val_spec srcTy val with ⟨a, ha, haeq⟩
      rcases mask_val_spec dstTy a with ⟨b, hb, hbeq⟩
      rw [ha] at h; simp only [bind_ok] at h; rw [hb] at h; simp only [ok.injEq] at h; subst h
      rw [hbeq, haeq]; rfl
  | SExt =>
      dsimp only at h
      rcases sext_to_u64_spec srcTy val with ⟨a, ha, haeq⟩
      rcases mask_val_spec dstTy a with ⟨b, hb, hbeq⟩
      rw [ha] at h; simp only [bind_ok] at h; rw [hb] at h; simp only [ok.injEq] at h; subst h
      rw [hbeq, haeq]; rfl
  | Trunc =>
      dsimp only at h
      rcases mask_val_spec dstTy val with ⟨b, hb, hbeq⟩
      rw [hb] at h; simp only [ok.injEq] at h; subst h; rw [hbeq]; rfl
  | Bitcast =>
      dsimp only at h
      rcases mask_val_spec dstTy val with ⟨b, hb, hbeq⟩
      rw [hb] at h; simp only [ok.injEq] at h; subst h; rw [hbeq]; rfl

theorem cast_op_valid_spec (op : magnetite_ir_v2.CastOp) (srcTy dstTy : magnetite_ir_v2.IntTy) :
    magnetite_ir_v2.cast_op_valid op srcTy dstTy =
      ok (castOpValid (liftCastOp op) (liftIntTy srcTy) (liftIntTy dstTy)) := by
  rcases intTy_bit_width_spec srcTy with ⟨sw, hsw, hsweq⟩
  rcases intTy_bit_width_spec dstTy with ⟨dw, hdw, hdweq⟩
  unfold magnetite_ir_v2.cast_op_valid castOpValid
  cases op <;> simp only [hsw, hdw, bind_ok, liftCastOp] <;>
    congr 1 <;> simp only [← hsweq, ← hdweq, uscalar_lt_iff,
      uscalar_eq_iff, GT.gt]

/-! ## 4. Validator Refinement (`magnetite_ir_v2.validate_v2_module` → `validateModuleV2`) -/

theorem list_drop_cons {α : Type} {xs : List α} {i : Nat} {x : α} (h : xs[i]? = some x) :
    xs.drop i = x :: xs.drop (i + 1) := by
  rcases List.getElem?_eq_some_iff.mp h with ⟨hlt, hget⟩
  rw [List.drop_eq_getElem_cons hlt, hget]

theorem u32_cast_usize_val (x : Std.U32) : (UScalar.cast .Usize x).val = x.val :=
  U32.cast_Usize_val_eq x

theorem usize_cast_u32_val {x : Std.Usize} (h : x.val < 2 ^ 32) :
    (UScalar.cast .U32 x).val = x.val := by
  show (UScalar.cast .U32 x).bv.toNat = x.val
  rw [UScalar.cast_bv_eq .U32 x, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt h

theorem try_branch_err_from_residual {β ε : Type} (e : ε) (out : β) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β
      (core.convert.FromSame ε) (core.result.Result.Err e) ≠ ok (core.result.Result.Ok out) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

theorem try_branch_err_from_residual_err {β ε : Type} (e1 e2 : ε) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β
      (core.convert.FromSame ε) (core.result.Result.Err e1) = ok (core.result.Result.Err e2) →
    e1 = e2 := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

private theorem mem_load_le_ne_trapped (mem : Slice Std.U8) (addr : Std.U32)
    (width : magnetite_ir_v2.MemWidth) :
    magnetite_ir_v2.mem_load_le mem addr width ≠ ok (.Err .Trapped) := by
  intro h; unfold magnetite_ir_v2.mem_load_le at h
  rcases ok_bind_elim h with ⟨n, _, h1⟩
  rcases ok_bind_elim h1 with ⟨r, _, h2⟩
  split at h2
  · simp at h2
  · simp only [lift, bind_ok] at h2
    split at h2
    · simp at h2
    · rcases ok_bind_elim h2 with ⟨i3, _, h3⟩
      split at h3
      · simp at h3
      · rcases ok_bind_elim h3 with ⟨_, _, h4⟩; simp at h4

private theorem mem_store_le_ne_trapped (mem : Slice Std.U8) (addr : Std.U32)
    (width : magnetite_ir_v2.MemWidth) (val : Std.U64) (s1 : Slice Std.U8) :
    magnetite_ir_v2.mem_store_le mem addr width val ≠ ok (.Err .Trapped, s1) := by
  intro h; unfold magnetite_ir_v2.mem_store_le at h
  rcases ok_bind_elim h with ⟨n, _, h1⟩
  rcases ok_bind_elim h1 with ⟨r, _, h2⟩
  split at h2
  · simp at h2
  · simp only [lift, bind_ok] at h2
    split at h2
    · simp at h2
    · rcases ok_bind_elim h2 with ⟨i3, _, h3⟩
      split at h3
      · simp at h3
      · rcases ok_bind_elim h3 with ⟨_, _, h4⟩; simp at h4

private theorem bind_params_at_ne_trapped (vts : Slice magnetite_ir_v2.IntTy)
    (params : Slice Std.U32) (vals : Slice Std.U64) :
    ∀ (k : Nat) (i : Std.Usize) (env : alloc.vec.Vec Std.U64),
      params.val.length - i.val = k →
      magnetite_ir_v2.bind_params_at vts params vals i env ≠ ok (.Err .Trapped)
  | 0, i, env, hk, h => by
      rw [magnetite_ir_v2.bind_params_at] at h
      have hge : i ≥ Slice.len params := by show (Slice.len params).val ≤ i.val; rw [slice_len_val]; omega
      simp [hge] at h
  | k + 1, i, env, hk, h => by
      rw [magnetite_ir_v2.bind_params_at] at h
      have hlt : ¬(i ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      split at h
      · simp at h
      · rcases ok_bind_elim h with ⟨i3, _, h1⟩
        simp only [lift, bind_ok] at h1
        split at h1
        · simp at h1
        · split at h1
          · simp at h1
          · rcases ok_bind_elim h1 with ⟨it, _, h2⟩
            rcases ok_bind_elim h2 with ⟨v, _, h3⟩
            rcases ok_bind_elim h3 with ⟨mv, _, h4⟩
            rcases ok_bind_elim h4 with ⟨⟨_, back⟩, _, h5⟩
            rcases ok_bind_elim h5 with ⟨i8, hi8, hrec⟩
            have hi8v := uscalar_add_ok hi8
            exact bind_params_at_ne_trapped vts params vals k i8 (back mv)
              (by rw [hi8v]; change params.val.length - (i.val + 1) = k; omega) hrec

private theorem bind_params_ne_trapped (num_vals : Std.Usize) (vts : Slice magnetite_ir_v2.IntTy)
    (params : Slice Std.U32) (vals : Slice Std.U64) :
    magnetite_ir_v2.bind_params num_vals vts params vals ≠ ok (.Err .Trapped) := by
  intro h; unfold magnetite_ir_v2.bind_params at h; dsimp only at h
  split at h
  · simp at h
  · rcases ok_bind_elim h with ⟨env0, _, h1⟩
    exact bind_params_at_ne_trapped vts params vals params.val.length 0#usize env0 (by simp) h1

private theorem gather_args_at_ne_trapped (env : Slice Std.U64) (arg_ids : Slice Std.U32) :
    ∀ (k : Nat) (i : Std.Usize) (out : alloc.vec.Vec Std.U64),
      arg_ids.val.length - i.val = k →
      magnetite_ir_v2.gather_args_at env arg_ids i out ≠ ok (.Err .Trapped)
  | 0, i, out, hk, h => by
      rw [magnetite_ir_v2.gather_args_at] at h
      have hge : i ≥ Slice.len arg_ids := by show (Slice.len arg_ids).val ≤ i.val; rw [slice_len_val]; omega
      simp [hge] at h
  | k + 1, i, out, hk, h => by
      rw [magnetite_ir_v2.gather_args_at] at h
      have hlt : ¬(i ≥ Slice.len arg_ids) := by show ¬((Slice.len arg_ids).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i2, _, h1⟩
      simp only [lift, bind_ok] at h1
      split at h1
      · simp at h1
      · rcases ok_bind_elim h1 with ⟨i4, _, h2⟩
        rcases ok_bind_elim h2 with ⟨out1, _, h3⟩
        rcases ok_bind_elim h3 with ⟨i5, hi5, hrec⟩
        have hi5v := uscalar_add_ok hi5
        exact gather_args_at_ne_trapped env arg_ids k i5 out1
          (by rw [hi5v]; change arg_ids.val.length - (i.val + 1) = k; omega) hrec

private theorem gather_args_ne_trapped (env : Slice Std.U64) (arg_ids : Slice Std.U32) :
    magnetite_ir_v2.gather_args env arg_ids ≠ ok (.Err .Trapped) := by
  unfold magnetite_ir_v2.gather_args
  exact gather_args_at_ne_trapped env arg_ids arg_ids.val.length 0#usize (alloc.vec.Vec.new Std.U64) (by simp)

private theorem is_valid_ascii_name_at_spec («name» : Slice Std.U8) :
    ∀ (n : Nat) (i : Std.Usize) (b : Bool),
      «name».val.length - i.val = n →
      magnetite_ir_v2.is_valid_ascii_name_at «name» i = ok b →
      b = (bytesToList («name».val.drop i.val)).all (fun c => 0x20 ≤ c.toNat && c.toNat ≤ 0x7E)
  | 0, i, b, hn, h => by
      rw [magnetite_ir_v2.is_valid_ascii_name_at] at h
      have hge : i ≥ Slice.len «name» := by
        show (Slice.len «name»).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      have hnil : «name».val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [hnil, bytesToList]
  | n + 1, i, b, hn, h => by
      rw [magnetite_ir_v2.is_valid_ascii_name_at] at h
      have hlt : ¬(i ≥ Slice.len «name») := by
        show ¬((Slice.len «name»).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨c, hc, h1⟩
      have ⟨_, hgc⟩ := slice_index_ok hc
      rw [list_drop_cons hgc]; simp only [bytesToList, List.map_cons, List.all_cons]
      have hcNat : (u8ToUInt8 c).toNat = c.val := rfl
      split at h1
      · rename_i hlo
        simp only [ok.injEq] at h1; subst h1
        have hlo' : c.val < 32 := hlo
        have hF : decide (0x20 ≤ (u8ToUInt8 c).toNat) = false := by rw [hcNat]; simp; omega
        simp [hF]
      · rename_i hge32
        have hge32' : 32 ≤ c.val := by
          have : ¬(c.val < 32) := hge32; omega
        split at h1
        · rename_i hhi
          simp only [ok.injEq] at h1; subst h1
          have hhi' : 126 < c.val := hhi
          have hF : decide ((u8ToUInt8 c).toNat ≤ 0x7E) = false := by rw [hcNat]; simp; omega
          simp [hF]
        · rename_i hle126
          have hle126' : c.val ≤ 126 := by
            have : ¬(126 < c.val) := hle126; omega
          rcases ok_bind_elim h1 with ⟨i2, hi2, hrec⟩
          have hi2v := uscalar_add_ok hi2
          have hih := is_valid_ascii_name_at_spec «name» n i2 b (by rw [hi2v]; change «name».val.length - (i.val + 1) = n; omega) hrec
          have hT1 : decide (0x20 ≤ (u8ToUInt8 c).toNat) = true := by rw [hcNat]; simp; omega
          have hT2 : decide ((u8ToUInt8 c).toNat ≤ 0x7E) = true := by rw [hcNat]; simp; omega
          rw [hT1, hT2]; simp only [Bool.and_self, Bool.true_and]
          rw [hih, hi2v]; rfl

private theorem is_valid_ascii_name_spec («name» : Slice Std.U8) (b : Bool)
    (h : magnetite_ir_v2.is_valid_ascii_name «name» = ok b) :
    b = isValidAsciiName (bytesToList «name».val) := by
  unfold magnetite_ir_v2.is_valid_ascii_name at h
  simp only [core.slice.Slice.is_empty, bind_ok] at h
  unfold isValidAsciiName
  split at h
  · rename_i hemp
    simp only [ok.injEq] at h; subst h
    have hemp' : «name».val.length = 0 := by simpa using hemp
    have hnil : «name».val = [] := List.eq_nil_of_length_eq_zero hemp'
    simp [hnil, bytesToList]
  · rename_i hne
    have hne' : «name».val.length ≠ 0 := by simpa using hne
    have hneL : (bytesToList «name».val).isEmpty = false := by
      cases hxs : «name».val with
      | nil => simp [hxs] at hne'
      | cons _ _ => rfl
    rw [hneL]; simp only [Bool.not_false, Bool.true_and]
    simpa using is_valid_ascii_name_at_spec «name» «name».val.length 0#usize b (by simp) h

private theorem check_edge_args_at_spec (f : magnetite_ir_v2.FunctionV2) (defB : Slice Bool)
    (tp args : Slice Std.U32) :
    ∀ (n : Nat) (i : Std.Usize) (b : Bool),
      args.val.length - i.val = n →
      args.val.length = tp.val.length →
      magnetite_ir_v2.check_edge_args_at f defB tp args i = ok b →
      b = ((u32sToNatList (args.val.drop i.val)).zip (u32sToNatList (tp.val.drop i.val))).all
        (fun (a, p) =>
          match defB.val[a]?, (liftFunctionV2 f).valueTypes[a]?, (liftFunctionV2 f).valueTypes[p]? with
          | some true, some ta, some tp => ta == tp
          | _, _, _ => false)
  | 0, i, b, hn, _, h => by
      rw [magnetite_ir_v2.check_edge_args_at] at h
      have hge : i ≥ Slice.len args := by show (Slice.len args).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      have hnil : args.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [hnil, u32sToNatList]
  | n + 1, i, b, hn, hlen, h => by
      rw [magnetite_ir_v2.check_edge_args_at] at h
      have hlt : ¬(i ≥ Slice.len args) := by show ¬((Slice.len args).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i2, hi2, h1⟩
      simp only [lift, bind_ok] at h1
      rcases ok_bind_elim h1 with ⟨i3, hi3, h2⟩
      have ⟨_, hga⟩ := slice_index_ok hi2
      have ⟨_, hgp⟩ := slice_index_ok hi3
      rw [list_drop_cons hga, list_drop_cons hgp]
      simp only [u32sToNatList, List.map_cons, List.zip_cons_cons, List.all_cons]
      have hav : (UScalar.cast .Usize i2).val = i2.val := u32_cast_usize_val i2
      have hpv : (UScalar.cast .Usize i3).val = i3.val := u32_cast_usize_val i3
      have hnv : (alloc.vec.Vec.len f.value_types).val = f.value_types.val.length := by simp
      have hdbv : (Slice.len defB).val = defB.val.length := slice_len_val defB
      split at h2
      · rename_i hage
        simp only [ok.injEq] at h2; subst h2
        have hge' : f.value_types.val.length ≤ i2.val := by
          have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize i2).val := hage
          omega
        have hnone : (liftFunctionV2 f).valueTypes[i2.val]? = none := by
          simp [liftFunctionV2, List.getElem?_eq_none (by simpa using hge')]
        rw [hnone]; cases defB.val[i2.val]? <;> simp
      · rename_i halt
        have halt' : i2.val < f.value_types.val.length := by
          have : ¬((alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize i2).val) := halt; omega
        split at h2
        · rename_i hpge
          simp only [ok.injEq] at h2; subst h2
          have hge' : f.value_types.val.length ≤ i3.val := by
            have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize i3).val := hpge; omega
          have hnone : (liftFunctionV2 f).valueTypes[i3.val]? = none := by
            simp [liftFunctionV2, List.getElem?_eq_none (by simpa using hge')]
          rw [hnone]; cases defB.val[i2.val]? <;> cases (liftFunctionV2 f).valueTypes[i2.val]? <;> simp
        · rename_i hplt
          have hplt' : i3.val < f.value_types.val.length := by
            have : ¬((alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize i3).val) := hplt; omega
          split at h2
          · rename_i hdbge
            simp only [ok.injEq] at h2; subst h2
            have hge' : defB.val.length ≤ i2.val := by
              have : (Slice.len defB).val ≤ (UScalar.cast .Usize i2).val := hdbge; omega
            rw [List.getElem?_eq_none hge']; simp
          · rename_i hdblt
            rcases ok_bind_elim h2 with ⟨bv, hbv, h3⟩
            have ⟨_, hgdb⟩ := slice_index_ok hbv; rw [hav] at hgdb
            rw [hgdb]
            cases bv with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h3; subst h3; simp
            | true =>
                simp only [↓reduceIte] at h3
                rcases ok_bind_elim h3 with ⟨it, hit, h4⟩
                rcases ok_bind_elim h4 with ⟨it1, hit1, h5⟩
                have ⟨_, hgit⟩ := vec_index_ok hit; rw [hav] at hgit
                have ⟨_, hgit1⟩ := vec_index_ok hit1; rw [hpv] at hgit1
                rw [intTy_ne_spec] at h5; simp only [bind_ok] at h5
                have hvtA : (liftFunctionV2 f).valueTypes[i2.val]? = some (liftIntTy it) := by
                  simp [liftFunctionV2, List.getElem?_map, hgit]
                have hvtP : (liftFunctionV2 f).valueTypes[i3.val]? = some (liftIntTy it1) := by
                  simp [liftFunctionV2, List.getElem?_map, hgit1]
                rw [hvtA, hvtP]
                cases heq : (liftIntTy it == liftIntTy it1) with
                | false =>
                    have hneT : (liftIntTy it != liftIntTy it1) = true := by simp [bne, heq]
                    simp only [hneT, ↓reduceIte, ok.injEq] at h5; subst h5; simp [heq]
                | true =>
                    have hneF : (liftIntTy it != liftIntTy it1) = false := by simp [bne, heq]
                    simp only [hneF, Bool.false_eq_true, ↓reduceIte] at h5
                    rcases ok_bind_elim h5 with ⟨i5, hi5, hrec⟩
                    have hi5v : i5.val = i.val + 1 := uscalar_add_ok hi5
                    have hih := check_edge_args_at_spec f defB tp args n i5 b
                      (by omega) hlen hrec
                    simp only [heq, Bool.true_and, hih, hi5v, u32sToNatList]

private theorem check_edge_args_spec (f : magnetite_ir_v2.FunctionV2) (defB : Slice Bool)
    (target : Std.U32) (args : Slice Std.U32) (b : Bool)
    (h : magnetite_ir_v2.check_edge_args f defB target args = ok b) :
    b = checkEdgeArgs (liftFunctionV2 f) defB.val target.val (u32sToNatList args.val) := by
  unfold magnetite_ir_v2.check_edge_args at h
  simp only [lift, bind_ok] at h
  unfold checkEdgeArgs
  have htv : (UScalar.cast .Usize target).val = target.val := u32_cast_usize_val target
  have hblv : (alloc.vec.Vec.len f.blocks).val = f.blocks.val.length := by simp
  split at h
  · rename_i hge
    simp only [ok.injEq] at h; subst h
    have hge' : f.blocks.val.length ≤ target.val := by
      have : (alloc.vec.Vec.len f.blocks).val ≤ (UScalar.cast .Usize target).val := hge; omega
    have hnone : (liftFunctionV2 f).blocks[target.val]? = none := by
      simp [liftFunctionV2, List.getElem?_eq_none (by simpa using hge')]
    rw [hnone]
  · rename_i hlt
    rcases ok_bind_elim h with ⟨bv, hbv, h1⟩
    have ⟨_, hgb⟩ := vec_index_ok hbv; rw [htv] at hgb
    have hgbL : (liftFunctionV2 f).blocks[target.val]? = some (liftBlockV2 bv) := by
      simp [liftFunctionV2, List.getElem?_map, hgb]
    rw [hgbL]; dsimp only
    have hal : (Slice.len args).val = args.val.length := slice_len_val args
    have hpl : (alloc.vec.Vec.len bv.params).val = bv.params.val.length := by simp
    split at h1
    · rename_i hne
      simp only [ok.injEq] at h1; subst h1
      have hne' : args.val.length ≠ bv.params.val.length := by
        have h1 := uscalar_bne_true hne; omega
      simp [u32sToNatList, liftBlockV2, beq_false_of_ne hne']
    · rename_i heq
      have heq' : args.val.length = bv.params.val.length := by
        have h1 := uscalar_bne_false heq; omega
      simp only [u32sToNatList, liftBlockV2, List.length_map, heq', beq_self_eq_true, Bool.true_and]
      rw [vec_deref_eq] at h1
      have hs := check_edge_args_at_spec f defB bv.params.slice args args.val.length 0#usize b (by simp) heq' h1
      simp only [u32sToNatList, vec_slice_val, UScalar.ofNatCore_val_eq, List.drop_zero] at hs
      exact hs

private theorem check_call_args_at_spec (f cf : magnetite_ir_v2.FunctionV2) (defB : Slice Bool)
    (cp args : Slice Std.U32) :
    ∀ (n : Nat) (k : Std.Usize) (b : Bool),
      args.val.length - k.val = n →
      args.val.length = cp.val.length →
      magnetite_ir_v2.check_call_args_at f cf defB cp args k = ok b →
      b = ((u32sToNatList (args.val.drop k.val)).zip (u32sToNatList (cp.val.drop k.val))).all
        (fun (a, p) =>
          match defB.val[a]?, (liftFunctionV2 f).valueTypes[a]?, (liftFunctionV2 cf).valueTypes[p]? with
          | some true, some ta, some tp => ta == tp
          | _, _, _ => false)
  | 0, k, b, hn, _, h => by
      rw [magnetite_ir_v2.check_call_args_at] at h
      have hge : k ≥ Slice.len args := by show (Slice.len args).val ≤ k.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      have hnil : args.val.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [hnil, u32sToNatList]
  | n + 1, k, b, hn, hlen, h => by
      rw [magnetite_ir_v2.check_call_args_at] at h
      have hlt : ¬(k ≥ Slice.len args) := by show ¬((Slice.len args).val ≤ k.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i1, hi1, h1⟩
      simp only [lift, bind_ok] at h1
      rcases ok_bind_elim h1 with ⟨i2, hi2, h2⟩
      have ⟨_, hga⟩ := slice_index_ok hi1
      have ⟨_, hgp⟩ := slice_index_ok hi2
      rw [list_drop_cons hga, list_drop_cons hgp]
      simp only [u32sToNatList, List.map_cons, List.zip_cons_cons, List.all_cons]
      have hav : (UScalar.cast .Usize i1).val = i1.val := u32_cast_usize_val i1
      have hpv : (UScalar.cast .Usize i2).val = i2.val := u32_cast_usize_val i2
      have hnv : (alloc.vec.Vec.len f.value_types).val = f.value_types.val.length := by simp
      have hcnv : (alloc.vec.Vec.len cf.value_types).val = cf.value_types.val.length := by simp
      have hdbv : (Slice.len defB).val = defB.val.length := slice_len_val defB
      split at h2
      · rename_i hage
        simp only [ok.injEq] at h2; subst h2
        have hge' : f.value_types.val.length ≤ i1.val := by
          have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize i1).val := hage; omega
        have hnone : (liftFunctionV2 f).valueTypes[i1.val]? = none := by
          simp [liftFunctionV2, List.getElem?_eq_none (by simpa using hge')]
        rw [hnone]; cases defB.val[i1.val]? <;> simp
      · rename_i halt
        split at h2
        · rename_i hdbge
          simp only [ok.injEq] at h2; subst h2
          have hge' : defB.val.length ≤ i1.val := by
            have : (Slice.len defB).val ≤ (UScalar.cast .Usize i1).val := hdbge; omega
          rw [List.getElem?_eq_none hge']; simp
        · rename_i hdblt
          rcases ok_bind_elim h2 with ⟨bv, hbv, h3⟩
          have ⟨_, hgdb⟩ := slice_index_ok hbv; rw [hav] at hgdb; rw [hgdb]
          cases bv with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h3; subst h3; simp
          | true =>
              simp only [↓reduceIte] at h3
              split at h3
              · rename_i hpge
                simp only [ok.injEq] at h3; subst h3
                have hge' : cf.value_types.val.length ≤ i2.val := by
                  have : (alloc.vec.Vec.len cf.value_types).val ≤ (UScalar.cast .Usize i2).val := hpge; omega
                have hnone : (liftFunctionV2 cf).valueTypes[i2.val]? = none := by
                  simp [liftFunctionV2, List.getElem?_eq_none (by simpa using hge')]
                rw [hnone]; cases (liftFunctionV2 f).valueTypes[i1.val]? <;> simp
              · rename_i hplt
                rcases ok_bind_elim h3 with ⟨it, hit, h4⟩
                rcases ok_bind_elim h4 with ⟨it1, hit1, h5⟩
                have ⟨_, hgit⟩ := vec_index_ok hit; rw [hav] at hgit
                have ⟨_, hgit1⟩ := vec_index_ok hit1; rw [hpv] at hgit1
                rw [intTy_ne_spec] at h5; simp only [bind_ok] at h5
                have hvtA : (liftFunctionV2 f).valueTypes[i1.val]? = some (liftIntTy it) := by
                  simp [liftFunctionV2, List.getElem?_map, hgit]
                have hvtP : (liftFunctionV2 cf).valueTypes[i2.val]? = some (liftIntTy it1) := by
                  simp [liftFunctionV2, List.getElem?_map, hgit1]
                rw [hvtA, hvtP]
                cases heq : (liftIntTy it == liftIntTy it1) with
                | false =>
                    have hneT : (liftIntTy it != liftIntTy it1) = true := by simp [bne, heq]
                    simp only [hneT, ↓reduceIte, ok.injEq] at h5; subst h5; simp [heq]
                | true =>
                    have hneF : (liftIntTy it != liftIntTy it1) = false := by simp [bne, heq]
                    simp only [hneF, Bool.false_eq_true, ↓reduceIte] at h5
                    rcases ok_bind_elim h5 with ⟨i5, hi5, hrec⟩
                    have hi5v : i5.val = k.val + 1 := uscalar_add_ok hi5
                    have hih := check_call_args_at_spec f cf defB cp args n i5 b
                      (by omega) hlen hrec
                    simp only [heq, Bool.true_and, hih, hi5v, u32sToNatList]

private theorem check_call_args_spec (m : magnetite_ir_v2.ModuleV2) (f : magnetite_ir_v2.FunctionV2)
    (defB : Slice Bool) (callee : Std.U32) (args : Slice Std.U32) (dst : Std.U32) (b : Bool)
    (h : magnetite_ir_v2.check_call_args m f defB callee args dst = ok b) :
    b = checkCallArgs (liftModuleV2 m) (liftFunctionV2 f) defB.val callee.val (u32sToNatList args.val) dst.val := by
  unfold magnetite_ir_v2.check_call_args at h
  simp only [lift, bind_ok] at h
  unfold checkCallArgs
  have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
  have hcv : (UScalar.cast .Usize callee).val = callee.val := u32_cast_usize_val callee
  have hnv : (alloc.vec.Vec.len f.value_types).val = f.value_types.val.length := by simp
  have hfv : (alloc.vec.Vec.len m.functions).val = m.functions.val.length := by simp
  split at h
  · rename_i hdge
    simp only [ok.injEq] at h; subst h
    have hge' : f.value_types.val.length ≤ dst.val := by
      have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize dst).val := hdge; omega
    have hnone : (liftFunctionV2 f).valueTypes[dst.val]? = none := by
      simp [liftFunctionV2, List.getElem?_eq_none (by simpa using hge')]
    rw [hnone]; cases (liftModuleV2 m).functions[callee.val]? <;> simp
  · rename_i hdlt
    split at h
    · rename_i hcge
      simp only [ok.injEq] at h; subst h
      have hge' : m.functions.val.length ≤ callee.val := by
        have : (alloc.vec.Vec.len m.functions).val ≤ (UScalar.cast .Usize callee).val := hcge; omega
      have hnone : (liftModuleV2 m).functions[callee.val]? = none := by
        simp [liftModuleV2, List.getElem?_eq_none (by simpa using hge')]
      rw [hnone]
    · rename_i hclt
      rcases ok_bind_elim h with ⟨cf, hcf, h1⟩
      have ⟨_, hgcf⟩ := vec_index_ok hcf; rw [hcv] at hgcf
      have hgcfL : (liftModuleV2 m).functions[callee.val]? = some (liftFunctionV2 cf) := by
        simp [liftModuleV2, List.getElem?_map, hgcf]
      have hdlt' : dst.val < f.value_types.val.length := by
        have : ¬((alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize dst).val) := hdlt; omega
      have ⟨dt, hgdt⟩ : ∃ dt, f.value_types.val[dst.val]? = some dt :=
        ⟨f.value_types.val[dst.val], List.getElem?_eq_getElem hdlt'⟩
      have hgdtL : (liftFunctionV2 f).valueTypes[dst.val]? = some (liftIntTy dt) := by
        simp [liftFunctionV2, List.getElem?_map, hgdt]
      rw [hgcfL, hgdtL]; dsimp only
      simp only [alloc.vec.Vec.is_empty, bind_ok] at h1
      split at h1
      · rename_i hemp
        simp only [ok.injEq] at h1; subst h1
        have hemp' : cf.blocks.val.length = 0 := by simpa using hemp
        have hnone : (liftFunctionV2 cf).blocks[0]? = none := by
          simp [liftFunctionV2, List.getElem?_eq_none (by omega : cf.blocks.val.length ≤ 0)]
        rw [hnone]
      · rename_i hne
        rcases ok_bind_elim h1 with ⟨eb, heb, h2⟩
        have ⟨_, hgeb⟩ := vec_index_ok heb
        have hgebL : (liftFunctionV2 cf).blocks[0]? = some (liftBlockV2 eb) := by
          simp only [liftFunctionV2, List.getElem?_map]; exact congrArg (Option.map liftBlockV2) (by simpa using hgeb)
        rw [hgebL]; dsimp only
        have hal : (Slice.len args).val = args.val.length := slice_len_val args
        have hpc : (UScalar.cast .Usize cf.param_count).val = cf.param_count.val := u32_cast_usize_val cf.param_count
        have hepl : (alloc.vec.Vec.len eb.params).val = eb.params.val.length := by simp
        split at h2
        · rename_i hne1
          simp only [ok.injEq] at h2; subst h2
          have hne1' : args.val.length ≠ cf.param_count.val := by have := uscalar_bne_true hne1; omega
          simp [u32sToNatList, liftFunctionV2, beq_false_of_ne hne1']
        · rename_i heq1
          have heq1' : args.val.length = cf.param_count.val := by have := uscalar_bne_false heq1; omega
          split at h2
          · rename_i hne2
            simp only [ok.injEq] at h2; subst h2
            have hne2' : args.val.length ≠ eb.params.val.length := by have := uscalar_bne_true hne2; omega
            have hF : (args.val.length == eb.params.val.length) = false := beq_false_of_ne hne2'
            simp only [u32sToNatList, liftBlockV2, liftFunctionV2, List.length_map, hF,
              Bool.and_false, Bool.false_and]
          · rename_i heq2
            have heq2' : args.val.length = eb.params.val.length := by have := uscalar_bne_false heq2; omega
            rcases ok_bind_elim h2 with ⟨it, hit, h3⟩
            have ⟨_, hgit⟩ := vec_index_ok hit; rw [hdv] at hgit
            rw [hgdt] at hgit; injection hgit with hdtEq; subst dt
            rw [intTy_ne_spec] at h3; simp only [bind_ok] at h3
            cases htyEq : (liftIntTy it == liftIntTy cf.ret_ty) with
            | false =>
                have hneT : (liftIntTy it != liftIntTy cf.ret_ty) = true := by simp [bne, htyEq]
                simp only [hneT, ↓reduceIte, ok.injEq] at h3; subst h3
                simp [u32sToNatList, liftFunctionV2, liftBlockV2, heq1', htyEq]
            | true =>
                have hneF : (liftIntTy it != liftIntTy cf.ret_ty) = false := by simp [bne, htyEq]
                simp only [hneF, Bool.false_eq_true, ↓reduceIte] at h3
                have heq12 : cf.param_count.val = eb.params.val.length := by omega
                simp only [u32sToNatList, liftFunctionV2, liftBlockV2, List.length_map,
                  heq1', heq12, beq_self_eq_true, htyEq, Bool.true_and]
                rw [vec_deref_eq] at h3
                have hs := check_call_args_at_spec f cf defB eb.params.slice args args.val.length 0#usize b (by simp) heq2' h3
                simp only [u32sToNatList, liftFunctionV2, vec_slice_val, UScalar.ofNatCore_val_eq, List.drop_zero] at hs
                exact hs

private theorem validate_block_params_at_spec (params : Slice Std.U32) (num_vals : Std.Usize) :
    ∀ (n : Nat) (pi : Std.Usize) (defG defB defG' defB' : Slice Bool) (b : Bool),
      params.val.length - pi.val = n →
      magnetite_ir_v2.validate_block_params_at params num_vals pi defG defB = ok (b, defG', defB') →
      match validateBlockParams num_vals.val (u32sToNatList (params.val.drop pi.val)) defG.val defB.val with
      | some (g, bl) => b = true ∧ defG'.val = g ∧ defB'.val = bl
      | none => b = false
  | 0, pi, defG, defB, defG', defB', b, hn, h => by
      rw [magnetite_ir_v2.validate_block_params_at] at h
      have hge : pi ≥ Slice.len params := by show (Slice.len params).val ≤ pi.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have hnil : params.val.drop pi.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [hnil, u32sToNatList, validateBlockParams]
  | n + 1, pi, defG, defB, defG', defB', b, hn, h => by
      rw [magnetite_ir_v2.validate_block_params_at] at h
      have hlt : ¬(pi ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ pi.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      have hgl : (Slice.len defG).val = defG.val.length := slice_len_val defG
      have hbl : (Slice.len defB).val = defB.val.length := slice_len_val defB
      have hpiLt : pi.val < params.val.length := by omega
      have hgp : params.val[pi.val]? = some params.val[pi.val] := List.getElem?_eq_getElem hpiLt
      rw [list_drop_cons hgp]; simp only [u32sToNatList, List.map_cons, validateBlockParams]
      split at h
      · rename_i hne
        simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
        have hne' : defG.val.length ≠ num_vals.val := by have := uscalar_bne_true hne; omega
        simp [bne, beq_false_of_ne hne']
      · rename_i heqG
        have heqG' : defG.val.length = num_vals.val := by have := uscalar_bne_false heqG; omega
        split at h
        · rename_i hneB
          simp only [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
          have hneB' : defB.val.length ≠ num_vals.val := by have := uscalar_bne_true hneB; omega
          simp [bne, heqG', beq_false_of_ne hneB']
        · rename_i heqB
          have heqB' : defB.val.length = num_vals.val := by have := uscalar_bne_false heqB; omega
          simp only [heqG', heqB', bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rcases ok_bind_elim h with ⟨i3, hi3, h1⟩
          simp only [lift, bind_ok] at h1
          have ⟨_, hgi3⟩ := slice_index_ok hi3
          have hi3Eq : params.val[pi.val] = i3 := by rw [hgp] at hgi3; exact Option.some.inj hgi3
          rw [hi3Eq]
          have hpv : (UScalar.cast .Usize i3).val = i3.val := u32_cast_usize_val i3
          split at h1
          · rename_i hpge
            simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
            have hpge' : defG.val.length ≤ i3.val := by
              have : num_vals.val ≤ (UScalar.cast .Usize i3).val := hpge; omega
            rw [List.getElem?_eq_none hpge']
          · rename_i hplt
            rcases ok_bind_elim h1 with ⟨bv, hbv, h2⟩
            have ⟨_, hgbv⟩ := slice_index_ok hbv; rw [hpv] at hgbv
            rw [hgbv]
            cases bv with
            | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; exact h2.1.symm
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h2
                rcases ok_bind_elim h2 with ⟨dg1, hdg1, h3⟩
                rcases ok_bind_elim h3 with ⟨db1, hdb1, h4⟩
                rcases ok_bind_elim h4 with ⟨i4, hi4, hrec⟩
                have ⟨_, hdg1v⟩ := slice_update_ok hdg1; rw [hpv] at hdg1v
                have ⟨_, hdb1v⟩ := slice_update_ok hdb1; rw [hpv] at hdb1v
                have hi4v := uscalar_add_ok hi4
                have hih := validate_block_params_at_spec params num_vals n i4 dg1 db1 defG' defB' b
                  (by rw [hi4v]; change params.val.length - (pi.val + 1) = n; omega) hrec
                rw [hdg1v, hdb1v, hi4v] at hih
                exact hih

private theorem validate_block_instrs_at_spec (m : magnetite_ir_v2.ModuleV2)
    (f : magnetite_ir_v2.FunctionV2) (instrs : Slice magnetite_ir_v2.InstrV2) :
    ∀ (n : Nat) (i : Std.Usize) (defG defB defG' defB' : Slice Bool) (b : Bool),
      instrs.val.length - i.val = n →
      magnetite_ir_v2.validate_block_instrs_at m f instrs i defG defB = ok (b, defG', defB') →
      match validateBlockInstrs (liftModuleV2 m) (liftFunctionV2 f)
              ((instrs.val.drop i.val).map liftInstrV2) defG.val defB.val with
      | some (g, bl) => b = true ∧ defG'.val = g ∧ defB'.val = bl
      | none => b = false
  | 0, i, defG, defB, defG', defB', b, hn, h => by
      rw [magnetite_ir_v2.validate_block_instrs_at] at h
      have hge : i ≥ Slice.len instrs := by show (Slice.len instrs).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have hnil : instrs.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [hnil, validateBlockInstrs]
  | n + 1, i, defG, defB, defG', defB', b, hn, h => by
      rw [magnetite_ir_v2.validate_block_instrs_at] at h
      have hlt : ¬(i ≥ Slice.len instrs) := by show ¬((Slice.len instrs).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      have hnv : (alloc.vec.Vec.len f.value_types).val = f.value_types.val.length := by simp
      have hgl : (Slice.len defG).val = defG.val.length := slice_len_val defG
      have hbl : (Slice.len defB).val = defB.val.length := slice_len_val defB
      have hiLt : i.val < instrs.val.length := by omega
      have hgi : instrs.val[i.val]? = some instrs.val[i.val] := List.getElem?_eq_getElem hiLt
      rw [list_drop_cons hgi]; simp only [List.map_cons, validateBlockInstrs]
      have hvtLen : (liftFunctionV2 f).valueTypes.length = f.value_types.val.length := by
        simp [liftFunctionV2]
      by_cases hneG : (Slice.len defG != alloc.vec.Vec.len f.value_types) = true
      · simp +zetaHave only [hneG, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
        have hne' : defG.val.length ≠ (liftFunctionV2 f).valueTypes.length := by
          have := uscalar_bne_true hneG; omega
        simp [bne, beq_false_of_ne hne']
      · simp +zetaHave only [hneG] at h
        have heqG' : defG.val.length = f.value_types.val.length := by
          have := uscalar_bne_false hneG; omega
        by_cases hneB : (Slice.len defB != alloc.vec.Vec.len f.value_types) = true
        · simp +zetaHave only [hneB, ↓reduceIte] at h
          have hb := (Prod.mk.inj (Result.ok_injective h)).1; subst hb
          have hne' : defB.val.length ≠ f.value_types.val.length := by
            have := uscalar_bne_true hneB; omega
          simp [bne, hvtLen, heqG', beq_false_of_ne hne']
        · simp +zetaHave only [hneB] at h
          have heqB' : defB.val.length = f.value_types.val.length := by
            have := uscalar_bne_false hneB; omega
          simp only [hvtLen, heqG', heqB', bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rcases ok_bind_elim h with ⟨iv, hiv, h1⟩
          have ⟨_, hgiv⟩ := slice_index_ok hiv
          rw [hgi] at hgiv; injection hgiv with hivEq
          rw [hivEq]
          cases iv with
          | Const dst ty val =>
              simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
              have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
              split at h1
              · rename_i hge
                simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
                have hge' : defG.val.length ≤ dst.val := by
                  have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize dst).val := hge; omega
                rw [List.getElem?_eq_none hge']
              · rcases ok_bind_elim h1 with ⟨bv, hbv, h2⟩
                have ⟨_, hgbv⟩ := slice_index_ok hbv; rw [hdv] at hgbv; rw [hgbv]
                cases bv with
                | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; exact h2.1.symm
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h2
                    rcases ok_bind_elim h2 with ⟨it, hit, h3⟩
                    have ⟨_, hgit⟩ := vec_index_ok hit; rw [hdv] at hgit
                    have hvt : (liftFunctionV2 f).valueTypes[dst.val]? = some (liftIntTy it) := by
                      simp [liftFunctionV2, List.getElem?_map, hgit]
                    rw [hvt]; rw [intTy_ne_spec] at h3; simp only [bind_ok] at h3
                    cases htyEq : (liftIntTy it == liftIntTy ty) with
                    | false =>
                        have hneT : (liftIntTy it != liftIntTy ty) = true := by simp [bne, htyEq]
                        simp only [hneT, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h3
                        simp [htyEq, h3.1.symm]
                    | true =>
                        have hneF : (liftIntTy it != liftIntTy ty) = false := by simp [bne, htyEq]
                        simp only [hneF, Bool.false_eq_true, ↓reduceIte] at h3
                        rcases ok_bind_elim h3 with ⟨dg1, hdg1, h4⟩
                        rcases ok_bind_elim h4 with ⟨db1, hdb1, h5⟩
                        rcases ok_bind_elim h5 with ⟨i4, hi4, hrec⟩
                        have ⟨_, hdg1v⟩ := slice_update_ok hdg1; rw [hdv] at hdg1v
                        have ⟨_, hdb1v⟩ := slice_update_ok hdb1; rw [hdv] at hdb1v
                        have hi4v := uscalar_add_ok hi4
                        have hih := validate_block_instrs_at_spec m f instrs n i4 dg1 db1 defG' defB' b
                          (by rw [hi4v]; change instrs.val.length - (i.val + 1) = n; omega) hrec
                        rw [hdg1v, hdb1v, hi4v] at hih; simpa [htyEq] using hih
          | Copy dst src =>
              simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
              have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
              have hsv : (UScalar.cast .Usize src).val = src.val := u32_cast_usize_val src
              split at h1
              · rename_i hge
                simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
                have hge' : defG.val.length ≤ dst.val := by
                  have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize dst).val := hge; omega
                rw [List.getElem?_eq_none hge']
              · split at h1
                · rename_i hge
                  simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
                  have hge' : defB.val.length ≤ src.val := by
                    have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize src).val := hge; omega
                  rw [List.getElem?_eq_none hge']; cases defG.val[dst.val]? <;> simp
                · rcases ok_bind_elim h1 with ⟨bd, hbd, h2⟩
                  have ⟨_, hgbd⟩ := slice_index_ok hbd; rw [hdv] at hgbd; rw [hgbd]
                  cases bd with
                  | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; exact h2.1.symm
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at h2
                      rcases ok_bind_elim h2 with ⟨bs, hbs, h3⟩
                      have ⟨_, hgbs⟩ := slice_index_ok hbs; rw [hsv] at hgbs; rw [hgbs]
                      cases bs with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h3; exact h3.1.symm
                      | true =>
                          simp only [↓reduceIte] at h3
                          rcases ok_bind_elim h3 with ⟨it, hit, h4⟩
                          rcases ok_bind_elim h4 with ⟨it1, hit1, h5⟩
                          have ⟨_, hgit⟩ := vec_index_ok hit; rw [hdv] at hgit
                          have ⟨_, hgit1⟩ := vec_index_ok hit1; rw [hsv] at hgit1
                          have hvtD : (liftFunctionV2 f).valueTypes[dst.val]? = some (liftIntTy it) := by
                            simp [liftFunctionV2, List.getElem?_map, hgit]
                          have hvtS : (liftFunctionV2 f).valueTypes[src.val]? = some (liftIntTy it1) := by
                            simp [liftFunctionV2, List.getElem?_map, hgit1]
                          rw [hvtD, hvtS]; rw [intTy_ne_spec] at h5; simp only [bind_ok] at h5
                          cases htyEq : (liftIntTy it == liftIntTy it1) with
                          | false =>
                              have hneT : (liftIntTy it != liftIntTy it1) = true := by simp [bne, htyEq]
                              simp only [hneT, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h5
                              simp [htyEq, h5.1.symm]
                          | true =>
                              have hneF : (liftIntTy it != liftIntTy it1) = false := by simp [bne, htyEq]
                              simp only [hneF, Bool.false_eq_true, ↓reduceIte] at h5
                              rcases ok_bind_elim h5 with ⟨dg1, hdg1, h6⟩
                              rcases ok_bind_elim h6 with ⟨db1, hdb1, h7⟩
                              rcases ok_bind_elim h7 with ⟨i4, hi4, hrec⟩
                              have ⟨_, hdg1v⟩ := slice_update_ok hdg1; rw [hdv] at hdg1v
                              have ⟨_, hdb1v⟩ := slice_update_ok hdb1; rw [hdv] at hdb1v
                              have hi4v := uscalar_add_ok hi4
                              have hih := validate_block_instrs_at_spec m f instrs n i4 dg1 db1 defG' defB' b
                                (by rw [hi4v]; change instrs.val.length - (i.val + 1) = n; omega) hrec
                              rw [hdg1v, hdb1v, hi4v] at hih; simpa [htyEq] using hih
          | Binary dst op opTy lhs rhs =>
              simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
              have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
              have hlv : (UScalar.cast .Usize lhs).val = lhs.val := u32_cast_usize_val lhs
              have hrv : (UScalar.cast .Usize rhs).val = rhs.val := u32_cast_usize_val rhs
              split at h1
              · rename_i hge
                simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
                have hge' : defG.val.length ≤ dst.val := by
                  have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize dst).val := hge; omega
                rw [List.getElem?_eq_none hge']
              · split at h1
                · rename_i hge
                  simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
                  have hge' : defB.val.length ≤ lhs.val := by
                    have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize lhs).val := hge; omega
                  rw [List.getElem?_eq_none hge']; cases defG.val[dst.val]? <;> simp
                · split at h1
                  · rename_i hge
                    simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
                    have hge' : defB.val.length ≤ rhs.val := by
                      have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize rhs).val := hge; omega
                    rw [List.getElem?_eq_none hge']; cases defG.val[dst.val]? <;> cases defB.val[lhs.val]? <;> simp
                  · rcases ok_bind_elim h1 with ⟨bd, hbd, h2⟩
                    have ⟨_, hgbd⟩ := slice_index_ok hbd; rw [hdv] at hgbd; rw [hgbd]
                    cases bd with
                    | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; exact h2.1.symm
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at h2
                        rcases ok_bind_elim h2 with ⟨bl, hbl', h3⟩
                        have ⟨_, hgbl⟩ := slice_index_ok hbl'; rw [hlv] at hgbl; rw [hgbl]
                        cases bl with
                        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h3; exact h3.1.symm
                        | true =>
                            simp only [↓reduceIte] at h3
                            rcases ok_bind_elim h3 with ⟨br, hbr, h4⟩
                            have ⟨_, hgbr⟩ := slice_index_ok hbr; rw [hrv] at hgbr; rw [hgbr]
                            cases br with
                            | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h4; exact h4.1.symm
                            | true =>
                                simp only [↓reduceIte] at h4
                                rcases ok_bind_elim h4 with ⟨lt, hlt', h5⟩
                                have ⟨_, hglt⟩ := vec_index_ok hlt'; rw [hlv] at hglt
                                have hvtL : (liftFunctionV2 f).valueTypes[lhs.val]? = some (liftIntTy lt) := by
                                  simp [liftFunctionV2, List.getElem?_map, hglt]
                                rw [intTy_ne_spec] at h5; simp only [bind_ok] at h5
                                cases hlEq : (liftIntTy lt == liftIntTy opTy) with
                                | false =>
                                    have hneT : (liftIntTy lt != liftIntTy opTy) = true := by simp [bne, hlEq]
                                    simp only [hneT, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h5
                                    rw [hvtL]; cases (liftFunctionV2 f).valueTypes[dst.val]? <;>
                                      cases (liftFunctionV2 f).valueTypes[rhs.val]? <;> simp [hlEq, h5.1.symm]
                                | true =>
                                    have hneF : (liftIntTy lt != liftIntTy opTy) = false := by simp [bne, hlEq]
                                    simp only [hneF, Bool.false_eq_true, ↓reduceIte] at h5
                                    rcases ok_bind_elim h5 with ⟨rt, hrt, h6⟩
                                    have ⟨_, hgrt⟩ := vec_index_ok hrt; rw [hrv] at hgrt
                                    have hvtR : (liftFunctionV2 f).valueTypes[rhs.val]? = some (liftIntTy rt) := by
                                      simp [liftFunctionV2, List.getElem?_map, hgrt]
                                    rw [intTy_ne_spec] at h6; simp only [bind_ok] at h6
                                    cases hrEq : (liftIntTy rt == liftIntTy opTy) with
                                    | false =>
                                        have hneT : (liftIntTy rt != liftIntTy opTy) = true := by simp [bne, hrEq]
                                        simp only [hneT, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h6
                                        rw [hvtL, hvtR]; cases (liftFunctionV2 f).valueTypes[dst.val]? <;>
                                          simp [hlEq, hrEq, h6.1.symm]
                                    | true =>
                                        have hneF : (liftIntTy rt != liftIntTy opTy) = false := by simp [bne, hrEq]
                                        simp only [hneF, Bool.false_eq_true, ↓reduceIte] at h6
                                        rcases ok_bind_elim h6 with ⟨dt, hdt, h7⟩
                                        have ⟨_, hgdt⟩ := vec_index_ok hdt; rw [hdv] at hgdt
                                        have hvtD : (liftFunctionV2 f).valueTypes[dst.val]? = some (liftIntTy dt) := by
                                          simp [liftFunctionV2, List.getElem?_map, hgdt]
                                        rcases binOpV2_result_ty_spec op opTy with ⟨resTy, hResTy, hResEq⟩
                                        rw [hResTy] at h7; simp only [bind_ok] at h7
                                        rw [intTy_ne_spec, hResEq] at h7; simp only [bind_ok] at h7
                                        rw [hvtD, hvtL, hvtR]
                                        cases hdEq : (liftIntTy dt == (liftBinOpV2 op).resultTy (liftIntTy opTy)) with
                                        | false =>
                                            have hneT : (liftIntTy dt != (liftBinOpV2 op).resultTy (liftIntTy opTy)) = true := by
                                              simp [bne, hdEq]
                                            simp only [hneT, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h7
                                            simp [hlEq, hrEq, hdEq, h7.1.symm]
                                        | true =>
                                            have hneF : (liftIntTy dt != (liftBinOpV2 op).resultTy (liftIntTy opTy)) = false := by
                                              simp [bne, hdEq]
                                            simp only [hneF, Bool.false_eq_true, ↓reduceIte] at h7
                                            rcases ok_bind_elim h7 with ⟨dg1, hdg1, h8⟩
                                            rcases ok_bind_elim h8 with ⟨db1, hdb1, h9⟩
                                            rcases ok_bind_elim h9 with ⟨i4, hi4, hrec⟩
                                            have ⟨_, hdg1v⟩ := slice_update_ok hdg1; rw [hdv] at hdg1v
                                            have ⟨_, hdb1v⟩ := slice_update_ok hdb1; rw [hdv] at hdb1v
                                            have hi4v := uscalar_add_ok hi4
                                            have hih := validate_block_instrs_at_spec m f instrs n i4 dg1 db1 defG' defB' b
                                              (by rw [hi4v]; change instrs.val.length - (i.val + 1) = n; omega) hrec
                                            rw [hdg1v, hdb1v, hi4v] at hih
                                            simpa [hlEq, hrEq, hdEq] using hih
          | Cast dst op srcTy dstTy src =>
              simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
              have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
              have hsv : (UScalar.cast .Usize src).val = src.val := u32_cast_usize_val src
              split at h1
              · rename_i hge
                simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
                have hge' : defG.val.length ≤ dst.val := by
                  have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize dst).val := hge; omega
                rw [List.getElem?_eq_none hge']
              · split at h1
                · rename_i hge
                  simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
                  have hge' : defB.val.length ≤ src.val := by
                    have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize src).val := hge; omega
                  rw [List.getElem?_eq_none hge']; cases defG.val[dst.val]? <;> simp
                · rcases ok_bind_elim h1 with ⟨bd, hbd, h2⟩
                  have ⟨_, hgbd⟩ := slice_index_ok hbd; rw [hdv] at hgbd; rw [hgbd]
                  cases bd with
                  | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; exact h2.1.symm
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at h2
                      rcases ok_bind_elim h2 with ⟨bs, hbs, h3⟩
                      have ⟨_, hgbs⟩ := slice_index_ok hbs; rw [hsv] at hgbs; rw [hgbs]
                      cases bs with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h3; exact h3.1.symm
                      | true =>
                          simp only [↓reduceIte] at h3
                          rw [cast_op_valid_spec] at h3; simp only [bind_ok] at h3
                          cases hcv : castOpValid (liftCastOp op) (liftIntTy srcTy) (liftIntTy dstTy) with
                          | false =>
                              rw [hcv] at h3
                              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h3
                              cases (liftFunctionV2 f).valueTypes[dst.val]? <;>
                                cases (liftFunctionV2 f).valueTypes[src.val]? <;> simp [h3.1.symm]
                          | true =>
                              rw [hcv] at h3
                              simp only [↓reduceIte] at h3
                              rcases ok_bind_elim h3 with ⟨st, hst, h4⟩
                              have ⟨_, hgst⟩ := vec_index_ok hst; rw [hsv] at hgst
                              have hvtS : (liftFunctionV2 f).valueTypes[src.val]? = some (liftIntTy st) := by
                                simp [liftFunctionV2, List.getElem?_map, hgst]
                              rw [intTy_ne_spec] at h4; simp only [bind_ok] at h4
                              cases hsEq : (liftIntTy st == liftIntTy srcTy) with
                              | false =>
                                  have hneT : (liftIntTy st != liftIntTy srcTy) = true := by simp [bne, hsEq]
                                  simp only [hneT, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h4
                                  rw [hvtS]; cases (liftFunctionV2 f).valueTypes[dst.val]? <;> simp [hsEq, h4.1.symm]
                              | true =>
                                  have hneF : (liftIntTy st != liftIntTy srcTy) = false := by simp [bne, hsEq]
                                  simp only [hneF, Bool.false_eq_true, ↓reduceIte] at h4
                                  rcases ok_bind_elim h4 with ⟨dt, hdt, h5⟩
                                  have ⟨_, hgdt⟩ := vec_index_ok hdt; rw [hdv] at hgdt
                                  have hvtD : (liftFunctionV2 f).valueTypes[dst.val]? = some (liftIntTy dt) := by
                                    simp [liftFunctionV2, List.getElem?_map, hgdt]
                                  rw [intTy_ne_spec] at h5; simp only [bind_ok] at h5
                                  rw [hvtD, hvtS]
                                  cases hdEq : (liftIntTy dt == liftIntTy dstTy) with
                                  | false =>
                                      have hneT : (liftIntTy dt != liftIntTy dstTy) = true := by simp [bne, hdEq]
                                      simp only [hneT, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h5
                                      simp [hsEq, hdEq, h5.1.symm]
                                  | true =>
                                      have hneF : (liftIntTy dt != liftIntTy dstTy) = false := by simp [bne, hdEq]
                                      simp only [hneF, Bool.false_eq_true, ↓reduceIte] at h5
                                      rcases ok_bind_elim h5 with ⟨dg1, hdg1, h6⟩
                                      rcases ok_bind_elim h6 with ⟨db1, hdb1, h7⟩
                                      rcases ok_bind_elim h7 with ⟨i4, hi4, hrec⟩
                                      have ⟨_, hdg1v⟩ := slice_update_ok hdg1; rw [hdv] at hdg1v
                                      have ⟨_, hdb1v⟩ := slice_update_ok hdb1; rw [hdv] at hdb1v
                                      have hi4v := uscalar_add_ok hi4
                                      have hih := validate_block_instrs_at_spec m f instrs n i4 dg1 db1 defG' defB' b
                                        (by rw [hi4v]; change instrs.val.length - (i.val + 1) = n; omega) hrec
                                      rw [hdg1v, hdb1v, hi4v] at hih
                                      simpa [hsEq, hdEq] using hih
          | Load dst width signed dstTy addr =>
              simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
              have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
              have hav : (UScalar.cast .Usize addr).val = addr.val := u32_cast_usize_val addr
              split at h1
              · rename_i hm0
                simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
                have hm0' : (liftModuleV2 m).memSize = 0 := by
                  show m.mem_size.val = 0; rw [hm0]; rfl
                simp [hm0']
              · rename_i hmnz
                have hmnz' : ((liftModuleV2 m).memSize == 0) = false := by
                  apply beq_false_of_ne; intro hz
                  exact hmnz (UScalar.eq_of_val_eq hz)
                simp only [hmnz', Bool.false_eq_true, ↓reduceIte]
                split at h1
                · rename_i hge
                  simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
                  have hge' : defG.val.length ≤ dst.val := by
                    have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize dst).val := hge; omega
                  rw [List.getElem?_eq_none hge']
                · split at h1
                  · rename_i hge
                    simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
                    have hge' : defB.val.length ≤ addr.val := by
                      have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize addr).val := hge; omega
                    rw [List.getElem?_eq_none hge']; cases defG.val[dst.val]? <;> simp
                  · rcases ok_bind_elim h1 with ⟨bd, hbd, h2⟩
                    have ⟨_, hgbd⟩ := slice_index_ok hbd; rw [hdv] at hgbd; rw [hgbd]
                    cases bd with
                    | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; exact h2.1.symm
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at h2
                        rcases ok_bind_elim h2 with ⟨ba, hba, h3⟩
                        have ⟨_, hgba⟩ := slice_index_ok hba; rw [hav] at hgba; rw [hgba]
                        cases ba with
                        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h3; exact h3.1.symm
                        | true =>
                            simp only [↓reduceIte] at h3
                            rcases ok_bind_elim h3 with ⟨at_, hat, h4⟩
                            have ⟨_, hgat⟩ := vec_index_ok hat; rw [hav] at hgat
                            have hvtA : (liftFunctionV2 f).valueTypes[addr.val]? = some (liftIntTy at_) := by
                              simp [liftFunctionV2, List.getElem?_map, hgat]
                            rw [intTy_ne_spec] at h4; simp only [bind_ok] at h4
                            cases haEq : (liftIntTy at_ == .u32) with
                            | false =>
                                have hneT : (liftIntTy at_ != liftIntTy .U32) = true := by
                                  simp [bne, show liftIntTy .U32 = .u32 from rfl, haEq]
                                simp only [hneT, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h4
                                rw [hvtA]; cases (liftFunctionV2 f).valueTypes[dst.val]? <;> simp [haEq, h4.1.symm]
                            | true =>
                                have hneF : (liftIntTy at_ != liftIntTy .U32) = false := by
                                  simp [bne, show liftIntTy .U32 = .u32 from rfl, haEq]
                                simp only [hneF, Bool.false_eq_true, ↓reduceIte] at h4
                                rcases memWidth_bits_spec width with ⟨wb, hwb, hwbeq⟩
                                rcases intTy_bit_width_spec dstTy with ⟨db, hdb, hdbeq⟩
                                rw [hwb] at h4; simp only [bind_ok] at h4
                                rw [hdb] at h4; simp only [bind_ok] at h4
                                split at h4
                                · rename_i hgt
                                  simp only [ok.injEq, Prod.mk.injEq] at h4
                                  have hgt' : ¬((liftMemWidth width).bits ≤ (liftIntTy dstTy).bitWidth) := by
                                    have : db.val < wb.val := hgt; omega
                                  rw [hvtA]; cases (liftFunctionV2 f).valueTypes[dst.val]? <;> simp [hgt', h4.1.symm]
                                · rename_i hle
                                  have hle' : (liftMemWidth width).bits ≤ (liftIntTy dstTy).bitWidth := by
                                    have : ¬(db.val < wb.val) := hle; omega
                                  rcases ok_bind_elim h4 with ⟨dt, hdt, h5⟩
                                  have ⟨_, hgdt⟩ := vec_index_ok hdt; rw [hdv] at hgdt
                                  have hvtD : (liftFunctionV2 f).valueTypes[dst.val]? = some (liftIntTy dt) := by
                                    simp [liftFunctionV2, List.getElem?_map, hgdt]
                                  rw [intTy_ne_spec] at h5; simp only [bind_ok] at h5
                                  rw [hvtD, hvtA]
                                  cases hdEq : (liftIntTy dt == liftIntTy dstTy) with
                                  | false =>
                                      have hneT : (liftIntTy dt != liftIntTy dstTy) = true := by simp [bne, hdEq]
                                      simp only [hneT, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h5
                                      simp [haEq, hle', hdEq, h5.1.symm]
                                  | true =>
                                      have hneF : (liftIntTy dt != liftIntTy dstTy) = false := by simp [bne, hdEq]
                                      simp only [hneF, Bool.false_eq_true, ↓reduceIte] at h5
                                      rcases ok_bind_elim h5 with ⟨dg1, hdg1, h6⟩
                                      rcases ok_bind_elim h6 with ⟨db1, hdb1, h7⟩
                                      rcases ok_bind_elim h7 with ⟨i6, hi6, hrec⟩
                                      have ⟨_, hdg1v⟩ := slice_update_ok hdg1; rw [hdv] at hdg1v
                                      have ⟨_, hdb1v⟩ := slice_update_ok hdb1; rw [hdv] at hdb1v
                                      have hi6v := uscalar_add_ok hi6
                                      have hih := validate_block_instrs_at_spec m f instrs n i6 dg1 db1 defG' defB' b
                                        (by rw [hi6v]; change instrs.val.length - (i.val + 1) = n; omega) hrec
                                      rw [hdg1v, hdb1v, hi6v] at hih
                                      simpa [haEq, hle', hdEq] using hih
          | Store width addr val =>
              simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
              have hav : (UScalar.cast .Usize addr).val = addr.val := u32_cast_usize_val addr
              have hvv : (UScalar.cast .Usize val).val = val.val := u32_cast_usize_val val
              split at h1
              · rename_i hm0
                simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
                have hm0' : (liftModuleV2 m).memSize = 0 := by show m.mem_size.val = 0; rw [hm0]; rfl
                simp [hm0']
              · rename_i hmnz
                have hmnz' : ((liftModuleV2 m).memSize == 0) = false := by
                  apply beq_false_of_ne; intro hz; exact hmnz (UScalar.eq_of_val_eq hz)
                simp only [hmnz', Bool.false_eq_true, ↓reduceIte]
                split at h1
                · rename_i hge
                  simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
                  have hge' : defB.val.length ≤ addr.val := by
                    have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize addr).val := hge; omega
                  rw [List.getElem?_eq_none hge']
                · split at h1
                  · rename_i hge
                    simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
                    have hge' : defB.val.length ≤ val.val := by
                      have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize val).val := hge; omega
                    rw [List.getElem?_eq_none hge']; cases defB.val[addr.val]? <;> simp
                  · rcases ok_bind_elim h1 with ⟨ba, hba, h2⟩
                    have ⟨_, hgba⟩ := slice_index_ok hba; rw [hav] at hgba; rw [hgba]
                    cases ba with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; exact h2.1.symm
                    | true =>
                        simp only [↓reduceIte] at h2
                        rcases ok_bind_elim h2 with ⟨bv, hbv, h3⟩
                        have ⟨_, hgbv⟩ := slice_index_ok hbv; rw [hvv] at hgbv; rw [hgbv]
                        cases bv with
                        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h3; exact h3.1.symm
                        | true =>
                            simp only [↓reduceIte] at h3
                            rcases ok_bind_elim h3 with ⟨at_, hat, h4⟩
                            have ⟨_, hgat⟩ := vec_index_ok hat; rw [hav] at hgat
                            have hvtA : (liftFunctionV2 f).valueTypes[addr.val]? = some (liftIntTy at_) := by
                              simp [liftFunctionV2, List.getElem?_map, hgat]
                            rw [intTy_ne_spec] at h4; simp only [bind_ok] at h4
                            cases haEq : (liftIntTy at_ == .u32) with
                            | false =>
                                have hneT : (liftIntTy at_ != liftIntTy .U32) = true := by
                                  simp [bne, show liftIntTy .U32 = .u32 from rfl, haEq]
                                simp only [hneT, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h4
                                rw [hvtA]; cases (liftFunctionV2 f).valueTypes[val.val]? <;> simp [haEq, h4.1.symm]
                            | true =>
                                have hneF : (liftIntTy at_ != liftIntTy .U32) = false := by
                                  simp [bne, show liftIntTy .U32 = .u32 from rfl, haEq]
                                simp only [hneF, Bool.false_eq_true, ↓reduceIte] at h4
                                rcases memWidth_bits_spec width with ⟨wb, hwb, hwbeq⟩
                                rw [hwb] at h4; simp only [bind_ok] at h4
                                rcases ok_bind_elim h4 with ⟨vt, hvt, h5⟩
                                have ⟨_, hgvt⟩ := vec_index_ok hvt; rw [hvv] at hgvt
                                have hvtV : (liftFunctionV2 f).valueTypes[val.val]? = some (liftIntTy vt) := by
                                  simp [liftFunctionV2, List.getElem?_map, hgvt]
                                rcases intTy_bit_width_spec vt with ⟨vb, hvb, hvbeq⟩
                                rw [hvb] at h5; simp only [bind_ok] at h5
                                rw [hvtA, hvtV]
                                split at h5
                                · rename_i hgt
                                  simp only [ok.injEq, Prod.mk.injEq] at h5
                                  have hgt' : ¬((liftMemWidth width).bits ≤ (liftIntTy vt).bitWidth) := by
                                    have : vb.val < wb.val := hgt; omega
                                  simp [haEq, hgt', h5.1.symm]
                                · rename_i hle
                                  have hle' : (liftMemWidth width).bits ≤ (liftIntTy vt).bitWidth := by
                                    have : ¬(vb.val < wb.val) := hle; omega
                                  rcases ok_bind_elim h5 with ⟨i6, hi6, hrec⟩
                                  have hi6v := uscalar_add_ok hi6
                                  have hih := validate_block_instrs_at_spec m f instrs n i6 defG defB defG' defB' b
                                    (by rw [hi6v]; change instrs.val.length - (i.val + 1) = n; omega) hrec
                                  rw [hi6v] at hih; simpa [haEq, hle'] using hih
          | Call dst callee args =>
              simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
              have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
              split at h1
              · rename_i hge
                simp only [ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩
                have hge' : defG.val.length ≤ dst.val := by
                  have : (alloc.vec.Vec.len f.value_types).val ≤ (UScalar.cast .Usize dst).val := hge; omega
                rw [List.getElem?_eq_none hge']
              · rcases ok_bind_elim h1 with ⟨bd, hbd, h2⟩
                have ⟨_, hgbd⟩ := slice_index_ok hbd; rw [hdv] at hgbd; rw [hgbd]
                cases bd with
                | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; exact h2.1.symm
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, vec_deref_eq] at h2
                    rcases ok_bind_elim h2 with ⟨bc, hbc, h3⟩
                    have hbcEq := check_call_args_spec m f defB callee args.slice dst bc hbc
                    simp only [vec_slice_val] at hbcEq
                    rw [← hbcEq]
                    cases bc with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h3; exact h3.1.symm
                    | true =>
                        simp only [↓reduceIte] at h3
                        rcases ok_bind_elim h3 with ⟨dg1, hdg1, h4⟩
                        rcases ok_bind_elim h4 with ⟨db1, hdb1, h5⟩
                        rcases ok_bind_elim h5 with ⟨i4, hi4, hrec⟩
                        have ⟨_, hdg1v⟩ := slice_update_ok hdg1; rw [hdv] at hdg1v
                        have ⟨_, hdb1v⟩ := slice_update_ok hdb1; rw [hdv] at hdb1v
                        have hi4v := uscalar_add_ok hi4
                        have hih := validate_block_instrs_at_spec m f instrs n i4 dg1 db1 defG' defB' b
                          (by rw [hi4v]; change instrs.val.length - (i.val + 1) = n; omega) hrec
                        rw [hdg1v, hdb1v, hi4v] at hih; simpa using hih

private theorem validate_single_block_v2_spec (m : magnetite_ir_v2.ModuleV2)
    (f : magnetite_ir_v2.FunctionV2) (blk : magnetite_ir_v2.BlockV2)
    (defG defG' : Slice Bool) (b : Bool)
    (h : magnetite_ir_v2.validate_single_block_v2 m f blk defG = ok (b, defG')) :
    match validateSingleBlockV2 (liftModuleV2 m) (liftFunctionV2 f) (liftBlockV2 blk) defG.val with
    | some g => b = true ∧ defG'.val = g
    | none => b = false := by
  unfold magnetite_ir_v2.validate_single_block_v2 at h
  rcases ok_bind_elim h with ⟨defB0, hdb0, h1⟩
  have hdb0v : defB0.val = List.replicate f.value_types.val.length false := by
    have := vec_from_elem_ok (cl := core.clone.CloneBool) (x := false) rfl hdb0
    simpa using this
  simp only [lift, bind_ok, vec_deref_eq] at h1
  rcases ok_bind_elim h1 with ⟨⟨bp, dg1, db1⟩, hbp, h2⟩
  have hbpS := validate_block_params_at_spec blk.params.slice (alloc.vec.Vec.len f.value_types)
    blk.params.val.length 0#usize defG defB0.slice dg1 db1 bp (by simp) hbp
  simp only [vec_slice_val] at hbpS
  have hnv : (alloc.vec.Vec.len f.value_types).val = (liftFunctionV2 f).valueTypes.length := by
    simp [liftFunctionV2]
  unfold validateSingleBlockV2; dsimp only
  have hParamsEq : (liftBlockV2 blk).params = u32sToNatList (blk.params.val.drop (0#usize).val) := by
    simp [liftBlockV2]
  have hRepEq : List.replicate (alloc.vec.Vec.len f.value_types).val false = defB0.val := by
    rw [vec_len_val]; exact hdb0v.symm
  rw [← hnv, hParamsEq, hRepEq]
  cases hVbp : validateBlockParams (alloc.vec.Vec.len f.value_types).val
      (u32sToNatList (blk.params.val.drop (0#usize).val)) defG.val defB0.val with
  | none =>
      rw [hVbp] at hbpS; subst hbpS
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; exact h2.1.symm
  | some p1 =>
      rcases p1 with ⟨g1, b1⟩
      dsimp only
      rw [hVbp] at hbpS; rcases hbpS with ⟨rfl, hdg1v, hdb1v⟩
      simp only [uncurry_apply_pair, ↓reduceIte] at h2
      rcases ok_bind_elim h2 with ⟨⟨bi, dg2, db2⟩, hbi, h3⟩
      have hbiS := validate_block_instrs_at_spec m f blk.instrs.slice blk.instrs.val.length 0#usize
        dg1 db1 dg2 db2 bi (by simp) hbi
      simp only [vec_slice_val] at hbiS
      rw [hdg1v, hdb1v] at hbiS
      rw [show (liftBlockV2 blk).instrs = (blk.instrs.val.drop (0#usize).val).map liftInstrV2 by simp [liftBlockV2]]
      cases hVbi : validateBlockInstrs (liftModuleV2 m) (liftFunctionV2 f)
          ((blk.instrs.val.drop (0#usize).val).map liftInstrV2) g1 b1 with
      | none =>
          dsimp only
          rw [hVbi] at hbiS; subst hbiS
          simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h3; exact h3.1.symm
      | some p2 =>
          rcases p2 with ⟨g2, b2⟩
          dsimp only
          rw [hVbi] at hbiS; rcases hbiS with ⟨rfl, hdg2v, hdb2v⟩
          simp only [uncurry_apply_pair, ↓reduceIte] at h3
          have hdb2Len : b2.length = f.value_types.val.length := by
            have hinv : ∀ (is : List InstrV2) (g bl g' bl' : List Bool),
                validateBlockInstrs (liftModuleV2 m) (liftFunctionV2 f) is g bl = some (g', bl') →
                bl.length = f.value_types.val.length → bl'.length = f.value_types.val.length := by
              intro is; induction is with
              | nil => intro g bl g' bl' hv hbl; simp [validateBlockInstrs] at hv; rcases hv with ⟨rfl, rfl⟩; exact hbl
              | cons ins rest ih =>
                  intro g bl g' bl' hv hbl
                  unfold validateBlockInstrs at hv
                  cases hbad : (g.length != (liftFunctionV2 f).valueTypes.length || bl.length != (liftFunctionV2 f).valueTypes.length) with
                  | true => simp [hbad] at hv
                  | false =>
                    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hv
                    cases ins <;> dsimp only at hv
                    · split at hv
                      · split at hv
                        · exact ih _ _ _ _ hv (by simpa using hbl)
                        · cases hv
                      · cases hv
                    · split at hv
                      · split at hv
                        · exact ih _ _ _ _ hv (by simpa using hbl)
                        · cases hv
                      · cases hv
                    · split at hv
                      · split at hv
                        · exact ih _ _ _ _ hv (by simpa using hbl)
                        · cases hv
                      · cases hv
                    · split at hv
                      · split at hv
                        · exact ih _ _ _ _ hv (by simpa using hbl)
                        · cases hv
                      · cases hv
                    · split at hv
                      · cases hv
                      · split at hv
                        · split at hv
                          · exact ih _ _ _ _ hv (by simpa using hbl)
                          · cases hv
                        · cases hv
                    · split at hv
                      · cases hv
                      · split at hv
                        · split at hv
                          · exact ih _ _ _ _ hv hbl
                          · cases hv
                        · cases hv
                    · split at hv
                      · split at hv
                        · exact ih _ _ _ _ hv (by simpa using hbl)
                        · cases hv
                      · cases hv
            have hinvP : ∀ (ps : List Nat) (g bl g' bl' : List Bool),
                validateBlockParams (alloc.vec.Vec.len f.value_types).val ps g bl = some (g', bl') →
                bl.length = f.value_types.val.length → bl'.length = f.value_types.val.length := by
              intro ps; induction ps with
              | nil => intro g bl g' bl' hv hbl; simp [validateBlockParams] at hv; rcases hv with ⟨rfl, rfl⟩; exact hbl
              | cons p rest ih =>
                  intro g bl g' bl' hv hbl
                  unfold validateBlockParams at hv
                  split at hv
                  · cases hv
                  · cases hg : g[p]? with
                    | none => simp [hg] at hv
                    | some bv =>
                        cases bv with
                        | true => simp [hg] at hv
                        | false => simp [hg] at hv; exact ih _ _ _ _ hv (by simpa using hbl)
            exact hinv _ _ _ _ _ hVbi (hinvP _ _ _ _ _ hVbp (by simp [hdb0v]))
          cases htm : blk.term with
          | Trap =>
              rw [htm] at h3; dsimp only at h3
              simp only [ok.injEq, Prod.mk.injEq] at h3
              rcases h3 with ⟨rfl, rfl⟩
              have hFlagVal : (m.feature_flags &&& magnetite_ir_v2.codec.MINI_IR_V2_FEATURE_TRAP).val =
                  (liftModuleV2 m).featureFlags &&& 1 := by
                simp [UScalar.val_and, liftModuleV2, magnetite_ir_v2.codec.MINI_IR_V2_FEATURE_TRAP]
              have hFlagEq : ((m.feature_flags &&& magnetite_ir_v2.codec.MINI_IR_V2_FEATURE_TRAP) != 0#u32) =
                  ((liftModuleV2 m).featureFlags &&& 1 != 0) := by
                cases hc : ((m.feature_flags &&& magnetite_ir_v2.codec.MINI_IR_V2_FEATURE_TRAP) == 0#u32) with
                | true =>
                    have hz : (m.feature_flags &&& magnetite_ir_v2.codec.MINI_IR_V2_FEATURE_TRAP).val = 0 := by
                      rw [beq_iff_eq.mp hc]; rfl
                    rw [← hFlagVal, hz]; simp [bne, hc]
                | false =>
                    have hnz : (m.feature_flags &&& magnetite_ir_v2.codec.MINI_IR_V2_FEATURE_TRAP).val ≠ 0 := by
                      intro he
                      have heq : (m.feature_flags &&& magnetite_ir_v2.codec.MINI_IR_V2_FEATURE_TRAP) = 0#u32 :=
                        UScalar.eq_of_val_eq he
                      rw [heq] at hc; cases hc
                    rw [← hFlagVal]
                    have hneF : ((m.feature_flags &&& magnetite_ir_v2.codec.MINI_IR_V2_FEATURE_TRAP).val == 0) = false :=
                      beq_false_of_ne hnz
                    simp only [bne, hc, hneF, Bool.not_false]
              rw [hFlagEq]; simp only [liftBlockV2, htm, liftTermV2]
              cases ((liftModuleV2 m).featureFlags &&& 1 != 0) <;> simp [hdg2v]
          | Jump target args =>
              rw [htm] at h3; simp only [liftBlockV2, htm, liftTermV2]
              rcases ok_bind_elim h3 with ⟨b2', hb2', h4⟩
              simp only [ok.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨rfl, rfl⟩
              have he := check_edge_args_spec f db2 target args.slice b2' hb2'
              simp only [vec_slice_val] at he
              rw [hdb2v] at he; rw [← he]; cases b2' <;> simp [hdg2v]
          | BrIf cond tt ta et ea =>
              rw [htm] at h3; dsimp only at h3; simp only [liftBlockV2, htm, liftTermV2]
              have hcv : (UScalar.cast .Usize cond).val = cond.val := u32_cast_usize_val cond
              split at h3
              · rename_i hclt
                rcases ok_bind_elim h3 with ⟨bc, hbc, h4⟩
                have ⟨_, hgbc⟩ := vec_index_ok hbc
                have hgbc' : b2[cond.val]? = some bc := by rw [← hdb2v, ← hcv]; exact hgbc
                rw [hgbc']
                cases bc with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h4
                    rcases h4 with ⟨rfl, _⟩; simp
                | true =>
                    simp only [↓reduceIte] at h4
                    rcases ok_bind_elim h4 with ⟨b3, hb3, h5⟩
                    have hb3Eq := check_edge_args_spec f db2 tt ta.slice b3 hb3
                    simp only [vec_slice_val] at hb3Eq
                    rw [hdb2v] at hb3Eq; rw [← hb3Eq]
                    cases b3 with
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h5
                        rcases h5 with ⟨rfl, _⟩; simp
                    | true =>
                        simp only [↓reduceIte] at h5
                        rcases ok_bind_elim h5 with ⟨b4, hb4, h6⟩
                        simp only [ok.injEq, Prod.mk.injEq] at h6; rcases h6 with ⟨rfl, rfl⟩
                        have hb4Eq := check_edge_args_spec f db2 et ea.slice b4 hb4
                        simp only [vec_slice_val] at hb4Eq
                        rw [hdb2v] at hb4Eq; rw [← hb4Eq]
                        cases b4 <;> simp [hdg2v]
              · rename_i hcge
                simp only [ok.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨rfl, _⟩
                have hcge' : b2.length ≤ cond.val := by
                  have : ¬((UScalar.cast .Usize cond).val < (alloc.vec.Vec.len f.value_types).val) := hcge
                  have : (alloc.vec.Vec.len f.value_types).val = f.value_types.val.length := by simp
                  omega
                rw [List.getElem?_eq_none hcge']; simp
          | Return val =>
              rw [htm] at h3; dsimp only at h3; simp only [liftBlockV2, htm, liftTermV2]
              have hvv : (UScalar.cast .Usize val).val = val.val := u32_cast_usize_val val
              split at h3
              · rcases ok_bind_elim h3 with ⟨bv, hbv, h4⟩
                have ⟨_, hgbv⟩ := vec_index_ok hbv
                have hgbv' : b2[val.val]? = some bv := by rw [← hdb2v, ← hvv]; exact hgbv
                rw [hgbv']
                cases bv with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h4
                    rcases h4 with ⟨rfl, _⟩; simp
                | true =>
                    simp only [↓reduceIte] at h4
                    rcases ok_bind_elim h4 with ⟨it, hit, h5⟩
                    have ⟨_, hgit⟩ := vec_index_ok hit; rw [hvv] at hgit
                    have hvt : (liftFunctionV2 f).valueTypes[val.val]? = some (liftIntTy it) := by
                      simp [liftFunctionV2, List.getElem?_map, hgit]
                    rw [hvt]; rw [intTy_eq_spec] at h5; simp only [bind_ok, ok.injEq, Prod.mk.injEq] at h5
                    rcases h5 with ⟨rfl, rfl⟩
                    cases hEq : (liftIntTy it == liftIntTy f.ret_ty) <;> simp [liftFunctionV2, hEq, hdg2v]
              · rename_i hvge
                simp only [ok.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨rfl, _⟩
                have hvge' : b2.length ≤ val.val := by
                  have : ¬((UScalar.cast .Usize val).val < (alloc.vec.Vec.len f.value_types).val) := hvge
                  have : (alloc.vec.Vec.len f.value_types).val = f.value_types.val.length := by simp
                  omega
                rw [List.getElem?_eq_none hvge']; simp

private theorem validate_blocks_at_spec (m : magnetite_ir_v2.ModuleV2)
    (f : magnetite_ir_v2.FunctionV2) :
    ∀ (n : Nat) (bi : Std.Usize) (defG defG' : Slice Bool) (b : Bool),
      f.blocks.val.length - bi.val = n →
      magnetite_ir_v2.validate_blocks_at m f bi defG = ok (b, defG') →
      b = validateFunctionV2.go (liftModuleV2 m) (liftFunctionV2 f)
            ((f.blocks.val.drop bi.val).map liftBlockV2) defG.val
  | 0, bi, defG, defG', b, hn, h => by
      rw [magnetite_ir_v2.validate_blocks_at] at h
      have hge : bi ≥ alloc.vec.Vec.len f.blocks := by
        show (alloc.vec.Vec.len f.blocks).val ≤ bi.val; simp; omega
      simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
      have hnil : f.blocks.val.drop bi.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [hnil, validateFunctionV2.go]
  | n + 1, bi, defG, defG', b, hn, h => by
      rw [magnetite_ir_v2.validate_blocks_at] at h
      have hlt : ¬(bi ≥ alloc.vec.Vec.len f.blocks) := by
        show ¬((alloc.vec.Vec.len f.blocks).val ≤ bi.val); simp; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨bv, hbv, h1⟩
      rcases ok_bind_elim h1 with ⟨⟨bs, dg1⟩, hbs, h2⟩
      have ⟨_, hgbv⟩ := vec_index_ok hbv
      rw [list_drop_cons hgbv]; simp only [List.map_cons, validateFunctionV2.go]
      have hbsS := validate_single_block_v2_spec m f bv defG dg1 bs hbs
      cases hVs : validateSingleBlockV2 (liftModuleV2 m) (liftFunctionV2 f) (liftBlockV2 bv) defG.val with
      | none =>
          rw [hVs] at hbsS; subst hbsS
          simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h2; exact h2.1.symm
      | some g1 =>
          rw [hVs] at hbsS; rcases hbsS with ⟨rfl, hdg1v⟩
          simp only [uncurry_apply_pair, ↓reduceIte] at h2
          rcases ok_bind_elim h2 with ⟨i1, hi1, hrec⟩
          have hi1v := uscalar_add_ok hi1
          have hih := validate_blocks_at_spec m f n i1 dg1 defG' b
            (by rw [hi1v]; change f.blocks.val.length - (bi.val + 1) = n; omega) hrec
          rw [hdg1v, hi1v] at hih; exact hih

private theorem validate_function_v2_spec (m : magnetite_ir_v2.ModuleV2)
    (f : magnetite_ir_v2.FunctionV2) (b : Bool)
    (h : magnetite_ir_v2.validate_function_v2 m f = ok b) :
    b = validateFunctionV2 (liftModuleV2 m) (liftFunctionV2 f) := by
  unfold magnetite_ir_v2.validate_function_v2 at h
  simp only [vec_deref_eq] at h
  rcases ok_bind_elim h with ⟨bn, hbn, h1⟩
  have hbnEq := is_valid_ascii_name_spec f.«name».slice bn hbn
  unfold validateFunctionV2
  have hnm : (liftFunctionV2 f).«name» = bytesToList f.«name».slice.val := rfl
  have hblks : (liftFunctionV2 f).blocks = f.blocks.val.map liftBlockV2 := rfl
  have hpcL : (liftFunctionV2 f).paramCount = f.param_count.val := rfl
  have hvtL : (liftFunctionV2 f).valueTypes.length = f.value_types.val.length := by simp [liftFunctionV2]
  rw [hnm, ← hbnEq]
  cases bn with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1; subst h1; simp
  | true =>
      simp only [↓reduceIte] at h1
      simp only [alloc.vec.Vec.is_empty, bind_ok] at h1
      split at h1
      · rename_i hemp
        simp only [ok.injEq] at h1; subst h1
        have hnil : f.blocks.val = [] := List.eq_nil_of_length_eq_zero (by simpa using hemp)
        simp [hblks, hnil]
      · rename_i hne
        have hne' : (liftFunctionV2 f).blocks.isEmpty = false := by
          rw [hblks]; cases hbs : f.blocks.val with
          | nil => simp [hbs] at hne
          | cons _ _ => rfl
        rw [hne']; simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        rcases ok_bind_elim h1 with ⟨b0, hb0, h2⟩
        have ⟨_, hgb0⟩ := vec_index_ok hb0
        have hgb0L : (liftFunctionV2 f).blocks[0]? = some (liftBlockV2 b0) := by
          rw [hblks, List.getElem?_map]; exact congrArg (Option.map liftBlockV2) (by simpa using hgb0)
        rw [hgb0L]; dsimp only
        simp only [lift, bind_ok] at h2
        have hpl : (alloc.vec.Vec.len b0.params).val = b0.params.val.length := by simp
        have hpc : (UScalar.cast .Usize f.param_count).val = f.param_count.val := u32_cast_usize_val f.param_count
        split at h2
        · rename_i hneP
          simp only [ok.injEq] at h2; subst h2
          have hneP' : b0.params.val.length ≠ f.param_count.val := by have := uscalar_bne_true hneP; omega
          simp [liftBlockV2, u32sToNatList, hpcL, bne, beq_false_of_ne hneP']
        · rename_i heqP
          have heqP' : b0.params.val.length = f.param_count.val := by have := uscalar_bne_false heqP; omega
          simp only [liftBlockV2, u32sToNatList, List.length_map, hpcL, heqP', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          rcases ok_bind_elim h2 with ⟨dg0, hdg0, h3⟩
          have hdg0v : dg0.val = List.replicate f.value_types.val.length false := by
            simpa using vec_from_elem_ok (cl := core.clone.CloneBool) (x := false) rfl hdg0
          simp only [uncurry_apply_pair, alloc.vec.Vec.deref_mut] at h3
          rcases ok_bind_elim h3 with ⟨⟨b2, dgEnd⟩, hb2, h4⟩
          simp only [uncurry_apply_pair, ok.injEq] at h4; subst h4
          have hSpec := validate_blocks_at_spec m f f.blocks.val.length 0#usize dg0.slice dgEnd b2 (by simp) hb2
          rw [hblks, hvtL]; simpa [hdg0v] using hSpec

private theorem validate_functions_at_spec (m : magnetite_ir_v2.ModuleV2) :
    ∀ (n : Nat) (fi : Std.Usize) (b : Bool),
      m.functions.val.length - fi.val = n →
      magnetite_ir_v2.validate_functions_at m fi = ok b →
      b = ((m.functions.val.drop fi.val).map liftFunctionV2).all (validateFunctionV2 (liftModuleV2 m))
  | 0, fi, b, hn, h => by
      rw [magnetite_ir_v2.validate_functions_at] at h
      have hge : fi ≥ alloc.vec.Vec.len m.functions := by
        show (alloc.vec.Vec.len m.functions).val ≤ fi.val; simp; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; subst h
      have hnil : m.functions.val.drop fi.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [hnil]
  | n + 1, fi, b, hn, h => by
      rw [magnetite_ir_v2.validate_functions_at] at h
      have hlt : ¬(fi ≥ alloc.vec.Vec.len m.functions) := by
        show ¬((alloc.vec.Vec.len m.functions).val ≤ fi.val); simp; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨fv, hfv, h1⟩
      rcases ok_bind_elim h1 with ⟨bf, hbf, h2⟩
      have ⟨_, hgfv⟩ := vec_index_ok hfv
      rw [list_drop_cons hgfv]; simp only [List.map_cons, List.all_cons]
      have hbfEq := validate_function_v2_spec m fv bf hbf
      rw [← hbfEq]
      cases bf with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h2; subst h2; simp
      | true =>
          simp only [↓reduceIte, Bool.true_and] at h2 ⊢
          rcases ok_bind_elim h2 with ⟨i1, hi1, hrec⟩
          have hi1v := uscalar_add_ok hi1
          have hih := validate_functions_at_spec m n i1 b
            (by rw [hi1v]; change m.functions.val.length - (fi.val + 1) = n; omega) hrec
          rw [hi1v] at hih; exact hih

theorem validate_v2_module_spec (m : magnetite_ir_v2.ModuleV2) (b : Bool)
    (h : magnetite_ir_v2.validate_v2_module m = ok b) :
    b = validateModuleV2 (liftModuleV2 m) := by
  unfold magnetite_ir_v2.validate_v2_module at h
  unfold validateModuleV2 miniIrV2Version
  have hmv : (liftModuleV2 m).version = m.version.val := rfl
  have hmf : (liftModuleV2 m).featureFlags = m.feature_flags.val := rfl
  have hme : (liftModuleV2 m).entryFunc = m.entry_func.val := rfl
  have hmfs : (liftModuleV2 m).functions = m.functions.val.map liftFunctionV2 := rfl
  rw [hmv, hmf, hme]
  split at h
  · rename_i hne
    simp only [ok.injEq] at h; subst h
    have hne' : m.version.val ≠ 2 := by
      have := uscalar_bne_true hne
      simpa [magnetite_ir_v2.MINI_IR_V2_VERSION] using this
    simp [beq_false_of_ne hne']
  · rename_i heqV
    have heqV' : m.version.val = 2 := by
      have := uscalar_bne_false heqV
      simpa [magnetite_ir_v2.MINI_IR_V2_VERSION] using this
    simp only [heqV', beq_self_eq_true, Bool.true_and]
    simp only [lift, bind_ok] at h
    have hUnknownFlags : ∀ x : Std.U32,
        ((x &&& ~~~magnetite_ir_v2.codec.MINI_IR_V2_KNOWN_FEATURE_FLAGS) != 0#u32) =
        !decide (x.val ≤ 1) := by
      intro x
      have hv : (x &&& ~~~magnetite_ir_v2.codec.MINI_IR_V2_KNOWN_FEATURE_FLAGS).val =
          x.val &&& (4294967294 : Nat) := by
        rw [UScalar.val_and]
        have hnot : (~~~magnetite_ir_v2.codec.MINI_IR_V2_KNOWN_FEATURE_FLAGS).val = 4294967294 := by
          unfold magnetite_ir_v2.codec.MINI_IR_V2_KNOWN_FEATURE_FLAGS magnetite_ir_v2.codec.MINI_IR_V2_FEATURE_TRAP
          show (~~~(1#u32)).val = 4294967294
          rfl
        rw [hnot]
      have hxlt : x.val < 4294967296 := x.hBounds
      have hiff : (x.val &&& 4294967294) = 0 ↔ x.val ≤ 1 := by
        constructor
        · intro h0
          have hbit : ∀ k, 1 ≤ k → x.val.testBit k = false := by
            intro k hk
            by_cases hk32 : k < 32
            · have ht := congrArg (fun n => n.testBit k) h0
              rw [Nat.testBit_and] at ht
              have hmask : (4294967294 : Nat).testBit k = true := by
                have hmem : ∀ j ∈ List.range 32, 1 ≤ j → (4294967294 : Nat).testBit j = true := by decide
                exact hmem k (List.mem_range.mpr hk32) hk
              simpa [hmask] using ht
            · have hge : 32 ≤ k := Nat.le_of_not_lt hk32
              exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hxlt (by
                simpa using Nat.pow_le_pow_right (n := 2) (by omega) hge))
          have heq : x.val = x.val % 2 := by
            apply Nat.eq_of_testBit_eq; intro k
            cases k with
            | zero => simp [Nat.testBit_zero]
            | succ k' =>
                rw [hbit (k' + 1) (Nat.succ_le_succ (Nat.zero_le _))]
                symm
                exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by omega))
                  (by have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ k' + 1 by omega); simpa using this))
          omega
        · intro hle
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hx0 | hx1
          · simp [hx0]
          · simp [hx1]
      by_cases hle : x.val ≤ 1
      · have hz : (x &&& ~~~magnetite_ir_v2.codec.MINI_IR_V2_KNOWN_FEATURE_FLAGS) = 0#u32 :=
          UScalar.eq_of_val_eq (by rw [hv]; exact hiff.mpr hle)
        simp [hz, hle]
      · have hnz : (x &&& ~~~magnetite_ir_v2.codec.MINI_IR_V2_KNOWN_FEATURE_FLAGS) ≠ 0#u32 :=
          fun he => hle (hiff.mp (by rw [← hv, he]; rfl))
        simp [bne, beq_false_of_ne hnz, hle]
    split at h
    · rename_i hneF
      simp only [ok.injEq] at h; subst h
      rw [hUnknownFlags] at hneF
      have hgt : ¬(m.feature_flags.val ≤ 1) := by simpa using hneF
      simp [hgt]
    · rename_i heqF
      rw [hUnknownFlags] at heqF
      have hle : m.feature_flags.val ≤ 1 := by simpa using heqF
      simp only [hle, decide_true, Bool.true_and]
      simp only [alloc.vec.Vec.is_empty, bind_ok] at h
      split at h
      · rename_i hemp
        simp only [ok.injEq] at h; subst h
        have hnil : m.functions.val = [] := List.eq_nil_of_length_eq_zero (by simpa using hemp)
        simp [hmfs, hnil]
      · rename_i hneM
        have hneM' : (liftModuleV2 m).functions.isEmpty = false := by
          rw [hmfs]; cases hfs : m.functions.val with
          | nil => simp [hfs] at hneM
          | cons _ _ => rfl
        rw [hneM']; simp only [Bool.not_false, Bool.true_and]
        have hev : (UScalar.cast .Usize m.entry_func).val = m.entry_func.val := u32_cast_usize_val m.entry_func
        have hfl : (alloc.vec.Vec.len m.functions).val = m.functions.val.length := by simp
        split at h
        · rename_i hge
          simp only [ok.injEq] at h; subst h
          have hge' : ¬(m.entry_func.val < (liftModuleV2 m).functions.length) := by
            have : (alloc.vec.Vec.len m.functions).val ≤ (UScalar.cast .Usize m.entry_func).val := hge
            rw [hmfs]; simp; omega
          have hdecF : decide (m.entry_func.val < (liftModuleV2 m).functions.length) = false := decide_eq_false hge'
          simp [hdecF]
        · rename_i hlt
          have hlt' : m.entry_func.val < (liftModuleV2 m).functions.length := by
            have : ¬((alloc.vec.Vec.len m.functions).val ≤ (UScalar.cast .Usize m.entry_func).val) := hlt
            rw [hmfs]; simp; omega
          simp only [hlt', decide_true, Bool.true_and]
          rw [hmfs]
          simpa using validate_functions_at_spec m m.functions.val.length 0#usize b (by simp) h

/-! ## 5. Evaluator Refinement (`magnetite_ir_v2.eval_v2_module` → `evalModuleV2`) -/

private theorem mem_load_le_loop_spec (mem : Slice Std.U8) (n_usize a : Std.Usize)
    (hnLe : n_usize.val ≤ 8) :
    ∀ (k : Nat) (acc : Std.U64) (i : Std.Usize) (res : Std.U64),
      n_usize.val - i.val = k →
      magnetite_ir_v2.mem_load_le_loop mem n_usize a acc i = ok res →
      u64ToUInt64 res = memLoadLE.go (bytesToList mem.val) n_usize.val a.val i.val (u64ToUInt64 acc)
  | 0, acc, i, res, hk, h => by
      unfold magnetite_ir_v2.mem_load_le_loop at h
      rw [loop] at h; unfold magnetite_ir_v2.mem_load_le_loop.body at h
      have hge : ¬(i < n_usize) := by show ¬(i.val < n_usize.val); omega
      simp only [hge, ↓reduceIte, bind_ok, ok.injEq] at h; subst h
      unfold memLoadLE.go; simp [show ¬(i.val < n_usize.val) by omega]
  | k + 1, acc, i, res, hk, h => by
      unfold magnetite_ir_v2.mem_load_le_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.mem_load_le_loop.body at hcf
      have hlt : i < n_usize := by show i.val < n_usize.val; omega
      simp only [hlt, ↓reduceIte] at hcf
      rcases ok_bind_elim hcf with ⟨i1, hi1, h1⟩
      rcases ok_bind_elim h1 with ⟨b8, hb8, h2⟩
      simp only [lift, bind_ok] at h2
      rcases ok_bind_elim h2 with ⟨sh, hsh, h3⟩
      rcases ok_bind_elim h3 with ⟨shv, hshv, h4⟩
      rcases ok_bind_elim h4 with ⟨i5, hi5, h5⟩
      simp only [ok.injEq] at h5; subst h5
      dsimp only at hloop
      have hi1v := uscalar_add_ok hi1
      have ⟨_, hgb8⟩ := slice_index_ok hb8
      have hshv' := uscalar_mul_ok hsh
      have hi3v : (UScalar.cast .U32 i).val = i.val := usize_cast_u32_val (by omega)
      have ⟨_, hShEq⟩ := u64_shl_u32_eq hshv
      have hi5v : i5.val = i.val + 1 := uscalar_add_ok hi5
      have hih := mem_load_le_loop_spec mem n_usize a hnLe k (acc ||| shv) i5 res
        (by omega) hloop
      unfold memLoadLE.go
      simp only [show i.val < n_usize.val by omega, ↓reduceIte]
      rw [hih, hi5v]
      have hbyte : ((bytesToList mem.val).getD (a.val + i.val) 0).toUInt64 =
          u64ToUInt64 (UScalar.cast .U64 b8) := by
        rw [u8_cast_u64_eq]
        have hget : (bytesToList mem.val)[a.val + i.val]? = some (u8ToUInt8 b8) := by
          simp [bytesToList, List.getElem?_map, ← hi1v, hgb8]
        simp [List.getD, hget]
      have hshift : (u32ToUInt32 sh).toUInt64 = UInt64.ofNat (i.val * 8) := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        show (u32ToUInt32 sh).toUInt64.toNat = (UInt64.ofNat (i.val * 8)).toNat
        rw [UInt32.toNat_toUInt64, u32ToUInt32_toNat, hshv', hi3v]
        show i.val * 8 = (i.val * 8) % 2 ^ 64
        exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [u64ToUInt64_or, hShEq, hshift, ← hbyte]

theorem mem_load_le_spec (mem : Slice Std.U8) (addr : Std.U32) (width : magnetite_ir_v2.MemWidth)
    (v : Std.U64) (h : magnetite_ir_v2.mem_load_le mem addr width = ok (.Ok v)) :
    memLoadLE (bytesToList mem.val) (u32ToUInt32 addr) (liftMemWidth width) = .ok (u64ToUInt64 v) := by
  unfold magnetite_ir_v2.mem_load_le at h
  rcases memWidth_bytes_spec width with ⟨n, hn, hneq⟩
  rw [hn] at h; simp only [bind_ok] at h
  rcases ok_bind_elim h with ⟨rem, hrem, h1⟩
  have ⟨_, hremv⟩ := uscalar_rem_ok hrem
  unfold memLoadLE; dsimp only
  have hMod : (u32ToUInt32 addr).toNat % (liftMemWidth width).bytes = rem.val := by
    rw [u32ToUInt32_toNat, ← hneq, hremv]
  split at h1
  · simp only [ok.injEq] at h1; cases h1
  · rename_i hrem0
    have hremZ : rem.val = 0 := by
      cases hc : (rem == 0#u32) with
      | true => exact congrArg UScalar.val (beq_iff_eq.mp hc)
      | false => simp [bne, hc] at hrem0
    rw [hMod, hremZ]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    simp only [lift, bind_ok] at h1
    have hnu : (UScalar.cast .Usize n).val = (liftMemWidth width).bytes := by rw [u32_cast_usize_val, hneq]
    have hau : (UScalar.cast .Usize addr).val = addr.val := u32_cast_usize_val addr
    have hml : (Slice.len mem).val = mem.val.length := slice_len_val mem
    have hml' : (bytesToList mem.val).length = mem.val.length := List.length_map _
    split at h1
    · simp only [ok.injEq] at h1; cases h1
    · rename_i hle1
      have hle1' : (liftMemWidth width).bytes ≤ mem.val.length := by
        have : ¬(mem.val.length < (UScalar.cast .Usize n).val) := by
          simpa [hml] using hle1
        omega
      rcases ok_bind_elim h1 with ⟨i3, hi3, h2⟩
      have ⟨_, hi3v⟩ := uscalar_sub_ok hi3
      split at h2
      · simp only [ok.injEq] at h2; cases h2
      · rename_i hle2
        have hle2' : addr.val ≤ mem.val.length - (liftMemWidth width).bytes := by
          have : ¬(i3.val < (UScalar.cast .Usize addr).val) := hle2
          omega
        rcases ok_bind_elim h2 with ⟨acc, hacc, h3⟩
        simp only [ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
        have hnbLe : (UScalar.cast .Usize n).val ≤ 8 := by rw [hnu]; cases width <;> decide
        have hLoop := mem_load_le_loop_spec mem (UScalar.cast .Usize n) (UScalar.cast .Usize addr) hnbLe
          (UScalar.cast .Usize n).val 0#u64 0#usize acc (by simp) hacc
        have hCond : (decide ((liftMemWidth width).bytes > (bytesToList mem.val).length) ||
            decide ((u32ToUInt32 addr).toNat > (bytesToList mem.val).length - (liftMemWidth width).bytes)) = false := by
          rw [hml', u32ToUInt32_toNat]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hLoop, hnu, hau]; rfl

private theorem mem_store_le_loop_spec (val : Std.U64) (n_usize a : Std.Usize)
    (hnLe : n_usize.val ≤ 8) :
    ∀ (k : Nat) (mem mem' : Slice Std.U8) (i : Std.Usize),
      n_usize.val - i.val = k →
      magnetite_ir_v2.mem_store_le_loop mem val n_usize a i = ok mem' →
      bytesToList mem'.val = memStoreLE.go (u64ToUInt64 val) n_usize.val a.val i.val (bytesToList mem.val)
  | 0, mem, mem', i, hk, h => by
      unfold magnetite_ir_v2.mem_store_le_loop at h
      rw [loop] at h; unfold magnetite_ir_v2.mem_store_le_loop.body at h
      have hge : ¬(i < n_usize) := by show ¬(i.val < n_usize.val); omega
      simp only [hge, ↓reduceIte, bind_ok, ok.injEq] at h; subst h
      unfold memStoreLE.go; simp [show ¬(i.val < n_usize.val) by omega]
  | k + 1, mem, mem', i, hk, h => by
      unfold magnetite_ir_v2.mem_store_le_loop at h
      rw [loop] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      unfold magnetite_ir_v2.mem_store_le_loop.body at hcf
      have hlt : i < n_usize := by show i.val < n_usize.val; omega
      simp only [hlt, ↓reduceIte, lift, bind_ok] at hcf
      rcases ok_bind_elim hcf with ⟨sh, hsh, h1⟩
      rcases ok_bind_elim h1 with ⟨shr, hshr, h2⟩
      rcases ok_bind_elim h2 with ⟨i4, hi4, h3⟩
      rcases ok_bind_elim h3 with ⟨s, hs, h4⟩
      rcases ok_bind_elim h4 with ⟨i6, hi6, h5⟩
      simp only [ok.injEq] at h5; subst h5
      dsimp only at hloop
      have hshv := uscalar_mul_ok hsh
      have hi1v : (UScalar.cast .U32 i).val = i.val := usize_cast_u32_val (by omega)
      have ⟨_, hShrEq⟩ := u64_shr_u32_eq hshr
      have hi4v := uscalar_add_ok hi4
      have ⟨_, hsv⟩ := slice_update_ok hs
      have hi6v : i6.val = i.val + 1 := uscalar_add_ok hi6
      have hih := mem_store_le_loop_spec val n_usize a hnLe k s mem' i6
        (by omega) hloop
      unfold memStoreLE.go
      simp only [show i.val < n_usize.val by omega, ↓reduceIte]
      rw [hih, hi6v]
      have hshift : (u32ToUInt32 sh).toUInt64 = UInt64.ofNat (i.val * 8) := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        show (u32ToUInt32 sh).toUInt64.toNat = (UInt64.ofNat (i.val * 8)).toNat
        rw [UInt32.toNat_toUInt64, u32ToUInt32_toNat, hshv, hi1v]
        show i.val * 8 = (i.val * 8) % 2 ^ 64
        exact (Nat.mod_eq_of_lt (by omega)).symm
      have hbyte : u8ToUInt8 (UScalar.cast .U8 (shr &&& 255#u64)) =
          ((u64ToUInt64 val >>> UInt64.ofNat (i.val * 8)) &&& 0xFF).toUInt8 := by
        rw [u64_cast_u8_eq, u64ToUInt64_and, hShrEq, hshift]; rfl
      have hSet : bytesToList s.val =
          (bytesToList mem.val).set (a.val + i.val) (((u64ToUInt64 val >>> UInt64.ofNat (i.val * 8)) &&& 0xFF).toUInt8) := by
        rw [hsv, hi4v, bytesToList, List.map_set, hbyte]; rfl
      rw [hSet]

theorem mem_store_le_spec (mem mem' : Slice Std.U8) (addr : Std.U32)
    (width : magnetite_ir_v2.MemWidth) (val : Std.U64)
    (h : magnetite_ir_v2.mem_store_le mem addr width val = ok (.Ok (), mem')) :
    memStoreLE (bytesToList mem.val) (u32ToUInt32 addr) (liftMemWidth width) (u64ToUInt64 val) =
      .ok (bytesToList mem'.val) := by
  unfold magnetite_ir_v2.mem_store_le at h
  rcases memWidth_bytes_spec width with ⟨n, hn, hneq⟩
  rw [hn] at h; simp only [bind_ok] at h
  rcases ok_bind_elim h with ⟨rem, hrem, h1⟩
  have ⟨_, hremv⟩ := uscalar_rem_ok hrem
  unfold memStoreLE; dsimp only
  have hMod : (u32ToUInt32 addr).toNat % (liftMemWidth width).bytes = rem.val := by
    rw [u32ToUInt32_toNat, ← hneq, hremv]
  split at h1
  · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
  · rename_i hrem0
    have hremZ : rem.val = 0 := by
      cases hc : (rem == 0#u32) with
      | true => exact congrArg UScalar.val (beq_iff_eq.mp hc)
      | false => simp [bne, hc] at hrem0
    rw [hMod, hremZ]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    simp only [lift, bind_ok] at h1
    have hnu : (UScalar.cast .Usize n).val = (liftMemWidth width).bytes := by rw [u32_cast_usize_val, hneq]
    have hau : (UScalar.cast .Usize addr).val = addr.val := u32_cast_usize_val addr
    have hml : (Slice.len mem).val = mem.val.length := slice_len_val mem
    have hml' : (bytesToList mem.val).length = mem.val.length := List.length_map _
    split at h1
    · simp only [ok.injEq, Prod.mk.injEq] at h1; cases h1.1
    · rename_i hle1
      have hle1' : (liftMemWidth width).bytes ≤ mem.val.length := by
        have : ¬(mem.val.length < (UScalar.cast .Usize n).val) := by simpa [hml] using hle1
        omega
      rcases ok_bind_elim h1 with ⟨i3, hi3, h2⟩
      have ⟨_, hi3v⟩ := uscalar_sub_ok hi3
      split at h2
      · simp only [ok.injEq, Prod.mk.injEq] at h2; cases h2.1
      · rename_i hle2
        have hle2' : addr.val ≤ mem.val.length - (liftMemWidth width).bytes := by
          have : ¬(i3.val < (UScalar.cast .Usize addr).val) := hle2
          omega
        rcases ok_bind_elim h2 with ⟨m1, hm1, h3⟩
        simp only [ok.injEq, Prod.mk.injEq] at h3; rcases h3 with ⟨_, rfl⟩
        have hnbLe : (UScalar.cast .Usize n).val ≤ 8 := by rw [hnu]; cases width <;> decide
        have hLoop := mem_store_le_loop_spec val (UScalar.cast .Usize n) (UScalar.cast .Usize addr) hnbLe
          (UScalar.cast .Usize n).val mem m1 0#usize (by simp) hm1
        have hCond : (decide ((liftMemWidth width).bytes > (bytesToList mem.val).length) ||
            decide ((u32ToUInt32 addr).toNat > (bytesToList mem.val).length - (liftMemWidth width).bytes)) = false := by
          rw [hml', u32ToUInt32_toNat]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hLoop, hnu, hau]; rfl

private theorem bind_params_at_spec (vts : Slice magnetite_ir_v2.IntTy)
    (params : Slice Std.U32) (vals : Slice Std.U64) :
    ∀ (k : Nat) (i : Std.Usize) (env envOut : alloc.vec.Vec Std.U64),
      params.val.length - i.val = k →
      params.val.length = vals.val.length →
      magnetite_ir_v2.bind_params_at vts params vals i env = ok (.Ok envOut) →
      bindParams.go (vts.val.map liftIntTy)
        (u32sToNatList (params.val.drop i.val))
        (u64sToList (vals.val.drop i.val))
        (u64sToList env.val) = .ok (u64sToList envOut.val)
  | 0, i, env, envOut, hk, hlen, h => by
      rw [magnetite_ir_v2.bind_params_at] at h
      have hge : i ≥ Slice.len params := by show (Slice.len params).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      have hnilP : params.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      have hnilV : vals.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [hnilP, hnilV, u32sToNatList, u64sToList, bindParams.go]
  | k + 1, i, env, envOut, hk, hlen, h => by
      rw [magnetite_ir_v2.bind_params_at] at h
      have hlt : ¬(i ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      have hltV : ¬(i ≥ Slice.len vals) := by show ¬((Slice.len vals).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, hltV, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i3, hi3, h1⟩
      simp only [lift, bind_ok] at h1
      have ⟨_, hgp⟩ := slice_index_ok hi3
      have hpv : (UScalar.cast .Usize i3).val = i3.val := u32_cast_usize_val i3
      split at h1
      · simp only [ok.injEq] at h1; cases h1
      · rename_i hpltE
        split at h1
        · simp only [ok.injEq] at h1; cases h1
        · rcases ok_bind_elim h1 with ⟨it, hit, h2⟩
          rcases ok_bind_elim h2 with ⟨i6, hi6, h3⟩
          rcases ok_bind_elim h3 with ⟨i7, hi7, h4⟩
          rcases ok_bind_elim h4 with ⟨⟨_, back⟩, hmut, h5⟩
          rcases ok_bind_elim h5 with ⟨i8, hi8, hrec⟩
          have ⟨_, hgit⟩ := slice_index_ok hit; rw [hpv] at hgit
          have ⟨_, hgv⟩ := slice_index_ok hi6
          rcases mask_val_spec it i6 with ⟨mv, hmv, hmveq⟩
          rw [hmv] at hi7; simp only [ok.injEq] at hi7; subst hi7
          have ⟨hpltE', _, hback⟩ := vec_index_mut_ok hmut; rw [hpv] at hpltE'
          have hi8v := uscalar_add_ok hi8
          rw [list_drop_cons hgp, list_drop_cons hgv]
          simp only [u32sToNatList, u64sToList, List.map_cons, bindParams.go]
          have hpltL : i3.val < (env.val.map u64ToUInt64).length := by simpa using hpltE'
          have hvt : (vts.val.map liftIntTy)[i3.val]? = some (liftIntTy it) := by
            simp [List.getElem?_map, hgit]
          simp only [hpltL, ↓reduceIte, hvt]
          have hih := bind_params_at_spec vts params vals k i8 (back mv) envOut
            (by rw [hi8v]; change params.val.length - (i.val + 1) = k; omega) hlen hrec
          have hset : u64sToList (back mv).val = (env.val.map u64ToUInt64).set i3.val (maskVal (liftIntTy it) (u64ToUInt64 i6)) := by
            rw [hback mv, hpv, u64sToList, List.map_set, hmveq]
          rw [hset, hi8v] at hih; exact hih

theorem bind_params_spec (num_vals : Std.Usize) (vts : Slice magnetite_ir_v2.IntTy)
    (params : Slice Std.U32) (vals : Slice Std.U64) (env : alloc.vec.Vec Std.U64)
    (h : magnetite_ir_v2.bind_params num_vals vts params vals = ok (.Ok env)) :
    bindParams num_vals.val (vts.val.map liftIntTy) (u32sToNatList params.val) (u64sToList vals.val) =
      .ok (u64sToList env.val) := by
  unfold magnetite_ir_v2.bind_params at h; dsimp only at h
  unfold bindParams
  split at h
  · simp only [ok.injEq] at h; cases h
  · rename_i heq
    have heq' : params.val.length = vals.val.length := by
      have := uscalar_bne_false heq
      rwa [slice_len_val, slice_len_val] at this
    rcases ok_bind_elim h with ⟨env0, henv0, h1⟩
    have henv0v : env0.val = List.replicate num_vals.val 0#u64 :=
      vec_from_elem_ok (cl := core.clone.CloneU64) (x := 0#u64) rfl henv0
    have hSpec := bind_params_at_spec vts params vals params.val.length 0#usize env0 env (by simp) heq' h1
    simp only [u32sToNatList, u64sToList, List.length_map, heq', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hrep : u64sToList env0.val = List.replicate num_vals.val 0 := by
      rw [henv0v, u64sToList, List.map_replicate]; rfl
    rw [hrep] at hSpec
    simpa [u32sToNatList, u64sToList] using hSpec

private theorem gather_args_at_spec (env : Slice Std.U64) (arg_ids : Slice Std.U32) :
    ∀ (k : Nat) (i : Std.Usize) (out res : alloc.vec.Vec Std.U64),
      arg_ids.val.length - i.val = k →
      magnetite_ir_v2.gather_args_at env arg_ids i out = ok (.Ok res) →
      ∃ tail, gatherArgs (u64sToList env.val) (u32sToNatList (arg_ids.val.drop i.val)) = .ok tail ∧
        u64sToList res.val = u64sToList out.val ++ tail
  | 0, i, out, res, hk, h => by
      rw [magnetite_ir_v2.gather_args_at] at h
      have hge : i ≥ Slice.len arg_ids := by show (Slice.len arg_ids).val ≤ i.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      have hnil : arg_ids.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      exact ⟨[], by simp [hnil, u32sToNatList, gatherArgs], by simp⟩
  | k + 1, i, out, res, hk, h => by
      rw [magnetite_ir_v2.gather_args_at] at h
      have hlt : ¬(i ≥ Slice.len arg_ids) := by show ¬((Slice.len arg_ids).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i2, hi2, h1⟩
      simp only [lift, bind_ok] at h1
      have ⟨_, hga⟩ := slice_index_ok hi2
      have hidv : (UScalar.cast .Usize i2).val = i2.val := u32_cast_usize_val i2
      split at h1
      · simp only [ok.injEq] at h1; cases h1
      · rcases ok_bind_elim h1 with ⟨v, hv, h2⟩
        rcases ok_bind_elim h2 with ⟨out1, hout1, h3⟩
        rcases ok_bind_elim h3 with ⟨i5, hi5, hrec⟩
        have ⟨_, hgv⟩ := slice_index_ok hv; rw [hidv] at hgv
        have hout1v := vec_push_ok hout1
        have hi5v := uscalar_add_ok hi5
        rcases gather_args_at_spec env arg_ids k i5 out1 res
          (by rw [hi5v]; change arg_ids.val.length - (i.val + 1) = k; omega) hrec with ⟨tail, hgaT, hresEq⟩
        rw [list_drop_cons hga]; simp only [u32sToNatList, List.map_cons, gatherArgs]
        have hgvL : (u64sToList env.val)[i2.val]? = some (u64ToUInt64 v) := by
          simp [u64sToList, List.getElem?_map, hgv]
        rw [hgvL]
        have hgaT' : gatherArgs (u64sToList env.val) (List.map (fun x => x.val) (arg_ids.val.drop (i.val + 1))) = .ok tail := by
          simpa [u32sToNatList, hi5v] using hgaT
        refine ⟨u64ToUInt64 v :: tail, by dsimp only; rw [hgaT'], ?_⟩
        rw [hresEq, hout1v, u64sToList, List.map_append]; simp [u64sToList]

theorem gather_args_spec (env : Slice Std.U64) (arg_ids : Slice Std.U32)
    (res : alloc.vec.Vec Std.U64) (h : magnetite_ir_v2.gather_args env arg_ids = ok (.Ok res)) :
    gatherArgs (u64sToList env.val) (u32sToNatList arg_ids.val) = .ok (u64sToList res.val) := by
  unfold magnetite_ir_v2.gather_args at h
  rcases gather_args_at_spec env arg_ids arg_ids.val.length 0#usize (alloc.vec.Vec.new Std.U64) res (by simp) h with
    ⟨tail, hga, hEq⟩
  have hnil : u64sToList (alloc.vec.Vec.new Std.U64).val = [] := rfl
  rw [hnil, List.nil_append] at hEq
  simpa [hEq] using hga

private theorem eval_v2_module_loop_spec (init_mem : Slice Std.U8) :
    ∀ (k : Nat) (mem res : alloc.vec.Vec Std.U8) (i : Std.Usize),
      init_mem.val.length - i.val = k →
      magnetite_ir_v2.eval_v2_module_loop init_mem mem i = ok res →
      res.val = mem.val ++ init_mem.val.drop i.val
  | 0, mem, res, i, hk, h => by
      unfold magnetite_ir_v2.eval_v2_module_loop at h
      rw [loop] at h; unfold magnetite_ir_v2.eval_v2_module_loop.body at h
      have hge : ¬(i < Slice.len init_mem) := by show ¬(i.val < (Slice.len init_mem).val); rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, bind_ok, ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
  | k + 1, mem, res, i, hk, h => by
      unfold magnetite_ir_v2.eval_v2_module_loop at h
      rw [loop] at h; unfold magnetite_ir_v2.eval_v2_module_loop.body at h
      have hlt : i < Slice.len init_mem := by show i.val < (Slice.len init_mem).val; rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨cf, hcf, hloop⟩
      rcases ok_bind_elim hcf with ⟨b8, hb8, h1⟩
      rcases ok_bind_elim h1 with ⟨mem1, hmem1, h2⟩
      rcases ok_bind_elim h2 with ⟨i3, hi3, h3⟩
      simp only [ok.injEq] at h3; subst h3
      have ⟨_, hgb⟩ := slice_index_ok hb8
      have hmem1v := vec_push_ok hmem1
      have hi3v := uscalar_add_ok hi3
      have hih := eval_v2_module_loop_spec init_mem k mem1 res i3
        (by rw [hi3v]; change init_mem.val.length - (i.val + 1) = k; omega) hloop
      rw [hih, hmem1v, hi3v, list_drop_cons hgb]; simp

private def BlockEvalRefines (m : magnetite_ir_v2.ModuleV2) (F : Nat) : Prop :=
  (∀ (f : magnetite_ir_v2.FunctionV2) (fi : Nat) (block_idx : Std.U32)
    (env : alloc.vec.Vec Std.U64) (mem : alloc.vec.Vec Std.U8) (fuel : Std.U32)
    (retVal : Std.U64) (memOut : alloc.vec.Vec Std.U8) (remFuel : Std.U32),
    fuel.val ≤ F →
    m.functions.val[fi]? = some f →
    magnetite_ir_v2.eval_block_v2 m f block_idx env mem fuel = ok (.Ok (retVal, memOut, remFuel)) →
    evalV2Core (liftModuleV2 m) fuel.val (bytesToList mem.val)
      (.block fi block_idx.val (u64sToList env.val)) =
      .ok (u64ToUInt64 retVal, bytesToList memOut.val, remFuel.val)) ∧
  (∀ (f : magnetite_ir_v2.FunctionV2) (fi : Nat) (block_idx : Std.U32)
    (env : alloc.vec.Vec Std.U64) (mem : alloc.vec.Vec Std.U8) (fuel : Std.U32),
    fuel.val ≤ F →
    m.functions.val[fi]? = some f →
    magnetite_ir_v2.eval_block_v2 m f block_idx env mem fuel = ok (.Err .Trapped) →
    evalV2Core (liftModuleV2 m) fuel.val (bytesToList mem.val)
      (.block fi block_idx.val (u64sToList env.val)) = .error .trapped)

private theorem block_eval_refines_step (m : magnetite_ir_v2.ModuleV2) (F : Nat)
    (ih : ∀ F' < F, BlockEvalRefines m F') : BlockEvalRefines m F := by
  -- Step A: `eval_func_v2` at `fuel.val ≤ F`
  have hFunc : ∀ (callee : Std.U32) (args : Slice Std.U64) (mem : alloc.vec.Vec Std.U8)
      (fuel : Std.U32) (rv : Std.U64) (memOut : alloc.vec.Vec Std.U8) (remFuel : Std.U32),
      fuel.val ≤ F →
      magnetite_ir_v2.eval_func_v2 m callee args mem fuel = ok (.Ok (rv, memOut, remFuel)) →
      evalFuncV2 (liftModuleV2 m) callee.val (u64sToList args.val) (bytesToList mem.val) fuel.val =
        .ok (u64ToUInt64 rv, bytesToList memOut.val, remFuel.val) := by
    intro callee args mem fuel rv memOut remFuel hF h
    rw [magnetite_ir_v2.eval_func_v2] at h
    split at h
    · simp only [ok.injEq] at h; cases h
    · rename_i hfnz
      have hfPos : 0 < fuel.val := by
        cases hc : fuel.val with
        | zero => exfalso; exact hfnz (UScalar.eq_of_val_eq hc)
        | succ _ => omega
      simp only [lift, bind_ok] at h
      have hcv : (UScalar.cast .Usize callee).val = callee.val := u32_cast_usize_val callee
      split at h
      · simp only [ok.injEq] at h; cases h
      · rcases ok_bind_elim h with ⟨cf, hcf, h1⟩
        have ⟨_, hgcf⟩ := vec_index_ok hcf; rw [hcv] at hgcf
        simp only [alloc.vec.Vec.is_empty, bind_ok] at h1
        split at h1
        · simp only [ok.injEq] at h1; cases h1
        · rcases ok_bind_elim h1 with ⟨b0, hb0, h2⟩
          have ⟨_, hgb0⟩ := vec_index_ok hb0
          simp only [vec_deref_eq] at h2
          rcases ok_bind_elim h2 with ⟨r, hr, h3⟩
          cases r with
          | Err e => exact absurd (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h3) (try_branch_err_from_residual e _)
          | Ok cenv =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h3
            rcases ok_bind_elim h3 with ⟨fuel', hfuel', hblk⟩
            have ⟨_, hfuel'v⟩ := uscalar_sub_ok hfuel'
            have hbp := bind_params_spec (alloc.vec.Vec.len cf.value_types) cf.value_types.slice
              b0.params.slice args cenv hr
            have hEvBlk := (ih fuel'.val (by rw [hfuel'v]; change fuel.val - 1 < F; omega)).1
              cf callee.val 0#u32 cenv mem fuel' rv memOut remFuel (Nat.le_refl _) hgcf hblk
            have hF' : fuel.val = fuel'.val + 1 := by rw [hfuel'v]; change fuel.val = fuel.val - 1 + 1; omega
            rw [hF']; unfold evalFuncV2; dsimp only
            have hgcfL : (liftModuleV2 m).functions[callee.val]? = some (liftFunctionV2 cf) := by
              simp [liftModuleV2, List.getElem?_map, hgcf]
            have hgb0L : (liftFunctionV2 cf).blocks[0]? = some (liftBlockV2 b0) := by
              simp only [liftFunctionV2, List.getElem?_map]; exact congrArg (Option.map liftBlockV2) (by simpa using hgb0)
            rw [hgcfL]; dsimp only; rw [hgb0L]
            have hbp' : bindParams (liftFunctionV2 cf).valueTypes.length (liftFunctionV2 cf).valueTypes
                (liftBlockV2 b0).params (u64sToList args.val) = .ok (u64sToList cenv.val) := by
              simpa [liftFunctionV2, liftBlockV2] using hbp
            dsimp only; rw [hbp']; exact hEvBlk
  -- Step B: `eval_jump_v2` at `rem_fuel.val ≤ F`
  have hJump : ∀ (f : magnetite_ir_v2.FunctionV2) (fi : Nat) (target : Std.U32)
      (args : Slice Std.U32) (env2 : Slice Std.U64) (mem2 : alloc.vec.Vec Std.U8)
      (rem_fuel : Std.U32) (rv : Std.U64) (memOut : alloc.vec.Vec Std.U8) (rfOut : Std.U32),
      rem_fuel.val ≤ F →
      m.functions.val[fi]? = some f →
      magnetite_ir_v2.eval_jump_v2 m f target args env2 mem2 rem_fuel = ok (.Ok (rv, memOut, rfOut)) →
      ∃ fuel' tb nextArgs nextEnv,
        rem_fuel.val = fuel' + 1 ∧
        (liftFunctionV2 f).blocks[target.val]? = some tb ∧
        gatherArgs (u64sToList env2.val) (u32sToNatList args.val) = .ok nextArgs ∧
        bindParams (liftFunctionV2 f).valueTypes.length (liftFunctionV2 f).valueTypes tb.params nextArgs = .ok nextEnv ∧
        evalV2Core (liftModuleV2 m) fuel' (bytesToList mem2.val) (.block fi target.val nextEnv) =
          .ok (u64ToUInt64 rv, bytesToList memOut.val, rfOut.val) := by
    intro f fi target args env2 mem2 rem_fuel rv memOut rfOut hF hfi h
    rw [magnetite_ir_v2.eval_jump_v2] at h
    split at h
    · simp only [ok.injEq] at h; cases h
    · rename_i hfnz
      have hfPos : 0 < rem_fuel.val := by
        cases hc : rem_fuel.val with
        | zero => exfalso; exact hfnz (UScalar.eq_of_val_eq hc)
        | succ _ => omega
      simp only [lift, bind_ok] at h
      have htv : (UScalar.cast .Usize target).val = target.val := u32_cast_usize_val target
      split at h
      · simp only [ok.injEq] at h; cases h
      · rcases ok_bind_elim h with ⟨r, hr, h1⟩
        cases r with
        | Err e => exact absurd (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h1) (try_branch_err_from_residual e _)
        | Ok gargs =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h1
          rcases ok_bind_elim h1 with ⟨tb, htb, h2⟩
          have ⟨_, hgtb⟩ := vec_index_ok htb; rw [htv] at hgtb
          simp only [vec_deref_eq] at h2
          rcases ok_bind_elim h2 with ⟨r1, hr1, h3⟩
          cases r1 with
          | Err e => exact absurd (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h3) (try_branch_err_from_residual e _)
          | Ok nenv =>
            simp only [bind_ok] at h3
            rcases ok_bind_elim h3 with ⟨i2, hi2, hblk⟩
            have ⟨_, hi2v⟩ := uscalar_sub_ok hi2
            have hga := gather_args_spec env2 args gargs hr
            have hbp := bind_params_spec (alloc.vec.Vec.len f.value_types) f.value_types.slice
              tb.params.slice gargs.slice nenv hr1
            have hEvBlk := (ih i2.val (by rw [hi2v]; change rem_fuel.val - 1 < F; omega)).1
              f fi target nenv mem2 i2 rv memOut rfOut (Nat.le_refl _) hfi hblk
            refine ⟨i2.val, liftBlockV2 tb, u64sToList gargs.val, u64sToList nenv.val,
              by rw [hi2v]; change rem_fuel.val = rem_fuel.val - 1 + 1; omega,
              by simp [liftFunctionV2, List.getElem?_map, hgtb], hga,
              by simpa [liftFunctionV2, liftBlockV2] using hbp, hEvBlk⟩
  -- Step C: `eval_instrs_v2` at `fuel.val ≤ F`
  have hInstrs : ∀ (f : magnetite_ir_v2.FunctionV2) (fi blockIdx : Nat)
      (instrs : Slice magnetite_ir_v2.InstrV2) (n : Nat) (idx : Std.Usize)
      (env env2 : alloc.vec.Vec Std.U64) (mem mem2 : alloc.vec.Vec Std.U8)
      (fuel rem_fuel : Std.U32),
      instrs.val.length - idx.val = n →
      fuel.val ≤ F →
      magnetite_ir_v2.eval_instrs_v2 m f instrs idx env mem fuel = ok (.Ok (env2, mem2, rem_fuel)) →
      rem_fuel.val ≤ fuel.val ∧
      ∀ (out : Except EvalErrorV2 (UInt64 × List UInt8 × Nat)),
        evalV2Core (liftModuleV2 m) rem_fuel.val (bytesToList mem2.val)
          (.instrs fi blockIdx [] (u64sToList env2.val)) = out →
        evalV2Core (liftModuleV2 m) fuel.val (bytesToList mem.val)
          (.instrs fi blockIdx ((instrs.val.drop idx.val).map liftInstrV2) (u64sToList env.val)) = out := by
    intro f fi blockIdx instrs n
    induction n with
    | zero =>
        intro idx env env2 mem mem2 fuel rem_fuel hn hF h
        rw [magnetite_ir_v2.eval_instrs_v2] at h
        have hge : idx ≥ Slice.len instrs := by show (Slice.len instrs).val ≤ idx.val; rw [slice_len_val]; omega
        simp only [hge, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have hnil : instrs.val.drop idx.val = [] := List.drop_eq_nil_of_le (by omega)
        exact ⟨Nat.le_refl _, fun _ hout => by simpa [hnil] using hout⟩
    | succ k ihI =>
        intro idx env env2 mem mem2 fuel rem_fuel hn hF h
        rw [magnetite_ir_v2.eval_instrs_v2] at h
        have hlt : ¬(idx ≥ Slice.len instrs) := by show ¬((Slice.len instrs).val ≤ idx.val); rw [slice_len_val]; omega
        simp only [hlt, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨iv, hiv, h1⟩
        have ⟨_, hgiv⟩ := slice_index_ok hiv
        rw [list_drop_cons hgiv]; simp only [List.map_cons]
        cases iv with
        | Const dst ty val =>
            simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
            have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
            split at h1
            · simp only [ok.injEq] at h1; cases h1
            · rcases ok_bind_elim h1 with ⟨mv, hmv, h2⟩
              rcases ok_bind_elim h2 with ⟨⟨_, back⟩, hmut, h3⟩
              rcases ok_bind_elim h3 with ⟨i3, hi3, hrec⟩
              rcases mask_val_spec ty val with ⟨mv', hmv', hmveq⟩
              rw [hmv'] at hmv; simp only [ok.injEq] at hmv; subst mv'
              have ⟨hdlt, _, hback⟩ := vec_index_mut_ok hmut; rw [hdv] at hdlt
              have hi3v := uscalar_add_ok hi3
              have ⟨hFle, hCont⟩ := ihI i3 (back mv) env2 mem mem2 fuel rem_fuel
                (by rw [hi3v]; change instrs.val.length - (idx.val + 1) = k; omega) hF hrec
              refine ⟨hFle, fun out hout => ?_⟩
              unfold evalV2Core; dsimp only
              have hdltL : dst.val < (u64sToList env.val).length := by simpa [u64sToList] using hdlt
              simp only [hdltL, ↓reduceIte]
              have hEnv1 : u64sToList (back mv).val = (u64sToList env.val).set dst.val (maskVal (liftIntTy ty) (u64ToUInt64 val)) := by
                rw [hback mv, hdv, u64sToList, List.map_set, hmveq]; rfl
              rw [← hEnv1, ← show i3.val = idx.val + 1 from hi3v]
              exact hCont out hout
        | Copy dst src =>
            simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
            have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
            have hsv : (UScalar.cast .Usize src).val = src.val := u32_cast_usize_val src
            split at h1
            · simp only [ok.injEq] at h1; cases h1
            · split at h1
              · simp only [ok.injEq] at h1; cases h1
              · rcases ok_bind_elim h1 with ⟨sv, hsv', h2⟩
                rcases ok_bind_elim h2 with ⟨⟨_, back⟩, hmut, h3⟩
                rcases ok_bind_elim h3 with ⟨i4, hi4, hrec⟩
                have ⟨_, hgsv⟩ := vec_index_ok hsv'; rw [hsv] at hgsv
                have ⟨hdlt, _, hback⟩ := vec_index_mut_ok hmut; rw [hdv] at hdlt
                have hi4v := uscalar_add_ok hi4
                have ⟨hFle, hCont⟩ := ihI i4 (back sv) env2 mem mem2 fuel rem_fuel
                  (by rw [hi4v]; change instrs.val.length - (idx.val + 1) = k; omega) hF hrec
                refine ⟨hFle, fun out hout => ?_⟩
                unfold evalV2Core; dsimp only
                have hgsL : (u64sToList env.val)[src.val]? = some (u64ToUInt64 sv) := by
                  simp [u64sToList, List.getElem?_map, hgsv]
                have hdltL : dst.val < (u64sToList env.val).length := by simpa [u64sToList] using hdlt
                rw [hgsL]; simp only [hdltL, ↓reduceIte]
                have hEnv1 : u64sToList (back sv).val = (u64sToList env.val).set dst.val (u64ToUInt64 sv) := by
                  rw [hback sv, hdv, u64sToList, List.map_set]; rfl
                rw [← hEnv1, ← show i4.val = idx.val + 1 from hi4v]
                exact hCont out hout
        | Binary dst op opTy lhs rhs =>
            simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
            have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
            have hlv : (UScalar.cast .Usize lhs).val = lhs.val := u32_cast_usize_val lhs
            have hrv : (UScalar.cast .Usize rhs).val = rhs.val := u32_cast_usize_val rhs
            split at h1
            · simp only [ok.injEq] at h1; cases h1
            · split at h1
              · simp only [ok.injEq] at h1; cases h1
              · split at h1
                · simp only [ok.injEq] at h1; cases h1
                · rcases ok_bind_elim h1 with ⟨lv, hlv', h2⟩
                  rcases ok_bind_elim h2 with ⟨rv, hrv', h3⟩
                  rcases ok_bind_elim h3 with ⟨bv, hbv, h4⟩
                  rcases ok_bind_elim h4 with ⟨⟨_, back⟩, hmut, h5⟩
                  rcases ok_bind_elim h5 with ⟨i7, hi7, hrec⟩
                  have ⟨_, hglv⟩ := vec_index_ok hlv'; rw [hlv] at hglv
                  have ⟨_, hgrv⟩ := vec_index_ok hrv'; rw [hrv] at hgrv
                  have hbvEq := eval_binop_v2_spec op opTy lv rv bv hbv
                  have ⟨hdlt, _, hback⟩ := vec_index_mut_ok hmut; rw [hdv] at hdlt
                  have hi7v := uscalar_add_ok hi7
                  have ⟨hFle, hCont⟩ := ihI i7 (back bv) env2 mem mem2 fuel rem_fuel
                    (by rw [hi7v]; change instrs.val.length - (idx.val + 1) = k; omega) hF hrec
                  refine ⟨hFle, fun out hout => ?_⟩
                  unfold evalV2Core; dsimp only
                  have hglL : (u64sToList env.val)[lhs.val]? = some (u64ToUInt64 lv) := by
                    simp [u64sToList, List.getElem?_map, hglv]
                  have hgrL : (u64sToList env.val)[rhs.val]? = some (u64ToUInt64 rv) := by
                    simp [u64sToList, List.getElem?_map, hgrv]
                  have hdltL : dst.val < (u64sToList env.val).length := by simpa [u64sToList] using hdlt
                  rw [hglL, hgrL]; simp only [hdltL, ↓reduceIte]
                  have hEnv1 : u64sToList (back bv).val =
                      (u64sToList env.val).set dst.val (evalBinOpV2 (liftBinOpV2 op) (liftIntTy opTy) (u64ToUInt64 lv) (u64ToUInt64 rv)) := by
                    rw [hback bv, hdv, u64sToList, List.map_set, hbvEq]; rfl
                  rw [← hEnv1, ← show i7.val = idx.val + 1 from hi7v]
                  exact hCont out hout
        | Cast dst op srcTy dstTy src =>
            simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
            have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
            have hsv : (UScalar.cast .Usize src).val = src.val := u32_cast_usize_val src
            split at h1
            · simp only [ok.injEq] at h1; cases h1
            · split at h1
              · simp only [ok.injEq] at h1; cases h1
              · rcases ok_bind_elim h1 with ⟨sv, hsv', h2⟩
                rcases ok_bind_elim h2 with ⟨cv, hcv, h3⟩
                rcases ok_bind_elim h3 with ⟨⟨_, back⟩, hmut, h4⟩
                rcases ok_bind_elim h4 with ⟨i5, hi5, hrec⟩
                have ⟨_, hgsv⟩ := vec_index_ok hsv'; rw [hsv] at hgsv
                have hcvEq := eval_cast_v2_spec op srcTy dstTy sv cv hcv
                have ⟨hdlt, _, hback⟩ := vec_index_mut_ok hmut; rw [hdv] at hdlt
                have hi5v := uscalar_add_ok hi5
                have ⟨hFle, hCont⟩ := ihI i5 (back cv) env2 mem mem2 fuel rem_fuel
                  (by rw [hi5v]; change instrs.val.length - (idx.val + 1) = k; omega) hF hrec
                refine ⟨hFle, fun out hout => ?_⟩
                unfold evalV2Core; dsimp only
                have hgsL : (u64sToList env.val)[src.val]? = some (u64ToUInt64 sv) := by
                  simp [u64sToList, List.getElem?_map, hgsv]
                have hdltL : dst.val < (u64sToList env.val).length := by simpa [u64sToList] using hdlt
                rw [hgsL]; simp only [hdltL, ↓reduceIte]
                have hEnv1 : u64sToList (back cv).val =
                    (u64sToList env.val).set dst.val (evalCastV2 (liftCastOp op) (liftIntTy srcTy) (liftIntTy dstTy) (u64ToUInt64 sv)) := by
                  rw [hback cv, hdv, u64sToList, List.map_set, hcvEq]; rfl
                rw [← hEnv1, ← show i5.val = idx.val + 1 from hi5v]
                exact hCont out hout
        | Load dst width signed dstTy addr =>
            simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
            have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
            have hav : (UScalar.cast .Usize addr).val = addr.val := u32_cast_usize_val addr
            split at h1
            · simp only [ok.injEq] at h1; cases h1
            · split at h1
              · simp only [ok.injEq] at h1; cases h1
              · rcases ok_bind_elim h1 with ⟨av, hav', h2⟩
                simp only [vec_deref_eq] at h2
                rcases ok_bind_elim h2 with ⟨r, hr, h3⟩
                cases r with
                | Err e => exact absurd (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h3) (try_branch_err_from_residual e _)
                | Ok raw =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h3
                  rcases ok_bind_elim h3 with ⟨loaded, hld, h5⟩
                  rcases ok_bind_elim h5 with ⟨⟨_, back⟩, hmut, h6⟩
                  rcases ok_bind_elim h6 with ⟨i5, hi5, hrec⟩
                  have ⟨_, hgav⟩ := vec_index_ok hav'; rw [hav] at hgav
                  have hLoad := mem_load_le_spec mem.slice (UScalar.cast .U32 av) width raw hr
                  rw [u64_cast_u32_eq, vec_slice_val] at hLoad
                  have hLoadedEq : u64ToUInt64 loaded =
                      if signed then maskVal (liftIntTy dstTy) (sextToU64 (liftMemWidth width).asIntTy (u64ToUInt64 raw))
                      else maskVal (liftIntTy dstTy) (u64ToUInt64 raw) := by
                    cases signed with
                    | true =>
                        simp only [↓reduceIte] at hld ⊢
                        rcases memWidth_as_int_ty_spec width with ⟨wt, hwt, hwteq⟩
                        rcases sext_to_u64_spec wt raw with ⟨sx, hsx, hsxeq⟩
                        rcases mask_val_spec dstTy sx with ⟨mv, hmv, hmveq⟩
                        rw [hwt] at hld; simp only [bind_ok] at hld
                        rw [hsx] at hld; simp only [bind_ok] at hld
                        rw [hmv] at hld; simp only [ok.injEq] at hld; subst hld
                        rw [hmveq, hsxeq, hwteq]
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hld ⊢
                        rcases mask_val_spec dstTy raw with ⟨mv, hmv, hmveq⟩
                        rw [hmv] at hld; simp only [ok.injEq] at hld; subst hld; exact hmveq
                  have ⟨hdlt, _, hback⟩ := vec_index_mut_ok hmut; rw [hdv] at hdlt
                  have hi5v := uscalar_add_ok hi5
                  have ⟨hFle, hCont⟩ := ihI i5 (back loaded) env2 mem mem2 fuel rem_fuel
                    (by rw [hi5v]; change instrs.val.length - (idx.val + 1) = k; omega) hF hrec
                  refine ⟨hFle, fun out hout => ?_⟩
                  unfold evalV2Core; dsimp only
                  have hgaL : (u64sToList env.val)[addr.val]? = some (u64ToUInt64 av) := by
                    simp [u64sToList, List.getElem?_map, hgav]
                  have hdltL : dst.val < (u64sToList env.val).length := by simpa [u64sToList] using hdlt
                  rw [hgaL]; simp only [hdltL, ↓reduceIte, hLoad]
                  have hEnv1 : u64sToList (back loaded).val =
                      (u64sToList env.val).set dst.val
                        (if signed then maskVal (liftIntTy dstTy) (sextToU64 (liftMemWidth width).asIntTy (u64ToUInt64 raw))
                         else maskVal (liftIntTy dstTy) (u64ToUInt64 raw)) := by
                    rw [hback loaded, hdv, u64sToList, List.map_set, hLoadedEq]; rfl
                  rw [← hEnv1, ← show i5.val = idx.val + 1 from hi5v]
                  exact hCont out hout
        | Store width addr val =>
            simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
            have hav : (UScalar.cast .Usize addr).val = addr.val := u32_cast_usize_val addr
            have hvv : (UScalar.cast .Usize val).val = val.val := u32_cast_usize_val val
            split at h1
            · simp only [ok.injEq] at h1; cases h1
            · split at h1
              · simp only [ok.injEq] at h1; cases h1
              · rcases ok_bind_elim h1 with ⟨av, hav', h2⟩
                rcases ok_bind_elim h2 with ⟨vv, hvv', h3⟩
                rcases ok_bind_elim h3 with ⟨⟨r, s1⟩, hst, h4⟩
                cases r with
                | Err e => exact absurd (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h4) (try_branch_err_from_residual e _)
                | Ok u =>
                  cases u
                  simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h4
                  rcases ok_bind_elim h4 with ⟨i6, hi6, hrec⟩
                  have ⟨_, hgav⟩ := vec_index_ok hav'; rw [hav] at hgav
                  have ⟨_, hgvv⟩ := vec_index_ok hvv'; rw [hvv] at hgvv
                  have hStore := mem_store_le_spec mem.slice s1 (UScalar.cast .U32 av) width vv hst
                  rw [u64_cast_u32_eq, vec_slice_val] at hStore
                  have hi6v := uscalar_add_ok hi6
                  have ⟨hFle, hCont⟩ := ihI i6 env env2 { slice := s1 } mem2 fuel rem_fuel
                    (by rw [hi6v]; change instrs.val.length - (idx.val + 1) = k; omega) hF hrec
                  refine ⟨hFle, fun out hout => ?_⟩
                  unfold evalV2Core; dsimp only
                  have hgaL : (u64sToList env.val)[addr.val]? = some (u64ToUInt64 av) := by
                    simp [u64sToList, List.getElem?_map, hgav]
                  have hgvL : (u64sToList env.val)[val.val]? = some (u64ToUInt64 vv) := by
                    simp [u64sToList, List.getElem?_map, hgvv]
                  rw [hgaL, hgvL]; simp only [hStore]
                  rw [← show i6.val = idx.val + 1 from hi6v]
                  exact hCont out hout
        | Call dst callee args =>
            simp only [lift, bind_ok, vec_deref_eq] at h1; dsimp only [liftInstrV2]
            have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
            split at h1
            · simp only [ok.injEq] at h1; cases h1
            · rcases ok_bind_elim h1 with ⟨r, hr, h2⟩
              cases r with
              | Err e => exact absurd (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h2) (try_branch_err_from_residual e _)
              | Ok cargs =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h2
                rcases ok_bind_elim h2 with ⟨r1, hr1, h4⟩
                cases r1 with
                | Err e => exact absurd (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h4) (try_branch_err_from_residual e _)
                | Ok p1 =>
                  rcases p1 with ⟨rv, mem1, rf1⟩
                  simp only [bind_ok] at h4
                  rcases ok_bind_elim h4 with ⟨⟨_, back⟩, hmut, h6⟩
                  rcases ok_bind_elim h6 with ⟨i2, hi2, hrec⟩
                  have hga := gather_args_spec env.slice args.slice cargs hr
                  have hEf := hFunc callee cargs.slice mem fuel rv mem1 rf1 hF hr1
                  simp only [vec_slice_val] at hEf
                  -- Unpack `evalFuncV2` to get `fuel.val = fuel' + 1` and `rf1.val ≤ fuel'`
                  have hEfProps : ∃ fuel' cf cb0 cenv,
                      fuel.val = fuel' + 1 ∧
                      (liftModuleV2 m).functions[callee.val]? = some cf ∧
                      cf.blocks[0]? = some cb0 ∧
                      bindParams cf.valueTypes.length cf.valueTypes cb0.params (u64sToList cargs.val) = .ok cenv ∧
                      evalV2Core (liftModuleV2 m) fuel' (bytesToList mem.val) (.block callee.val 0 cenv) =
                        .ok (u64ToUInt64 rv, bytesToList mem1.val, rf1.val) ∧
                      rf1.val ≤ fuel' := by
                    cases hfv : fuel.val with
                    | zero => rw [hfv] at hEf; simp [evalFuncV2] at hEf
                    | succ fuel' =>
                        rw [hfv] at hEf; unfold evalFuncV2 at hEf; dsimp only at hEf
                        cases hcf : (liftModuleV2 m).functions[callee.val]? with
                        | none => rw [hcf] at hEf; simp at hEf
                        | some cf =>
                            rw [hcf] at hEf; dsimp only at hEf
                            cases hcb : cf.blocks[0]? with
                            | none => rw [hcb] at hEf; simp at hEf
                            | some cb0 =>
                                rw [hcb] at hEf; dsimp only at hEf
                                cases hbp : bindParams cf.valueTypes.length cf.valueTypes cb0.params (u64sToList cargs.val) with
                                | error _ => rw [hbp] at hEf; simp at hEf
                                | ok cenv =>
                                    rw [hbp] at hEf; dsimp only at hEf
                                    have hrfLe := (Magnetite.Proofs.Rv32iV2Lowering.evalV2Core_props hEf).2.2
                                    exact ⟨fuel', cf, cb0, cenv, rfl, rfl, hcb, hbp, hEf, hrfLe⟩
                  rcases hEfProps with ⟨fuel', cf, cb0, cenv, hfv, hcf, hcb, hbp, hEvC, hrfLe⟩
                  have ⟨hdlt, _, hback⟩ := vec_index_mut_ok hmut; rw [hdv] at hdlt
                  have hi2v := uscalar_add_ok hi2
                  have ⟨hFle, hCont⟩ := ihI i2 (back rv) env2 mem1 mem2 rf1 rem_fuel
                    (by rw [hi2v]; change instrs.val.length - (idx.val + 1) = k; omega) (by omega) hrec
                  refine ⟨by omega, fun out hout => ?_⟩
                  rw [hfv]; unfold evalV2Core; dsimp only
                  have hdltL : dst.val < (u64sToList env.val).length := by simpa [u64sToList] using hdlt
                  have hga' : gatherArgs (u64sToList env.val) (u32sToNatList args.val) = .ok (u64sToList cargs.val) := hga
                  simp only [hdltL, ↓reduceIte, hga', hcf, hcb, hbp, hEvC]
                  have hmin : min rf1.val fuel' = rf1.val := Nat.min_eq_left hrfLe
                  rw [hmin]
                  have hEnv1 : u64sToList (back rv).val = (u64sToList env.val).set dst.val (u64ToUInt64 rv) := by
                    rw [hback rv, hdv, u64sToList, List.map_set]; rfl
                  rw [← hEnv1, ← show i2.val = idx.val + 1 from hi2v]
                  exact hCont out hout
  -- Step A': `eval_func_v2` trapped at `fuel.val ≤ F`
  have hFuncTrap : ∀ (callee : Std.U32) (args : Slice Std.U64) (mem : alloc.vec.Vec Std.U8)
      (fuel : Std.U32),
      fuel.val ≤ F →
      magnetite_ir_v2.eval_func_v2 m callee args mem fuel = ok (.Err .Trapped) →
      evalFuncV2 (liftModuleV2 m) callee.val (u64sToList args.val) (bytesToList mem.val) fuel.val =
        .error .trapped := by
    intro callee args mem fuel hF h
    rw [magnetite_ir_v2.eval_func_v2] at h
    split at h
    · simp only [ok.injEq] at h; cases h
    · rename_i hfnz
      have hfPos : 0 < fuel.val := by
        cases hc : fuel.val with
        | zero => exfalso; exact hfnz (UScalar.eq_of_val_eq hc)
        | succ _ => omega
      simp only [lift, bind_ok] at h
      have hcv : (UScalar.cast .Usize callee).val = callee.val := u32_cast_usize_val callee
      split at h
      · simp only [ok.injEq] at h; cases h
      · rcases ok_bind_elim h with ⟨cf, hcf, h1⟩
        have ⟨_, hgcf⟩ := vec_index_ok hcf; rw [hcv] at hgcf
        simp only [alloc.vec.Vec.is_empty, bind_ok] at h1
        split at h1
        · simp only [ok.injEq] at h1; cases h1
        · rcases ok_bind_elim h1 with ⟨b0, hb0, h2⟩
          have ⟨_, hgb0⟩ := vec_index_ok hb0
          simp only [vec_deref_eq] at h2
          rcases ok_bind_elim h2 with ⟨r, hr, h3⟩
          cases r with
          | Err e =>
              have he : e = .Trapped := try_branch_err_from_residual_err e .Trapped
                (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h3)
              subst he; exact absurd hr (bind_params_ne_trapped _ _ _ _)
          | Ok cenv =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h3
            rcases ok_bind_elim h3 with ⟨fuel', hfuel', hblk⟩
            have ⟨_, hfuel'v⟩ := uscalar_sub_ok hfuel'
            have hbp := bind_params_spec (alloc.vec.Vec.len cf.value_types) cf.value_types.slice
              b0.params.slice args cenv hr
            have hEvBlk := (ih fuel'.val (by rw [hfuel'v]; change fuel.val - 1 < F; omega)).2
              cf callee.val 0#u32 cenv mem fuel' (Nat.le_refl _) hgcf hblk
            have hF' : fuel.val = fuel'.val + 1 := by rw [hfuel'v]; change fuel.val = fuel.val - 1 + 1; omega
            rw [hF']; unfold evalFuncV2; dsimp only
            have hgcfL : (liftModuleV2 m).functions[callee.val]? = some (liftFunctionV2 cf) := by
              simp [liftModuleV2, List.getElem?_map, hgcf]
            have hgb0L : (liftFunctionV2 cf).blocks[0]? = some (liftBlockV2 b0) := by
              simp only [liftFunctionV2, List.getElem?_map]; exact congrArg (Option.map liftBlockV2) (by simpa using hgb0)
            rw [hgcfL]; dsimp only; rw [hgb0L]
            have hbp' : bindParams (liftFunctionV2 cf).valueTypes.length (liftFunctionV2 cf).valueTypes
                (liftBlockV2 b0).params (u64sToList args.val) = .ok (u64sToList cenv.val) := by
              simpa [liftFunctionV2, liftBlockV2] using hbp
            dsimp only; rw [hbp']; exact hEvBlk
  -- Step B': `eval_jump_v2` trapped at `rem_fuel.val ≤ F`
  have hJumpTrap : ∀ (f : magnetite_ir_v2.FunctionV2) (fi : Nat) (target : Std.U32)
      (args : Slice Std.U32) (env2 : Slice Std.U64) (mem2 : alloc.vec.Vec Std.U8)
      (rem_fuel : Std.U32),
      rem_fuel.val ≤ F →
      m.functions.val[fi]? = some f →
      magnetite_ir_v2.eval_jump_v2 m f target args env2 mem2 rem_fuel = ok (.Err .Trapped) →
      ∃ fuel' tb nextArgs nextEnv,
        rem_fuel.val = fuel' + 1 ∧
        (liftFunctionV2 f).blocks[target.val]? = some tb ∧
        gatherArgs (u64sToList env2.val) (u32sToNatList args.val) = .ok nextArgs ∧
        bindParams (liftFunctionV2 f).valueTypes.length (liftFunctionV2 f).valueTypes tb.params nextArgs = .ok nextEnv ∧
        evalV2Core (liftModuleV2 m) fuel' (bytesToList mem2.val) (.block fi target.val nextEnv) =
          .error .trapped := by
    intro f fi target args env2 mem2 rem_fuel hF hfi h
    rw [magnetite_ir_v2.eval_jump_v2] at h
    split at h
    · simp only [ok.injEq] at h; cases h
    · rename_i hfnz
      have hfPos : 0 < rem_fuel.val := by
        cases hc : rem_fuel.val with
        | zero => exfalso; exact hfnz (UScalar.eq_of_val_eq hc)
        | succ _ => omega
      simp only [lift, bind_ok] at h
      have htv : (UScalar.cast .Usize target).val = target.val := u32_cast_usize_val target
      split at h
      · simp only [ok.injEq] at h; cases h
      · rcases ok_bind_elim h with ⟨r, hr, h1⟩
        cases r with
        | Err e =>
            have he : e = .Trapped := try_branch_err_from_residual_err e .Trapped
              (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h1)
            subst he; exact absurd hr (gather_args_ne_trapped _ _)
        | Ok gargs =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h1
          rcases ok_bind_elim h1 with ⟨tb, htb, h2⟩
          have ⟨_, hgtb⟩ := vec_index_ok htb; rw [htv] at hgtb
          simp only [vec_deref_eq] at h2
          rcases ok_bind_elim h2 with ⟨r1, hr1, h3⟩
          cases r1 with
          | Err e =>
              have he : e = .Trapped := try_branch_err_from_residual_err e .Trapped
                (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h3)
              subst he; exact absurd hr1 (bind_params_ne_trapped _ _ _ _)
          | Ok nenv =>
            simp only [bind_ok] at h3
            rcases ok_bind_elim h3 with ⟨i2, hi2, hblk⟩
            have ⟨_, hi2v⟩ := uscalar_sub_ok hi2
            have hga := gather_args_spec env2 args gargs hr
            have hbp := bind_params_spec (alloc.vec.Vec.len f.value_types) f.value_types.slice
              tb.params.slice gargs.slice nenv hr1
            have hEvBlk := (ih i2.val (by rw [hi2v]; change rem_fuel.val - 1 < F; omega)).2
              f fi target nenv mem2 i2 (Nat.le_refl _) hfi hblk
            refine ⟨i2.val, liftBlockV2 tb, u64sToList gargs.val, u64sToList nenv.val,
              by rw [hi2v]; change rem_fuel.val = rem_fuel.val - 1 + 1; omega,
              by simp [liftFunctionV2, List.getElem?_map, hgtb], hga,
              by simpa [liftFunctionV2, liftBlockV2] using hbp, hEvBlk⟩
  -- Step C': `eval_instrs_v2` trapped at `fuel.val ≤ F`
  have hInstrsTrap : ∀ (f : magnetite_ir_v2.FunctionV2) (fi blockIdx : Nat)
      (instrs : Slice magnetite_ir_v2.InstrV2) (n : Nat) (idx : Std.Usize)
      (env : alloc.vec.Vec Std.U64) (mem : alloc.vec.Vec Std.U8) (fuel : Std.U32),
      instrs.val.length - idx.val = n →
      fuel.val ≤ F →
      magnetite_ir_v2.eval_instrs_v2 m f instrs idx env mem fuel = ok (.Err .Trapped) →
      evalV2Core (liftModuleV2 m) fuel.val (bytesToList mem.val)
        (.instrs fi blockIdx ((instrs.val.drop idx.val).map liftInstrV2) (u64sToList env.val)) =
        .error .trapped := by
    intro f fi blockIdx instrs n
    induction n with
    | zero =>
        intro idx env mem fuel hn _ h
        rw [magnetite_ir_v2.eval_instrs_v2] at h
        have hge : idx ≥ Slice.len instrs := by show (Slice.len instrs).val ≤ idx.val; rw [slice_len_val]; omega
        simp [hge] at h
    | succ k ihI =>
        intro idx env mem fuel hn hF h
        rw [magnetite_ir_v2.eval_instrs_v2] at h
        have hlt : ¬(idx ≥ Slice.len instrs) := by show ¬((Slice.len instrs).val ≤ idx.val); rw [slice_len_val]; omega
        simp only [hlt, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨iv, hiv, h1⟩
        have ⟨_, hgiv⟩ := slice_index_ok hiv
        rw [list_drop_cons hgiv]; simp only [List.map_cons]
        cases iv with
        | Const dst ty val =>
            simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
            have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
            split at h1
            · simp at h1
            · rcases ok_bind_elim h1 with ⟨mv, hmv, h2⟩
              rcases ok_bind_elim h2 with ⟨⟨_, back⟩, hmut, h3⟩
              rcases ok_bind_elim h3 with ⟨i3, hi3, hrec⟩
              rcases mask_val_spec ty val with ⟨mv', hmv', hmveq⟩
              rw [hmv'] at hmv; simp only [ok.injEq] at hmv; subst mv'
              have ⟨hdlt, _, hback⟩ := vec_index_mut_ok hmut; rw [hdv] at hdlt
              have hi3v := uscalar_add_ok hi3
              unfold evalV2Core; dsimp only
              have hdltL : dst.val < (u64sToList env.val).length := by simpa [u64sToList] using hdlt
              simp only [hdltL, ↓reduceIte]
              have hEnv1 : u64sToList (back mv).val = (u64sToList env.val).set dst.val (maskVal (liftIntTy ty) (u64ToUInt64 val)) := by
                rw [hback mv, hdv, u64sToList, List.map_set, hmveq]; rfl
              rw [← hEnv1, ← show i3.val = idx.val + 1 from hi3v]
              exact ihI i3 (back mv) mem fuel (by rw [hi3v]; change instrs.val.length - (idx.val + 1) = k; omega) hF hrec
        | Copy dst src =>
            simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
            have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
            have hsv : (UScalar.cast .Usize src).val = src.val := u32_cast_usize_val src
            split at h1
            · simp at h1
            · split at h1
              · simp at h1
              · rcases ok_bind_elim h1 with ⟨sv, hsv', h2⟩
                rcases ok_bind_elim h2 with ⟨⟨_, back⟩, hmut, h3⟩
                rcases ok_bind_elim h3 with ⟨i4, hi4, hrec⟩
                have ⟨_, hgsv⟩ := vec_index_ok hsv'; rw [hsv] at hgsv
                have ⟨hdlt, _, hback⟩ := vec_index_mut_ok hmut; rw [hdv] at hdlt
                have hi4v := uscalar_add_ok hi4
                unfold evalV2Core; dsimp only
                have hgsL : (u64sToList env.val)[src.val]? = some (u64ToUInt64 sv) := by
                  simp [u64sToList, List.getElem?_map, hgsv]
                have hdltL : dst.val < (u64sToList env.val).length := by simpa [u64sToList] using hdlt
                rw [hgsL]; simp only [hdltL, ↓reduceIte]
                have hEnv1 : u64sToList (back sv).val = (u64sToList env.val).set dst.val (u64ToUInt64 sv) := by
                  rw [hback sv, hdv, u64sToList, List.map_set]; rfl
                rw [← hEnv1, ← show i4.val = idx.val + 1 from hi4v]
                exact ihI i4 (back sv) mem fuel (by rw [hi4v]; change instrs.val.length - (idx.val + 1) = k; omega) hF hrec
        | Binary dst op opTy lhs rhs =>
            simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
            have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
            have hlv : (UScalar.cast .Usize lhs).val = lhs.val := u32_cast_usize_val lhs
            have hrv : (UScalar.cast .Usize rhs).val = rhs.val := u32_cast_usize_val rhs
            split at h1
            · simp at h1
            · split at h1
              · simp at h1
              · split at h1
                · simp at h1
                · rcases ok_bind_elim h1 with ⟨lv, hlv', h2⟩
                  rcases ok_bind_elim h2 with ⟨rv, hrv', h3⟩
                  rcases ok_bind_elim h3 with ⟨bv, hbv, h4⟩
                  rcases ok_bind_elim h4 with ⟨⟨_, back⟩, hmut, h5⟩
                  rcases ok_bind_elim h5 with ⟨i7, hi7, hrec⟩
                  have ⟨_, hglv⟩ := vec_index_ok hlv'; rw [hlv] at hglv
                  have ⟨_, hgrv⟩ := vec_index_ok hrv'; rw [hrv] at hgrv
                  have hbvEq := eval_binop_v2_spec op opTy lv rv bv hbv
                  have ⟨hdlt, _, hback⟩ := vec_index_mut_ok hmut; rw [hdv] at hdlt
                  have hi7v := uscalar_add_ok hi7
                  unfold evalV2Core; dsimp only
                  have hglL : (u64sToList env.val)[lhs.val]? = some (u64ToUInt64 lv) := by
                    simp [u64sToList, List.getElem?_map, hglv]
                  have hgrL : (u64sToList env.val)[rhs.val]? = some (u64ToUInt64 rv) := by
                    simp [u64sToList, List.getElem?_map, hgrv]
                  have hdltL : dst.val < (u64sToList env.val).length := by simpa [u64sToList] using hdlt
                  rw [hglL, hgrL]; simp only [hdltL, ↓reduceIte]
                  have hEnv1 : u64sToList (back bv).val =
                      (u64sToList env.val).set dst.val (evalBinOpV2 (liftBinOpV2 op) (liftIntTy opTy) (u64ToUInt64 lv) (u64ToUInt64 rv)) := by
                    rw [hback bv, hdv, u64sToList, List.map_set, hbvEq]; rfl
                  rw [← hEnv1, ← show i7.val = idx.val + 1 from hi7v]
                  exact ihI i7 (back bv) mem fuel (by rw [hi7v]; change instrs.val.length - (idx.val + 1) = k; omega) hF hrec
        | Cast dst op srcTy dstTy src =>
            simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
            have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
            have hsv : (UScalar.cast .Usize src).val = src.val := u32_cast_usize_val src
            split at h1
            · simp at h1
            · split at h1
              · simp at h1
              · rcases ok_bind_elim h1 with ⟨sv, hsv', h2⟩
                rcases ok_bind_elim h2 with ⟨cv, hcv, h3⟩
                rcases ok_bind_elim h3 with ⟨⟨_, back⟩, hmut, h4⟩
                rcases ok_bind_elim h4 with ⟨i5, hi5, hrec⟩
                have ⟨_, hgsv⟩ := vec_index_ok hsv'; rw [hsv] at hgsv
                have hcvEq := eval_cast_v2_spec op srcTy dstTy sv cv hcv
                have ⟨hdlt, _, hback⟩ := vec_index_mut_ok hmut; rw [hdv] at hdlt
                have hi5v := uscalar_add_ok hi5
                unfold evalV2Core; dsimp only
                have hgsL : (u64sToList env.val)[src.val]? = some (u64ToUInt64 sv) := by
                  simp [u64sToList, List.getElem?_map, hgsv]
                have hdltL : dst.val < (u64sToList env.val).length := by simpa [u64sToList] using hdlt
                rw [hgsL]; simp only [hdltL, ↓reduceIte]
                have hEnv1 : u64sToList (back cv).val =
                    (u64sToList env.val).set dst.val (evalCastV2 (liftCastOp op) (liftIntTy srcTy) (liftIntTy dstTy) (u64ToUInt64 sv)) := by
                  rw [hback cv, hdv, u64sToList, List.map_set, hcvEq]; rfl
                rw [← hEnv1, ← show i5.val = idx.val + 1 from hi5v]
                exact ihI i5 (back cv) mem fuel (by rw [hi5v]; change instrs.val.length - (idx.val + 1) = k; omega) hF hrec
        | Load dst width signed dstTy addr =>
            simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
            have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
            have hav : (UScalar.cast .Usize addr).val = addr.val := u32_cast_usize_val addr
            split at h1
            · simp at h1
            · split at h1
              · simp at h1
              · rcases ok_bind_elim h1 with ⟨av, hav', h2⟩
                simp only [vec_deref_eq] at h2
                rcases ok_bind_elim h2 with ⟨r, hr, h3⟩
                cases r with
                | Err e =>
                    have he : e = .Trapped := try_branch_err_from_residual_err e .Trapped
                      (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h3)
                    subst he; exact absurd hr (mem_load_le_ne_trapped _ _ _)
                | Ok raw =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h3
                  rcases ok_bind_elim h3 with ⟨loaded, hld, h5⟩
                  rcases ok_bind_elim h5 with ⟨⟨_, back⟩, hmut, h6⟩
                  rcases ok_bind_elim h6 with ⟨i5, hi5, hrec⟩
                  have ⟨_, hgav⟩ := vec_index_ok hav'; rw [hav] at hgav
                  have hLoad := mem_load_le_spec mem.slice (UScalar.cast .U32 av) width raw hr
                  rw [u64_cast_u32_eq, vec_slice_val] at hLoad
                  have hLoadedEq : u64ToUInt64 loaded =
                      if signed then maskVal (liftIntTy dstTy) (sextToU64 (liftMemWidth width).asIntTy (u64ToUInt64 raw))
                      else maskVal (liftIntTy dstTy) (u64ToUInt64 raw) := by
                    cases signed with
                    | true =>
                        simp only [↓reduceIte] at hld ⊢
                        rcases memWidth_as_int_ty_spec width with ⟨wt, hwt, hwteq⟩
                        rcases sext_to_u64_spec wt raw with ⟨sx, hsx, hsxeq⟩
                        rcases mask_val_spec dstTy sx with ⟨mv, hmv, hmveq⟩
                        rw [hwt] at hld; simp only [bind_ok] at hld
                        rw [hsx] at hld; simp only [bind_ok] at hld
                        rw [hmv] at hld; simp only [ok.injEq] at hld; subst hld
                        rw [hmveq, hsxeq, hwteq]
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hld ⊢
                        rcases mask_val_spec dstTy raw with ⟨mv, hmv, hmveq⟩
                        rw [hmv] at hld; simp only [ok.injEq] at hld; subst hld; exact hmveq
                  have ⟨hdlt, _, hback⟩ := vec_index_mut_ok hmut; rw [hdv] at hdlt
                  have hi5v := uscalar_add_ok hi5
                  unfold evalV2Core; dsimp only
                  have hgaL : (u64sToList env.val)[addr.val]? = some (u64ToUInt64 av) := by
                    simp [u64sToList, List.getElem?_map, hgav]
                  have hdltL : dst.val < (u64sToList env.val).length := by simpa [u64sToList] using hdlt
                  rw [hgaL]; simp only [hdltL, ↓reduceIte, hLoad]
                  have hEnv1 : u64sToList (back loaded).val =
                      (u64sToList env.val).set dst.val
                        (if signed then maskVal (liftIntTy dstTy) (sextToU64 (liftMemWidth width).asIntTy (u64ToUInt64 raw))
                         else maskVal (liftIntTy dstTy) (u64ToUInt64 raw)) := by
                    rw [hback loaded, hdv, u64sToList, List.map_set, hLoadedEq]; rfl
                  rw [← hEnv1, ← show i5.val = idx.val + 1 from hi5v]
                  exact ihI i5 (back loaded) mem fuel (by rw [hi5v]; change instrs.val.length - (idx.val + 1) = k; omega) hF hrec
        | Store width addr val =>
            simp only [lift, bind_ok] at h1; dsimp only [liftInstrV2]
            have hav : (UScalar.cast .Usize addr).val = addr.val := u32_cast_usize_val addr
            have hvv : (UScalar.cast .Usize val).val = val.val := u32_cast_usize_val val
            split at h1
            · simp at h1
            · split at h1
              · simp at h1
              · rcases ok_bind_elim h1 with ⟨av, hav', h2⟩
                rcases ok_bind_elim h2 with ⟨vv, hvv', h3⟩
                rcases ok_bind_elim h3 with ⟨⟨r, s1⟩, hst, h4⟩
                cases r with
                | Err e =>
                    have he : e = .Trapped := try_branch_err_from_residual_err e .Trapped
                      (by simpa [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h4)
                    subst he; exact absurd hst (mem_store_le_ne_trapped _ _ _ _ _)
                | Ok u =>
                  cases u
                  simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h4
                  rcases ok_bind_elim h4 with ⟨i6, hi6, hrec⟩
                  have ⟨_, hgav⟩ := vec_index_ok hav'; rw [hav] at hgav
                  have ⟨_, hgvv⟩ := vec_index_ok hvv'; rw [hvv] at hgvv
                  have hStore := mem_store_le_spec mem.slice s1 (UScalar.cast .U32 av) width vv hst
                  rw [u64_cast_u32_eq, vec_slice_val] at hStore
                  have hi6v := uscalar_add_ok hi6
                  unfold evalV2Core; dsimp only
                  have hgaL : (u64sToList env.val)[addr.val]? = some (u64ToUInt64 av) := by
                    simp [u64sToList, List.getElem?_map, hgav]
                  have hgvL : (u64sToList env.val)[val.val]? = some (u64ToUInt64 vv) := by
                    simp [u64sToList, List.getElem?_map, hgvv]
                  rw [hgaL, hgvL]; simp only [hStore]
                  rw [← show i6.val = idx.val + 1 from hi6v]
                  exact ihI i6 env { slice := s1 } fuel (by rw [hi6v]; change instrs.val.length - (idx.val + 1) = k; omega) hF hrec
        | Call dst callee args =>
            simp only [lift, bind_ok, vec_deref_eq] at h1; dsimp only [liftInstrV2]
            have hdv : (UScalar.cast .Usize dst).val = dst.val := u32_cast_usize_val dst
            split at h1
            · simp at h1
            · rename_i hdlt
              rcases ok_bind_elim h1 with ⟨r, hr, h2⟩
              cases r with
              | Err e =>
                  have he : e = .Trapped := try_branch_err_from_residual_err e .Trapped
                    (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h2)
                  subst he; exact absurd hr (gather_args_ne_trapped _ _)
              | Ok cargs =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h2
                rcases ok_bind_elim h2 with ⟨r1, hr1, h4⟩
                have hga := gather_args_spec env.slice args.slice cargs hr
                have hdltL : dst.val < (u64sToList env.val).length := by
                  have : (UScalar.cast .Usize dst).val < (alloc.vec.Vec.len env).val := Nat.lt_of_not_ge hdlt
                  simpa [u64sToList, hdv] using this
                cases r1 with
                | Err e =>
                    have he : e = .Trapped := try_branch_err_from_residual_err e .Trapped
                      (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h4)
                    subst he
                    have hEf := hFuncTrap callee cargs.slice mem fuel hF hr1
                    simp only [vec_slice_val] at hEf
                    cases hfv : fuel.val with
                    | zero => rw [hfv] at hEf; simp [evalFuncV2] at hEf
                    | succ fuel' =>
                        rw [hfv] at hEf; unfold evalFuncV2 at hEf; dsimp only at hEf
                        unfold evalV2Core; dsimp only
                        simp only [hdltL, ↓reduceIte]
                        have hga' : gatherArgs (u64sToList env.val) (u32sToNatList args.val) = .ok (u64sToList cargs.val) := hga
                        rw [hga']; dsimp only
                        cases hcf : (liftModuleV2 m).functions[callee.val]? with
                        | none => rw [hcf] at hEf; simp at hEf
                        | some cf =>
                            rw [hcf] at hEf; dsimp only at hEf ⊢
                            cases hcb : cf.blocks[0]? with
                            | none => rw [hcb] at hEf; simp at hEf
                            | some cb0 =>
                                rw [hcb] at hEf; dsimp only at hEf ⊢
                                cases hbp : bindParams cf.valueTypes.length cf.valueTypes cb0.params (u64sToList cargs.val) with
                                | error _ => rw [hbp] at hEf; simp at hEf; subst hEf; rfl
                                | ok cenv =>
                                    rw [hbp] at hEf; dsimp only at hEf ⊢
                                    rw [hEf]
                | Ok p1 =>
                  rcases p1 with ⟨rv, mem1, rf1⟩
                  simp only [bind_ok] at h4
                  rcases ok_bind_elim h4 with ⟨⟨_, back⟩, hmut, h6⟩
                  rcases ok_bind_elim h6 with ⟨i2, hi2, hrec⟩
                  have hEf := hFunc callee cargs.slice mem fuel rv mem1 rf1 hF hr1
                  simp only [vec_slice_val] at hEf
                  have hEfProps : ∃ fuel' cf cb0 cenv,
                      fuel.val = fuel' + 1 ∧
                      (liftModuleV2 m).functions[callee.val]? = some cf ∧
                      cf.blocks[0]? = some cb0 ∧
                      bindParams cf.valueTypes.length cf.valueTypes cb0.params (u64sToList cargs.val) = .ok cenv ∧
                      evalV2Core (liftModuleV2 m) fuel' (bytesToList mem.val) (.block callee.val 0 cenv) =
                        .ok (u64ToUInt64 rv, bytesToList mem1.val, rf1.val) ∧
                      rf1.val ≤ fuel' := by
                    cases hfv : fuel.val with
                    | zero => rw [hfv] at hEf; simp [evalFuncV2] at hEf
                    | succ fuel' =>
                        rw [hfv] at hEf; unfold evalFuncV2 at hEf; dsimp only at hEf
                        cases hcf : (liftModuleV2 m).functions[callee.val]? with
                        | none => rw [hcf] at hEf; simp at hEf
                        | some cf =>
                            rw [hcf] at hEf; dsimp only at hEf
                            cases hcb : cf.blocks[0]? with
                            | none => rw [hcb] at hEf; simp at hEf
                            | some cb0 =>
                                rw [hcb] at hEf; dsimp only at hEf
                                cases hbp : bindParams cf.valueTypes.length cf.valueTypes cb0.params (u64sToList cargs.val) with
                                | error _ => rw [hbp] at hEf; simp at hEf
                                | ok cenv =>
                                    rw [hbp] at hEf; dsimp only at hEf
                                    have hrfLe := (Magnetite.Proofs.Rv32iV2Lowering.evalV2Core_props hEf).2.2
                                    exact ⟨fuel', cf, cb0, cenv, rfl, rfl, hcb, hbp, hEf, hrfLe⟩
                  rcases hEfProps with ⟨fuel', cf, cb0, cenv, hfv, hcf, hcb, hbp, hEvC, hrfLe⟩
                  have ⟨hdlt', _, hback⟩ := vec_index_mut_ok hmut; rw [hdv] at hdlt'
                  have hi2v := uscalar_add_ok hi2
                  rw [hfv]; unfold evalV2Core; dsimp only
                  have hga' : gatherArgs (u64sToList env.val) (u32sToNatList args.val) = .ok (u64sToList cargs.val) := hga
                  simp only [hdltL, ↓reduceIte, hga', hcf, hcb, hbp, hEvC]
                  rw [Nat.min_eq_left hrfLe]
                  have hEnv1 : u64sToList (back rv).val = (u64sToList env.val).set dst.val (u64ToUInt64 rv) := by
                    rw [hback rv, hdv, u64sToList, List.map_set]; rfl
                  rw [← hEnv1, ← show i2.val = idx.val + 1 from hi2v]
                  exact ihI i2 (back rv) mem1 rf1 (by rw [hi2v]; change instrs.val.length - (idx.val + 1) = k; omega) (by omega) hrec
  -- Step D: Combine `eval_instrs_v2` + terminator for `eval_block_v2` (both `.Ok` and `.Err .Trapped`)
  refine ⟨?_, ?_⟩
  · intro f fi block_idx env mem fuel retVal memOut remFuel hF hfi h
    rw [magnetite_ir_v2.eval_block_v2] at h
    simp only [lift, bind_ok] at h
    have hbv : (UScalar.cast .Usize block_idx).val = block_idx.val := u32_cast_usize_val block_idx
    split at h
    · simp only [ok.injEq] at h; cases h
    · rcases ok_bind_elim h with ⟨blk, hblk, h1⟩
      have ⟨_, hgblk⟩ := vec_index_ok hblk; rw [hbv] at hgblk
      simp only [vec_deref_eq] at h1
      rcases ok_bind_elim h1 with ⟨r, hr, h2⟩
      cases r with
      | Err e => exact absurd (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h2) (try_branch_err_from_residual e _)
      | Ok p2 =>
        rcases p2 with ⟨env2, mem2, rf2⟩
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h2
        have ⟨hRfLe, hCont⟩ := hInstrs f fi block_idx.val blk.instrs.slice blk.instrs.val.length 0#usize
          env env2 mem mem2 fuel rf2 (by simp) hF hr
        have hgfiL : (liftModuleV2 m).functions[fi]? = some (liftFunctionV2 f) := by
          simp [liftModuleV2, List.getElem?_map, hfi]
        have hgblkL : (liftFunctionV2 f).blocks[block_idx.val]? = some (liftBlockV2 blk) := by
          simp [liftFunctionV2, List.getElem?_map, hgblk]
        unfold evalV2Core
        rw [hgfiL]; dsimp only; rw [hgblkL]; dsimp only
        apply hCont
        unfold evalV2Core; dsimp only
        rw [hgfiL]; dsimp only; rw [hgblkL]; dsimp only
        cases htm : blk.term with
        | Jump target args =>
            rw [htm] at h2; simp only [liftBlockV2, htm, liftTermV2]
            rcases hJump f fi target args.slice env2.slice mem2 rf2 retVal memOut remFuel (by omega) hfi h2 with
              ⟨fuel', tb, nextArgs, nextEnv, hrf2, htb, hga, hbp, hEvNext⟩
            simp only [vec_slice_val] at hga
            rw [hrf2]; simp only [htb, hga, hbp, hEvNext]
        | BrIf cond tt ta et ea =>
            rw [htm] at h2; dsimp only at h2; simp only [liftBlockV2, htm, liftTermV2]
            have hcv : (UScalar.cast .Usize cond).val = cond.val := u32_cast_usize_val cond
            split at h2
            · simp only [ok.injEq] at h2; cases h2
            · rcases ok_bind_elim h2 with ⟨cv, hcv', h4⟩
              have ⟨_, hgcv⟩ := vec_index_ok hcv'; rw [hcv] at hgcv
              have hgcL : (u64sToList env2.val)[cond.val]? = some (u64ToUInt64 cv) := by
                simp [u64sToList, List.getElem?_map, hgcv]
              have hCondEq : (cv != 0#u64) = (u64ToUInt64 cv != 0) := by
                cases hc : (cv == 0#u64) with
                | true => rw [beq_iff_eq.mp hc]; rfl
                | false =>
                    have hne : cv ≠ 0#u64 := fun he => by rw [he] at hc; cases hc
                    have hne' : u64ToUInt64 cv ≠ 0 := fun he =>
                      hne (u64ToUInt64_inj.mp (he.trans (u64ToUInt64_of_bv 0#u64 0 rfl).symm))
                    simp [bne, beq_false_of_ne hne, beq_false_of_ne hne']
              split at h4
              · rename_i hT
                have hT' : (u64ToUInt64 cv != 0) = true := hCondEq ▸ hT
                rcases hJump f fi tt ta.slice env2.slice mem2 rf2 retVal memOut remFuel (by omega) hfi h4 with
                  ⟨fuel', tb, nextArgs, nextEnv, hrf2, htb, hga, hbp, hEvNext⟩
                simp only [vec_slice_val] at hga
                rw [hrf2]; simp only [hgcL, hT', ↓reduceIte, htb, hga, hbp, hEvNext]
              · rename_i hF'
                have hF'' : (u64ToUInt64 cv != 0) = false := by
                  rw [← hCondEq]; exact Bool.eq_false_iff.mpr hF'
                rcases hJump f fi et ea.slice env2.slice mem2 rf2 retVal memOut remFuel (by omega) hfi h4 with
                  ⟨fuel', tb, nextArgs, nextEnv, hrf2, htb, hga, hbp, hEvNext⟩
                simp only [vec_slice_val] at hga
                rw [hrf2]; simp only [hgcL, hF'', Bool.false_eq_true, ↓reduceIte, htb, hga, hbp, hEvNext]
        | Trap =>
            rw [htm] at h2; dsimp only at h2
            simp at h2
        | Return val =>
            rw [htm] at h2; dsimp only at h2; simp only [liftBlockV2, htm, liftTermV2]
            have hvv : (UScalar.cast .Usize val).val = val.val := u32_cast_usize_val val
            split at h2
            · simp only [ok.injEq] at h2; cases h2
            · rcases ok_bind_elim h2 with ⟨rv0, hrv0, h4⟩
              rcases ok_bind_elim h4 with ⟨mv, hmv, h5⟩
              simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h5
              rcases h5 with ⟨rfl, rfl, rfl⟩
              have ⟨_, hgrv0⟩ := vec_index_ok hrv0; rw [hvv] at hgrv0
              rcases mask_val_spec f.ret_ty rv0 with ⟨mv', hmv', hmveq⟩
              rw [hmv'] at hmv; simp only [ok.injEq] at hmv; subst mv'
              have hgrL : (u64sToList env2.val)[val.val]? = some (u64ToUInt64 rv0) := by
                simp [u64sToList, List.getElem?_map, hgrv0]
              rw [hgrL, hmveq]; rfl
  · intro f fi block_idx env mem fuel hF hfi h
    rw [magnetite_ir_v2.eval_block_v2] at h
    simp only [lift, bind_ok] at h
    have hbv : (UScalar.cast .Usize block_idx).val = block_idx.val := u32_cast_usize_val block_idx
    split at h
    · simp only [ok.injEq] at h; cases h
    · rcases ok_bind_elim h with ⟨blk, hblk, h1⟩
      have ⟨_, hgblk⟩ := vec_index_ok hblk; rw [hbv] at hgblk
      simp only [vec_deref_eq] at h1
      rcases ok_bind_elim h1 with ⟨r, hr, h2⟩
      have hgfiL : (liftModuleV2 m).functions[fi]? = some (liftFunctionV2 f) := by
        simp [liftModuleV2, List.getElem?_map, hfi]
      have hgblkL : (liftFunctionV2 f).blocks[block_idx.val]? = some (liftBlockV2 blk) := by
        simp [liftFunctionV2, List.getElem?_map, hgblk]
      unfold evalV2Core
      rw [hgfiL]; dsimp only; rw [hgblkL]; dsimp only
      cases r with
      | Err e =>
          have he : e = .Trapped := try_branch_err_from_residual_err e .Trapped
            (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h2)
          subst he
          simpa [liftBlockV2] using hInstrsTrap f fi block_idx.val blk.instrs.slice blk.instrs.val.length 0#usize
            env mem fuel (by simp) hF hr
      | Ok p2 =>
        rcases p2 with ⟨env2, mem2, rf2⟩
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h2
        have ⟨hRfLe, hCont⟩ := hInstrs f fi block_idx.val blk.instrs.slice blk.instrs.val.length 0#usize
          env env2 mem mem2 fuel rf2 (by simp) hF hr
        apply hCont
        unfold evalV2Core; dsimp only
        rw [hgfiL]; dsimp only; rw [hgblkL]; dsimp only
        cases htm : blk.term with
        | Trap =>
            rw [htm] at h2; dsimp only at h2
            simp [liftBlockV2, htm, liftTermV2]
        | Return _ =>
            rw [htm] at h2; dsimp only at h2
            split at h2
            · simp at h2
            · rcases ok_bind_elim h2 with ⟨_, _, h4⟩
              rcases ok_bind_elim h4 with ⟨_, _, h5⟩; simp at h5
        | Jump target args =>
            rw [htm] at h2; simp only [liftBlockV2, htm, liftTermV2]
            rcases hJumpTrap f fi target args.slice env2.slice mem2 rf2 (by omega) hfi h2 with
              ⟨fuel', tb, nextArgs, nextEnv, hrf2, htb, hga, hbp, hEvNext⟩
            simp only [vec_slice_val] at hga
            rw [hrf2]; simp only [htb, hga, hbp, hEvNext]
        | BrIf cond tt ta et ea =>
            rw [htm] at h2; dsimp only at h2; simp only [liftBlockV2, htm, liftTermV2]
            have hcv : (UScalar.cast .Usize cond).val = cond.val := u32_cast_usize_val cond
            split at h2
            · simp at h2
            · rcases ok_bind_elim h2 with ⟨cv, hcv', h4⟩
              have ⟨_, hgcv⟩ := vec_index_ok hcv'; rw [hcv] at hgcv
              have hgcL : (u64sToList env2.val)[cond.val]? = some (u64ToUInt64 cv) := by
                simp [u64sToList, List.getElem?_map, hgcv]
              have hCondEq : (cv != 0#u64) = (u64ToUInt64 cv != 0) := by
                cases hc : (cv == 0#u64) with
                | true => rw [beq_iff_eq.mp hc]; rfl
                | false =>
                    have hne : cv ≠ 0#u64 := fun he => by rw [he] at hc; cases hc
                    have hne' : u64ToUInt64 cv ≠ 0 := fun he =>
                      hne (u64ToUInt64_inj.mp (he.trans (u64ToUInt64_of_bv 0#u64 0 rfl).symm))
                    simp [bne, beq_false_of_ne hne, beq_false_of_ne hne']
              split at h4
              · rename_i hT
                have hT' : (u64ToUInt64 cv != 0) = true := hCondEq ▸ hT
                rcases hJumpTrap f fi tt ta.slice env2.slice mem2 rf2 (by omega) hfi h4 with
                  ⟨fuel', tb, nextArgs, nextEnv, hrf2, htb, hga, hbp, hEvNext⟩
                simp only [vec_slice_val] at hga
                rw [hrf2]; simp only [hgcL, hT', ↓reduceIte, htb, hga, hbp, hEvNext]
              · rename_i hF'
                have hF'' : (u64ToUInt64 cv != 0) = false := by
                  rw [← hCondEq]; exact Bool.eq_false_iff.mpr hF'
                rcases hJumpTrap f fi et ea.slice env2.slice mem2 rf2 (by omega) hfi h4 with
                  ⟨fuel', tb, nextArgs, nextEnv, hrf2, htb, hga, hbp, hEvNext⟩
                simp only [vec_slice_val] at hga
                rw [hrf2]; simp only [hgcL, hF'', Bool.false_eq_true, ↓reduceIte, htb, hga, hbp, hEvNext]

private theorem block_eval_refines_all (m : magnetite_ir_v2.ModuleV2) :
    ∀ F, BlockEvalRefines m F :=
  fun F => Nat.strongRecOn F (fun k ih => block_eval_refines_step m k ih)

theorem eval_func_v2_spec (m : magnetite_ir_v2.ModuleV2) (func_idx : Std.U32)
    (args : Slice Std.U64) (mem : alloc.vec.Vec Std.U8) (fuel : Std.U32)
    (rv : Std.U64) (memOut : alloc.vec.Vec Std.U8) (remFuel : Std.U32)
    (h : magnetite_ir_v2.eval_func_v2 m func_idx args mem fuel = ok (.Ok (rv, memOut, remFuel))) :
    evalFuncV2 (liftModuleV2 m) func_idx.val (u64sToList args.val) (bytesToList mem.val) fuel.val =
      .ok (u64ToUInt64 rv, bytesToList memOut.val, remFuel.val) := by
  rw [magnetite_ir_v2.eval_func_v2] at h
  split at h
  · simp only [ok.injEq] at h; cases h
  · rename_i hfnz
    have hfPos : 0 < fuel.val := by
      cases hc : fuel.val with
      | zero => exfalso; exact hfnz (UScalar.eq_of_val_eq hc)
      | succ _ => omega
    simp only [lift, bind_ok] at h
    have hcv : (UScalar.cast .Usize func_idx).val = func_idx.val := u32_cast_usize_val func_idx
    split at h
    · simp only [ok.injEq] at h; cases h
    · rcases ok_bind_elim h with ⟨cf, hcf, h1⟩
      have ⟨_, hgcf⟩ := vec_index_ok hcf; rw [hcv] at hgcf
      simp only [alloc.vec.Vec.is_empty, bind_ok] at h1
      split at h1
      · simp only [ok.injEq] at h1; cases h1
      · rcases ok_bind_elim h1 with ⟨b0, hb0, h2⟩
        have ⟨_, hgb0⟩ := vec_index_ok hb0
        simp only [vec_deref_eq] at h2
        rcases ok_bind_elim h2 with ⟨r, hr, h3⟩
        cases r with
        | Err e => exact absurd (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h3) (try_branch_err_from_residual e _)
        | Ok cenv =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h3
          rcases ok_bind_elim h3 with ⟨fuel', hfuel', hblk⟩
          have ⟨_, hfuel'v⟩ := uscalar_sub_ok hfuel'
          have hbp := bind_params_spec (alloc.vec.Vec.len cf.value_types) cf.value_types.slice
            b0.params.slice args cenv hr
          have hEvBlk := (block_eval_refines_all m fuel'.val).1 cf func_idx.val 0#u32 cenv mem fuel'
            rv memOut remFuel (Nat.le_refl _) hgcf hblk
          have hF' : fuel.val = fuel'.val + 1 := by rw [hfuel'v]; change fuel.val = fuel.val - 1 + 1; omega
          rw [hF']; unfold evalFuncV2; dsimp only
          have hgcfL : (liftModuleV2 m).functions[func_idx.val]? = some (liftFunctionV2 cf) := by
            simp [liftModuleV2, List.getElem?_map, hgcf]
          have hgb0L : (liftFunctionV2 cf).blocks[0]? = some (liftBlockV2 b0) := by
            simp only [liftFunctionV2, List.getElem?_map]; exact congrArg (Option.map liftBlockV2) (by simpa using hgb0)
          rw [hgcfL]; dsimp only; rw [hgb0L]; dsimp only
          have hbp' : bindParams (liftFunctionV2 cf).valueTypes.length (liftFunctionV2 cf).valueTypes
              (liftBlockV2 b0).params (u64sToList args.val) = .ok (u64sToList cenv.val) := by
            simpa [liftFunctionV2, liftBlockV2] using hbp
          rw [hbp']; exact hEvBlk

/--
  **Extracted `magnetite_ir_v2::eval_v2_module` Refinement Theorem.**

  Whenever the Charon+Aeneas-extracted Rust reference evaluator `magnetite_ir_v2.eval_v2_module`
  succeeds with `Ok out`, the pure Lean 4 `MiniIR v2` specification `evalModuleV2` produces
  the exact same 64-bit return value and final linear memory bytes.
-/
theorem eval_v2_module_spec (m : magnetite_ir_v2.ModuleV2) (func_idx : Std.U32)
    (args : Slice Std.U64) (init_mem : Slice Std.U8) (fuel : Std.U32)
    (out : magnetite_ir_v2.EvalOutcomeV2)
    (h : magnetite_ir_v2.eval_v2_module m func_idx args init_mem fuel = ok (.Ok out)) :
    evalModuleV2 (liftModuleV2 m) func_idx.val (u64sToList args.val) (bytesToList init_mem.val) fuel.val =
      .ok (u64ToUInt64 out.value, bytesToList out.mem.val) := by
  unfold magnetite_ir_v2.eval_v2_module at h
  rcases ok_bind_elim h with ⟨bv, hbv, h1⟩
  have hval := validate_v2_module_spec m bv hbv
  cases bv with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1; cases h1
  | true =>
      simp only [↓reduceIte, lift, bind_ok] at h1
      have hfv : (UScalar.cast .Usize func_idx).val = func_idx.val := u32_cast_usize_val func_idx
      split at h1
      · simp only [ok.injEq] at h1; cases h1
      · rcases ok_bind_elim h1 with ⟨f, hf, h2⟩
        have ⟨_, hgf⟩ := vec_index_ok hf; rw [hfv] at hgf
        split at h2
        · simp only [ok.injEq] at h2; cases h2
        · rename_i harEq
          have harEq' : args.val.length = f.param_count.val := by
            have := uscalar_bne_false harEq
            rwa [slice_len_val, u32_cast_usize_val] at this
          split at h2
          · simp only [ok.injEq] at h2; cases h2
          · rename_i hmEq
            have hmEq' : init_mem.val.length = m.mem_size.val := by
              have := uscalar_bne_false hmEq
              rwa [slice_len_val, u32_cast_usize_val] at this
            rcases ok_bind_elim h2 with ⟨mem, hmem, h3⟩
            rcases ok_bind_elim h3 with ⟨r, hr, h4⟩
            cases r with
            | Err e => exact absurd (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h4) (try_branch_err_from_residual e _)
            | Ok p =>
              rcases p with ⟨val, fmem, rf⟩
              simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                ok.injEq, core.result.Result.Ok.injEq] at h4
              subst h4
              have hmemV : mem.val = init_mem.val := by
                simpa using eval_v2_module_loop_spec init_mem init_mem.val.length (alloc.vec.Vec.new Std.U8) mem 0#usize (by simp) hmem
              have hEf := eval_func_v2_spec m func_idx args mem fuel val fmem rf hr
              rw [hmemV] at hEf
              unfold evalModuleV2
              rw [← hval]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hgfL : (liftModuleV2 m).functions[func_idx.val]? = some (liftFunctionV2 f) := by
                simp [liftModuleV2, List.getElem?_map, hgf]
              rw [hgfL]; dsimp only
              rw [show (liftModuleV2 m).memSize = m.mem_size.val from rfl,
                show (liftFunctionV2 f).paramCount = f.param_count.val from rfl]
              simp only [u64sToList, bytesToList, List.length_map, harEq', hmEq',
                bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              rw [show evalFuncV2 (liftModuleV2 m) func_idx.val (args.val.map u64ToUInt64)
                    (init_mem.val.map u8ToUInt8) fuel.val =
                  .ok (u64ToUInt64 val, bytesToList fmem.val, rf.val) from hEf]
              rfl

theorem eval_func_v2_trapped_spec (m : magnetite_ir_v2.ModuleV2) (func_idx : Std.U32)
    (args : Slice Std.U64) (mem : alloc.vec.Vec Std.U8) (fuel : Std.U32)
    (h : magnetite_ir_v2.eval_func_v2 m func_idx args mem fuel = ok (.Err .Trapped)) :
    evalFuncV2 (liftModuleV2 m) func_idx.val (u64sToList args.val) (bytesToList mem.val) fuel.val =
      .error .trapped := by
  rw [magnetite_ir_v2.eval_func_v2] at h
  split at h
  · simp only [ok.injEq] at h; cases h
  · rename_i hfnz
    have hfPos : 0 < fuel.val := by
      cases hc : fuel.val with
      | zero => exfalso; exact hfnz (UScalar.eq_of_val_eq hc)
      | succ _ => omega
    simp only [lift, bind_ok] at h
    have hcv : (UScalar.cast .Usize func_idx).val = func_idx.val := u32_cast_usize_val func_idx
    split at h
    · simp only [ok.injEq] at h; cases h
    · rcases ok_bind_elim h with ⟨cf, hcf, h1⟩
      have ⟨_, hgcf⟩ := vec_index_ok hcf; rw [hcv] at hgcf
      simp only [alloc.vec.Vec.is_empty, bind_ok] at h1
      split at h1
      · simp only [ok.injEq] at h1; cases h1
      · rcases ok_bind_elim h1 with ⟨b0, hb0, h2⟩
        have ⟨_, hgb0⟩ := vec_index_ok hb0
        simp only [vec_deref_eq] at h2
        rcases ok_bind_elim h2 with ⟨r, hr, h3⟩
        cases r with
        | Err e =>
            have he : e = .Trapped := try_branch_err_from_residual_err e .Trapped
              (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h3)
            subst he; exact absurd hr (bind_params_ne_trapped _ _ _ _)
        | Ok cenv =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h3
          rcases ok_bind_elim h3 with ⟨fuel', hfuel', hblk⟩
          have ⟨_, hfuel'v⟩ := uscalar_sub_ok hfuel'
          have hbp := bind_params_spec (alloc.vec.Vec.len cf.value_types) cf.value_types.slice
            b0.params.slice args cenv hr
          have hEvBlk := (block_eval_refines_all m fuel'.val).2 cf func_idx.val 0#u32 cenv mem fuel'
            (Nat.le_refl _) hgcf hblk
          have hF' : fuel.val = fuel'.val + 1 := by rw [hfuel'v]; change fuel.val = fuel.val - 1 + 1; omega
          rw [hF']; unfold evalFuncV2; dsimp only
          have hgcfL : (liftModuleV2 m).functions[func_idx.val]? = some (liftFunctionV2 cf) := by
            simp [liftModuleV2, List.getElem?_map, hgcf]
          have hgb0L : (liftFunctionV2 cf).blocks[0]? = some (liftBlockV2 b0) := by
            simp only [liftFunctionV2, List.getElem?_map]; exact congrArg (Option.map liftBlockV2) (by simpa using hgb0)
          rw [hgcfL]; dsimp only; rw [hgb0L]; dsimp only
          have hbp' : bindParams (liftFunctionV2 cf).valueTypes.length (liftFunctionV2 cf).valueTypes
              (liftBlockV2 b0).params (u64sToList args.val) = .ok (u64sToList cenv.val) := by
            simpa [liftFunctionV2, liftBlockV2] using hbp
          rw [hbp']; exact hEvBlk

/--
  **Extracted `magnetite_ir_v2::eval_v2_module` Trapped Refinement Theorem.**

  Whenever the Charon+Aeneas-extracted Rust reference evaluator `magnetite_ir_v2.eval_v2_module`
  terminates with `Err EvalErrorV2.Trapped`, the pure Lean 4 `MiniIR v2` specification
  `evalModuleV2` produces `.error .trapped`.
-/
theorem eval_v2_module_trapped_spec (m : magnetite_ir_v2.ModuleV2) (func_idx : Std.U32)
    (args : Slice Std.U64) (init_mem : Slice Std.U8) (fuel : Std.U32)
    (h : magnetite_ir_v2.eval_v2_module m func_idx args init_mem fuel = ok (.Err .Trapped)) :
    evalModuleV2 (liftModuleV2 m) func_idx.val (u64sToList args.val) (bytesToList init_mem.val) fuel.val =
      .error .trapped := by
  unfold magnetite_ir_v2.eval_v2_module at h
  rcases ok_bind_elim h with ⟨bv, hbv, h1⟩
  have hval := validate_v2_module_spec m bv hbv
  cases bv with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1; cases h1
  | true =>
      simp only [↓reduceIte, lift, bind_ok] at h1
      have hfv : (UScalar.cast .Usize func_idx).val = func_idx.val := u32_cast_usize_val func_idx
      split at h1
      · simp only [ok.injEq] at h1; cases h1
      · rcases ok_bind_elim h1 with ⟨f, hf, h2⟩
        have ⟨_, hgf⟩ := vec_index_ok hf; rw [hfv] at hgf
        split at h2
        · simp only [ok.injEq] at h2; cases h2
        · rename_i harEq
          have harEq' : args.val.length = f.param_count.val := by
            have := uscalar_bne_false harEq
            rwa [slice_len_val, u32_cast_usize_val] at this
          split at h2
          · simp only [ok.injEq] at h2; cases h2
          · rename_i hmEq
            have hmEq' : init_mem.val.length = m.mem_size.val := by
              have := uscalar_bne_false hmEq
              rwa [slice_len_val, u32_cast_usize_val] at this
            rcases ok_bind_elim h2 with ⟨mem, hmem, h3⟩
            rcases ok_bind_elim h3 with ⟨r, hr, h4⟩
            cases r with
            | Ok p =>
                rcases p with ⟨_, _, _⟩
                simp [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h4
            | Err e =>
                have he : e = .Trapped := try_branch_err_from_residual_err e .Trapped
                  (by simpa [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using h4)
                subst he
                have hmemV : mem.val = init_mem.val := by
                  simpa using eval_v2_module_loop_spec init_mem init_mem.val.length (alloc.vec.Vec.new Std.U8) mem 0#usize (by simp) hmem
                have hEf := eval_func_v2_trapped_spec m func_idx args mem fuel hr
                rw [hmemV] at hEf
                unfold evalModuleV2
                rw [← hval]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hgfL : (liftModuleV2 m).functions[func_idx.val]? = some (liftFunctionV2 f) := by
                  simp [liftModuleV2, List.getElem?_map, hgf]
                rw [hgfL]; dsimp only
                rw [show (liftModuleV2 m).memSize = m.mem_size.val from rfl,
                  show (liftFunctionV2 f).paramCount = f.param_count.val from rfl]
                simp only [u64sToList, bytesToList, List.length_map, harEq', hmEq',
                  bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                rw [show evalFuncV2 (liftModuleV2 m) func_idx.val (args.val.map u64ToUInt64)
                      (init_mem.val.map u8ToUInt8) fuel.val = .error .trapped from hEf]

end Magnetite.Proofs.V2EvalRefinement
