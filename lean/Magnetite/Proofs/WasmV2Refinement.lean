import Aeneas
import Magnetite.Extracted.MagnetiteV2Core
import Magnetite.MiniIRv2.Spec
import Magnetite.MiniIRv2.OptValidatorSpec
import Magnetite.WasmV2.Syntax
import Magnetite.WasmV2.Binary
import Magnetite.WasmV2.ValidatorSpec
import Magnetite.Proofs.V2EvalRefinement
import Magnetite.Proofs.V2IrOptRefinement

/-!
# Gate 2 WebAssembly Core 1.0 v2 Aeneas Refinement (`Magnetite.Proofs.WasmV2Refinement`)

Connects the Charon+Aeneas-extracted Rust WebAssembly Core 1.0 v2 binary decoder,
translation validator, and composed two-gate pipeline in `Magnetite.Extracted.MagnetiteV2Core`:
- `magnetite_v2_validator::wasm_bin::expand_local_groups`
- `magnetite_v2_validator::wasm_bin::decode_wasm_v2_module`
- `magnetite_v2_validator::wasm_val::validate_wasm_v2`
- `magnetite_v2_validator::validate_v2_wasm_pipeline`

directly to the pure Lean 4 specifications `Binary.decodeWasmV2Module`,
`ValidatorSpec.validateWasmV2`, and `OptValidator.validateIrOpt`.

All top-level refinement theorems are unconditional (zero extra bounds hypotheses):
standard Lean axioms only (no `sorry`, no `admit`, no `native_decide`, no `bv_decide`).
-/

namespace Magnetite.Proofs.WasmV2Refinement

open Aeneas Aeneas.Std Result
open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.WasmV2
open Magnetite.WasmV2.Binary
open Magnetite.WasmV2.ValidatorSpec
open Magnetite.Proofs.V2EvalRefinement
open Magnetite.Proofs.V2IrOptRefinement

/-! ## 1. Type Aliases & AST Lift Bridges -/

abbrev RWValType    := magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ValType
abbrev RWBlockType  := magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2BlockType
abbrev RWMemArg     := magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2MemArg
abbrev RWInstr      := magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2Instr
abbrev RWFuncType   := magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2FuncType
abbrev RWMemLimits  := magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2MemLimits
abbrev RWExportDesc := magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ExportDesc
abbrev RWExport     := magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2Export
abbrev RWLocalGroup := magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2LocalGroup
abbrev RWCodeBody   := magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2CodeBody
abbrev RWModule     := magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2Module
abbrev RWSecAcc     := magnetite_ir_v2.magnetite_v2_validator.wasm_bin.SectionAcc
abbrev RWFuncPlan   := magnetite_ir_v2.magnetite_v2_validator.wasm_val.WasmV2FuncPlan
abbrev RWPlan       := magnetite_ir_v2.magnetite_v2_validator.wasm_val.WasmV2Plan

def u32sToUInt32List (xs : List Std.U32) : List UInt32 := xs.map u32ToUInt32

def liftWasmV2ValType : RWValType → ValType
  | .I32 => .i32
  | .I64 => .i64

def liftWasmV2BlockType : RWBlockType → BlockType
  | .Empty => .empty
  | .Val vt => .val (liftWasmV2ValType vt)

def liftWasmV2MemArg (m : RWMemArg) : MemArg :=
  { align := u32ToUInt32 m.align, offset := u32ToUInt32 m.offset }

def liftWasmV2Instr : RWInstr → Instr
  | .Unreachable      => .unreachable
  | .Block bt         => .block (liftWasmV2BlockType bt)
  | .Loop bt          => .loop (liftWasmV2BlockType bt)
  | .If bt            => .if_ (liftWasmV2BlockType bt)
  | .Else             => .else_
  | .End              => .end
  | .Br lbl           => .br (u32ToUInt32 lbl)
  | .BrTable ls d     => .brTable (u32sToUInt32List ls.val) (u32ToUInt32 d)
  | .Return           => .ret
  | .Call fi          => .call (u32ToUInt32 fi)
  | .LocalGet li      => .localGet (u32ToUInt32 li)
  | .LocalSet li      => .localSet (u32ToUInt32 li)
  | .I32Load m        => .i32Load (liftWasmV2MemArg m)
  | .I64Load m        => .i64Load (liftWasmV2MemArg m)
  | .I32Load8S m      => .i32Load8S (liftWasmV2MemArg m)
  | .I32Load8U m      => .i32Load8U (liftWasmV2MemArg m)
  | .I32Load16S m     => .i32Load16S (liftWasmV2MemArg m)
  | .I32Load16U m     => .i32Load16U (liftWasmV2MemArg m)
  | .I64Load8S m      => .i64Load8S (liftWasmV2MemArg m)
  | .I64Load8U m      => .i64Load8U (liftWasmV2MemArg m)
  | .I64Load16S m     => .i64Load16S (liftWasmV2MemArg m)
  | .I64Load16U m     => .i64Load16U (liftWasmV2MemArg m)
  | .I64Load32S m     => .i64Load32S (liftWasmV2MemArg m)
  | .I64Load32U m     => .i64Load32U (liftWasmV2MemArg m)
  | .I32Store m       => .i32Store (liftWasmV2MemArg m)
  | .I64Store m       => .i64Store (liftWasmV2MemArg m)
  | .I32Store8 m      => .i32Store8 (liftWasmV2MemArg m)
  | .I32Store16 m     => .i32Store16 (liftWasmV2MemArg m)
  | .I64Store8 m      => .i64Store8 (liftWasmV2MemArg m)
  | .I64Store16 m     => .i64Store16 (liftWasmV2MemArg m)
  | .I64Store32 m     => .i64Store32 (liftWasmV2MemArg m)
  | .I32Const v       => .i32Const (u32ToUInt32 v)
  | .I64Const v       => .i64Const (u64ToUInt64 v)
  | .I32Eq            => .i32Eq
  | .I32Ne            => .i32Ne
  | .I32LtS           => .i32LtS
  | .I32LtU           => .i32LtU
  | .I32GtS           => .i32GtS
  | .I32GtU           => .i32GtU
  | .I32LeS           => .i32LeS
  | .I32LeU           => .i32LeU
  | .I32GeS           => .i32GeS
  | .I32GeU           => .i32GeU
  | .I64Eq            => .i64Eq
  | .I64Ne            => .i64Ne
  | .I64LtS           => .i64LtS
  | .I64LtU           => .i64LtU
  | .I64GtS           => .i64GtS
  | .I64GtU           => .i64GtU
  | .I64LeS           => .i64LeS
  | .I64LeU           => .i64LeU
  | .I64GeS           => .i64GeS
  | .I64GeU           => .i64GeU
  | .I32Add           => .i32Add
  | .I32Sub           => .i32Sub
  | .I32And           => .i32And
  | .I32Or            => .i32Or
  | .I32Xor           => .i32Xor
  | .I32Shl           => .i32Shl
  | .I32ShrS          => .i32ShrS
  | .I32ShrU          => .i32ShrU
  | .I64Add           => .i64Add
  | .I64Sub           => .i64Sub
  | .I64And           => .i64And
  | .I64Or            => .i64Or
  | .I64Xor           => .i64Xor
  | .I64Shl           => .i64Shl
  | .I64ShrS          => .i64ShrS
  | .I64ShrU          => .i64ShrU
  | .I32WrapI64       => .i32WrapI64
  | .I64ExtendI32S    => .i64ExtendI32S
  | .I64ExtendI32U    => .i64ExtendI32U

def liftWasmV2FuncType (ft : RWFuncType) : FuncType :=
  { params := ft.params.val.map liftWasmV2ValType
    results := ft.results.val.map liftWasmV2ValType }

def liftWasmV2MemLimits (m : RWMemLimits) : MemLimits :=
  { min := u32ToUInt32 m.min, max := m.max.map u32ToUInt32 }

def liftWasmV2ExportDesc : RWExportDesc → ExportDesc
  | .Func i => .func (u32ToUInt32 i)
  | .Mem i  => .mem (u32ToUInt32 i)

def liftWasmV2Export (ex : RWExport) : Export :=
  { «name» := bytesToList ex.name.val, desc := liftWasmV2ExportDesc ex.desc }

def liftWasmV2LocalGroup (g : RWLocalGroup) : LocalGroup :=
  { count := u32ToUInt32 g.count, ty := liftWasmV2ValType g.ty }

def liftWasmV2CodeBody (cb : RWCodeBody) : CodeBody :=
  { localGroups := cb.local_groups.val.map liftWasmV2LocalGroup
    body := cb.body.val.map liftWasmV2Instr }

def liftWasmV2Module (m : RWModule) : Module :=
  { types    := m.types.val.map liftWasmV2FuncType
    funcs    := u32sToUInt32List m.funcs.val
    memories := m.memories.val.map liftWasmV2MemLimits
    exports  := m.exports.val.map liftWasmV2Export
    codes    := m.codes.val.map liftWasmV2CodeBody }

def liftWasmV2SectionAcc (acc : RWSecAcc) : SectionAcc :=
  { prevSec    := u8ToUInt8 acc.prev_sec
    seenType   := acc.seen_type
    seenFunc   := acc.seen_func
    seenMem    := acc.seen_mem
    seenExport := acc.seen_export
    seenCode   := acc.seen_code
    types      := acc.types.val.map liftWasmV2FuncType
    funcs      := u32sToUInt32List acc.funcs.val
    memories   := acc.memories.val.map liftWasmV2MemLimits
    exports    := acc.exports.val.map liftWasmV2Export
    codes      := acc.codes.val.map liftWasmV2CodeBody }

def liftWasmV2FuncPlan (fp : RWFuncPlan) : WasmV2FuncPlan :=
  { valLocals := u32sToUInt32List fp.val_locals.val
    pcLocal   := u32ToUInt32 fp.pc_local }

def liftWasmV2Plan (p : RWPlan) : WasmV2Plan :=
  { funcs := p.funcs.val.map liftWasmV2FuncPlan }

/-! ## 2. Scalar, Shift, Slice, and Vector Helpers -/

private theorem ok_some_eq {α : Type} {a b : α} (h : ok (some a) = ok (some b)) : a = b := by
  simpa [ok.injEq] using h

private theorem u8ToUInt8_inj {x y : Std.U8} : u8ToUInt8 x = u8ToUInt8 y ↔ x = y := by
  constructor
  · intro h; apply UScalar.eq_of_val_eq
    have := congrArg UInt8.toNat h; simpa [u8ToUInt8_toNat] using this
  · intro h; rw [h]

private theorem u8ToUInt8_and (x y : Std.U8) :
    u8ToUInt8 (x &&& y) = u8ToUInt8 x &&& u8ToUInt8 y :=
  u8ToUInt8_of_bv _ _ (by simp [u8ToUInt8])

private theorem u8ToUInt8_lt_iff (x y : Std.U8) :
    (u8ToUInt8 x < u8ToUInt8 y) ↔ (x.val < y.val) := by
  change (u8ToUInt8 x).toNat < (u8ToUInt8 y).toNat ↔ x.val < y.val; rfl

private theorem u8ToUInt8_le_iff (x y : Std.U8) :
    (u8ToUInt8 x ≤ u8ToUInt8 y) ↔ (x.val ≤ y.val) := by
  change (u8ToUInt8 x).toNat ≤ (u8ToUInt8 y).toNat ↔ x.val ≤ y.val; rfl

private theorem u32ToUInt32_lt_iff (x y : Std.U32) :
    (u32ToUInt32 x < u32ToUInt32 y) ↔ (x.val < y.val) := by
  change (u32ToUInt32 x).toNat < (u32ToUInt32 y).toNat ↔ x.val < y.val; rfl

private theorem u32ToUInt32_add_ok {x y z : Std.U32} (h : x + y = ok z) :
    u32ToUInt32 z = u32ToUInt32 x + u32ToUInt32 y := by
  have hv := uscalar_add_ok h
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hz : z.val < 2 ^ 32 := z.hBounds
  show z.val = (x.bv + y.bv).toNat
  rw [BitVec.toNat_add, show x.bv.toNat = x.val from rfl, show y.bv.toNat = y.val from rfl,
      ← hv, Nat.mod_eq_of_lt hz]

private theorem u32ToUInt32_sub_ok {x y z : Std.U32} (h : x - y = ok z) :
    u32ToUInt32 z = u32ToUInt32 x - u32ToUInt32 y := by
  have ⟨hle, hv⟩ := uscalar_sub_ok h
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  show z.val = (x.bv - y.bv).toNat
  rw [BitVec.toNat_sub, show x.bv.toNat = x.val from rfl, show y.bv.toNat = y.val from rfl]
  have hx : x.val < 2 ^ 32 := x.hBounds
  have hz : z.val < 2 ^ 32 := z.hBounds
  have : 2 ^ 32 - y.val + x.val = 2 ^ 32 + (x.val - y.val) := by omega
  rw [this, Nat.add_mod_left, ← hv, Nat.mod_eq_of_lt hz]

private theorem u32ToUInt32_ofNat_val (x : Std.U32) :
    UInt32.ofNat x.val = u32ToUInt32 x := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change x.val % 4294967296 = x.val
  exact Nat.mod_eq_of_lt x.hBounds

private theorem u32ToUInt32_ofNat_eq {n : Nat} {x : Std.U32} (h : x.val = n) :
    u32ToUInt32 x = UInt32.ofNat n := by
  rw [← h, u32ToUInt32_ofNat_val]

private theorem u64ToUInt64_toUInt32_eq (x : Std.U64) :
    (u64ToUInt64 x).toUInt32 = u32ToUInt32 (UScalar.cast .U32 x) := by
  apply UInt32.eq_of_toBitVec_eq
  simp [u64ToUInt64, u32ToUInt32, UScalar.cast_bv_eq]

private theorem u8_cast_u32_eq (x : Std.U8) :
    u32ToUInt32 (UScalar.cast .U32 x) = (u8ToUInt8 x).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  simp [u8ToUInt8, u32ToUInt32, UScalar.cast_bv_eq]

private theorem u8_cast_u64_eq' (x : Std.U8) :
    u64ToUInt64 (UScalar.cast .U64 x) = (u8ToUInt8 x).toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  simp [u8ToUInt8, u64ToUInt64, UScalar.cast_bv_eq]

private theorem u32_cast_u64_eq' (x : Std.U32) :
    u64ToUInt64 (UScalar.cast .U64 x) = (u32ToUInt32 x).toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  simp [u32ToUInt32, u64ToUInt64, UScalar.cast_bv_eq]

private theorem u32_cast_usize_val' (x : Std.U32) :
    (UScalar.cast .Usize x).val = x.val := by
  have h1 : (UScalar.cast .Usize x).val = x.val % 2 ^ UScalarTy.Usize.numBits := by
    change (UScalar.cast .Usize x).bv.toNat = _
    rw [UScalar.cast_bv_eq .Usize x, BitVec.toNat_setWidth]; rfl
  have h32 : 32 ≤ UScalarTy.Usize.numBits := by
    have := System.Platform.numBits_eq; rcases this with h | h <;> simp [h]
  have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) h32
  rw [h1]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.hBounds hpow)

private theorem u32_shl_u32_ok {a res : Std.U32} {sh : Std.U32} (h : a <<< sh = ok res) :
    sh.val < 32 ∧ u32ToUInt32 res = u32ToUInt32 a <<< u32ToUInt32 sh := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft] at h
  split at h
  · rename_i hlt
    simp only [ok.injEq] at h; subst h
    refine ⟨hlt, ?_⟩
    apply UInt32.eq_of_toBitVec_eq
    simp only [u32ToUInt32, UInt32.toBitVec_shiftLeft]
    have hm : sh.bv.toNat % 32 = sh.val := Nat.mod_eq_of_lt hlt
    change a.bv.shiftLeft sh.val = a.bv <<< (sh.bv.toNat % 32)
    rw [hm]; rfl
  · simp at h

private theorem u32_shl_i32_ok {a res : Std.U32} {sh : Std.I32} (h : a <<< sh = ok res) :
    0 ≤ sh.val ∧ sh.val.toNat < 32 ∧ u32ToUInt32 res = u32ToUInt32 a <<< UInt32.ofNat sh.val.toNat := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft] at h
  split at h
  · rename_i hge
    split at h
    · rename_i hlt
      simp only [ok.injEq] at h; subst h
      have hltN : sh.val.toNat < 32 := by simpa [IScalar.toNat] using hlt
      refine ⟨hge, hltN, ?_⟩
      apply UInt32.eq_of_toBitVec_eq
      simp only [u32ToUInt32, UInt32.toBitVec_shiftLeft]
      have hm : (UInt32.ofNat sh.val.toNat).toBitVec.toNat % 32 = sh.val.toNat := by
        have hlt2 : sh.val.toNat < 2 ^ 32 := by omega
        show (BitVec.ofNat 32 sh.val.toNat).toNat % 32 = sh.val.toNat
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hltN]
      change a.bv.shiftLeft sh.val.toNat = a.bv <<< ((UInt32.ofNat sh.val.toNat).toBitVec.toNat % 32)
      rw [hm]; rfl
    · simp at h
  · simp at h

private theorem u64_shl_i32_ok {a res : Std.U64} {sh : Std.I32} (h : a <<< sh = ok res) :
    0 ≤ sh.val ∧ sh.val.toNat < 64 ∧ u64ToUInt64 res = u64ToUInt64 a <<< UInt64.ofNat sh.val.toNat := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft] at h
  split at h
  · rename_i hge
    split at h
    · rename_i hlt
      simp only [ok.injEq] at h; subst h
      have hltN : sh.val.toNat < 64 := by simpa [IScalar.toNat] using hlt
      refine ⟨hge, hltN, ?_⟩
      apply UInt64.eq_of_toBitVec_eq
      simp only [u64ToUInt64, UInt64.toBitVec_shiftLeft]
      have hm : (UInt64.ofNat sh.val.toNat).toBitVec.toNat % 64 = sh.val.toNat := by
        have hlt2 : sh.val.toNat < 2 ^ 64 := by omega
        show (BitVec.ofNat 64 sh.val.toNat).toNat % 64 = sh.val.toNat
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hltN]
      change a.bv.shiftLeft sh.val.toNat = a.bv <<< ((UInt64.ofNat sh.val.toNat).toBitVec.toNat % 64)
      rw [hm]; rfl
    · simp at h
  · simp at h

private theorem vec_is_empty_ok {α : Type} (v : alloc.vec.Vec α) :
    alloc.vec.Vec.is_empty v = ok v.val.isEmpty := by
  unfold alloc.vec.Vec.is_empty
  have hl : v.length = v.val.length := rfl
  rw [hl]
  cases v.val <;> simp

private theorem slice_is_empty_ok {α : Type} (s : Slice α) :
    core.slice.Slice.is_empty s = ok s.val.isEmpty := by
  unfold core.slice.Slice.is_empty
  have hl : s.length = s.val.length := rfl
  rw [hl]
  cases s.val <;> simp

private abbrev vec_deref_ok := @vec_deref_eq
private abbrev vec_slice_val_eq := @vec_slice_val

private theorem getElem?_bytesToList (xs : List Std.U8) (i : Nat) :
    (bytesToList xs)[i]? = (xs[i]?).map u8ToUInt8 := by
  simp [bytesToList, List.getElem?_map]

private theorem getElem?_u32sToUInt32List (xs : List Std.U32) (i : Nat) :
    (u32sToUInt32List xs)[i]? = (xs[i]?).map u32ToUInt32 := by
  simp [u32sToUInt32List, List.getElem?_map]

private theorem uscalar_div_65536_val {a c : Std.U32} (h : a / 65536#u32 = ok c) :
    c.val = a.val / 65536 := by
  change UScalar.div a 65536#u32 = ok c at h
  unfold UScalar.div at h
  split at h
  · simp only [ok.injEq] at h; subst h; exact BitVec.toNat_udiv
  · simp at h

private theorem uscalar_cast_u8_val_of_lt {x : Std.U32} (h : x.val < 256) :
    (UScalar.cast .U8 x).val = x.val := by
  simp only [UScalar.cast_val_eq]
  change x.val % 256 = x.val
  exact Nat.mod_eq_of_lt h

private theorem uscalar_usize_cast_u32_val {x : Std.Usize} (h : x.val < 4294967296) :
    (UScalar.cast .U32 x).val = x.val := by
  simp only [UScalar.cast_val_eq]
  change x.val % 4294967296 = x.val
  exact Nat.mod_eq_of_lt h

private theorem u32ToUInt32_usize_cast_eq {x : Std.Usize} (h : x.val < 4294967296) :
    u32ToUInt32 (UScalar.cast .U32 x) = UInt32.ofNat x.val :=
  u32ToUInt32_ofNat_eq (uscalar_usize_cast_u32_val h)

private theorem u32_of_val_eq_u32 {x y : Std.U32} (h : x.val = y.val) : x = y :=
  UScalar.eq_of_val_eq h

private theorem u8_val_eq_u8 {x y : Std.U8} (h : x.val = y.val) : x = y :=
  UScalar.eq_of_val_eq h

private theorem slice_index_u8_eq {bytes : Slice Std.U8} {i : Std.Usize} {b : Std.U8}
    (h : Slice.index_usize bytes i = ok b) :
    (bytesToList bytes.val)[i.val]? = some (u8ToUInt8 b) := by
  have ⟨_, hg⟩ := slice_index_ok h
  simp [bytesToList, List.getElem?_map, hg]

private theorem u32_bne_iff {a b : Std.U32} : (a != b) = true ↔ a.val ≠ b.val := by
  constructor
  · exact uscalar_bne_true
  · intro hne
    simp only [bne, Bool.not_eq_true', beq_eq_false_iff_ne]
    intro he; exact hne (congrArg UScalar.val he)

private theorem u8_bne_iff {a b : Std.U8} : (a != b) = true ↔ a.val ≠ b.val := by
  constructor
  · exact uscalar_bne_true
  · intro hne
    simp only [bne, Bool.not_eq_true', beq_eq_false_iff_ne]
    intro he; exact hne (congrArg UScalar.val he)

/-! ## 3. `wasm_bin` Binary Decoder Refinement -/

private theorem push_repeat_ty_refines (ty : RWValType) :
    ∀ (rem : Nat) (rrem : Std.Usize) (out res : alloc.vec.Vec RWValType),
      rrem.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.push_repeat_ty ty rrem out = ok res →
      res.val.map liftWasmV2ValType =
        out.val.map liftWasmV2ValType ++ List.replicate rem (liftWasmV2ValType ty)
  | 0, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.push_repeat_ty] at h
      have hz : rrem = 0#usize := UScalar.eq_of_val_eq (by change rrem.val = 0; omega)
      simp only [hz, ↓reduceIte, ok.injEq] at h; subst h
      simp [List.replicate_zero]
  | rem + 1, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.push_repeat_ty] at h
      have hnz : rrem ≠ 0#usize := fun hz => by
        have := congrArg UScalar.val hz; change rrem.val = 0 at this; omega
      simp only [hnz, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨out1, hout1, h⟩
      rcases ok_bind_elim h with ⟨r1, hr1, hrec⟩
      have ho1 := vec_push_ok hout1
      have hr1v : r1.val = rem := by have := (uscalar_sub_ok hr1).2; change r1.val = rrem.val - 1 at this; omega
      have hih := push_repeat_ty_refines ty rem r1 out1 res hr1v hrec
      rw [hih, ho1, List.map_append, List.map_cons, List.map_nil, List.replicate_succ]
      simp [List.append_assoc]

private theorem expand_local_groups_at_refines (groups : Slice RWLocalGroup) :
    ∀ (n : Nat) (gi : Std.Usize) (out res : alloc.vec.Vec RWValType),
      groups.val.length - gi.val = n →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.expand_local_groups_at groups gi out = ok (some res) →
      expandLocalGroupsAt (groups.val.map liftWasmV2LocalGroup) gi.val (out.val.map liftWasmV2ValType) =
        some (res.val.map liftWasmV2ValType)
  | 0, gi, out, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.expand_local_groups_at] at h
      have hge : gi ≥ Slice.len groups := by show (Slice.len groups).val ≤ gi.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Option.some.injEq] at h; cases h
      rw [expandLocalGroupsAt_unfold]
      have hnot : ¬(gi.val < (groups.val.map liftWasmV2LocalGroup).length) := by
        have : groups.val.length ≤ gi.val := hge
        simp; omega
      simp only [hnot, ↓reduceDIte]
  | n + 1, gi, out, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.expand_local_groups_at] at h
      have hlt : ¬(gi ≥ Slice.len groups) := by show ¬((Slice.len groups).val ≤ gi.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨g, hg, h⟩
      have ⟨_, hgg⟩ := slice_index_ok hg
      simp only [lift, bind_ok] at h
      split at h; · simp at h
      rename_i hleMax
      rcases ok_bind_elim h with ⟨remMax, hremMax, h⟩
      split at h; · simp at h
      rename_i hcntOk
      rcases ok_bind_elim h with ⟨nextOut, hpush, h⟩
      rcases ok_bind_elim h with ⟨gi1, hgi1, hrec⟩
      have hgi1v : gi1.val = gi.val + 1 := uscalar_add_ok hgi1
      have hmaxVal : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.MAX_WASM_V2_LOCALS.val = maxWasmV2Locals := by
        unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.MAX_WASM_V2_LOCALS maxWasmV2Locals; rfl
      have hleMax' : ¬(out.val.length > maxWasmV2Locals) := by
        intro hc; apply hleMax
        show magnetite_ir_v2.magnetite_v2_validator.wasm_bin.MAX_WASM_V2_LOCALS.val < (alloc.vec.Vec.len out).val
        rw [vec_len_val, hmaxVal]; exact hc
      have hremVal : remMax.val = maxWasmV2Locals - out.val.length := by
        have := (uscalar_sub_ok hremMax).2; rw [vec_len_val, hmaxVal] at this; exact this
      have hcntVal : (UScalar.cast .Usize g.count).val = g.count.val := u32_cast_usize_val' g.count
      have hcntOk' : ¬(g.count.val > maxWasmV2Locals - out.val.length) := by
        intro hc; apply hcntOk
        show remMax.val < (UScalar.cast .Usize g.count).val
        rw [hremVal, hcntVal]; exact hc
      have hpushEq := push_repeat_ty_refines g.ty g.count.val (UScalar.cast .Usize g.count) out nextOut hcntVal hpush
      have hih := expand_local_groups_at_refines groups n gi1 nextOut res (by omega) hrec
      rw [hgi1v] at hih
      have hgiLt : gi.val < (groups.val.map liftWasmV2LocalGroup).length := by
        simp; exact (List.getElem?_eq_some_iff.mp hgg).1
      have hgetMap : (groups.val.map liftWasmV2LocalGroup)[gi.val] = liftWasmV2LocalGroup g := by
        have h1 := List.getElem?_eq_getElem hgiLt
        rw [List.getElem?_map, hgg, Option.map_some] at h1
        exact Option.some.inj h1.symm
      rw [expandLocalGroupsAt_unfold]
      simp only [hgiLt, ↓reduceDIte, hgetMap, liftWasmV2LocalGroup]
      have hcntNat : (u32ToUInt32 g.count).toNat = g.count.val := rfl
      have hlenMap : (out.val.map liftWasmV2ValType).length = out.val.length := List.length_map _
      have hc1 : ¬((out.val.map liftWasmV2ValType).length > maxWasmV2Locals) := by rw [hlenMap]; exact hleMax'
      have hc2 : ¬((u32ToUInt32 g.count).toNat > maxWasmV2Locals - (out.val.map liftWasmV2ValType).length) := by
        rw [hlenMap, hcntNat]; exact hcntOk'
      simp only [hc1, hc2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [hcntNat, ← hpushEq]
      exact hih

theorem expand_local_groups_refines (groups : Slice RWLocalGroup) (res : alloc.vec.Vec RWValType)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.expand_local_groups groups = ok (some res)) :
    expandLocalGroups (groups.val.map liftWasmV2LocalGroup) = some (res.val.map liftWasmV2ValType) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.expand_local_groups at h
  have h0 := expand_local_groups_at_refines groups groups.val.length 0#usize _ res (by simp) h
  simpa [expandLocalGroups] using h0

private theorem read_u8_refines (bytes : Slice Std.U8) (pos end_ nextPos : Std.Usize) (b : Std.U8)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.read_u8 bytes pos end_ = ok (some (b, nextPos))) :
    readU8 (bytesToList bytes.val) pos.val end_.val = some (u8ToUInt8 b, nextPos.val) ∧
    pos.val < end_.val ∧ nextPos.val = pos.val + 1 ∧ pos.val < bytes.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.read_u8 at h
  by_cases hgeEnd : pos ≥ end_
  · simp [hgeEnd] at h
  simp only [hgeEnd, ↓reduceIte] at h
  by_cases hgeLen : pos ≥ Slice.len bytes
  · simp [hgeLen] at h
  simp only [hgeLen, ↓reduceIte] at h
  have hltEnd := hgeEnd
  rcases ok_bind_elim h with ⟨b1, hb1, h⟩
  rcases ok_bind_elim h with ⟨np, hnp, h⟩
  simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  have hnpv : np.val = pos.val + 1 := uscalar_add_ok hnp
  have hltEnd' : ¬(pos.val ≥ end_.val) := fun hc => hltEnd hc
  have hget := slice_index_u8_eq hb1
  have hltLen' : pos.val < bytes.val.length := by
    have := (slice_index_ok hb1).1; exact this
  refine ⟨?_, by omega, hnpv, hltLen'⟩
  unfold readU8
  simp only [hltEnd', ↓reduceIte, hget, hnpv]

private theorem decode_leb_u32_at_refines (bytes : Slice Std.U8) :
    ∀ (k : Nat) (pos end_ nextPos : Std.Usize) (acc shift step v : Std.U32),
      5 - step.val = k →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_u32_at bytes pos end_ acc shift step =
        ok (some (v, nextPos)) →
      decodeLebU32At (bytesToList bytes.val) pos.val end_.val
        (u32ToUInt32 acc) (u32ToUInt32 shift) (u32ToUInt32 step) =
          some (u32ToUInt32 v, nextPos.val)
  | 0, pos, end_, nextPos, acc, shift, step, v, hk, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_u32_at] at h
      have hge : step ≥ 5#u32 := by show 5 ≤ step.val; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; simp at h
  | k + 1, pos, end_, nextPos, acc, shift, step, v, hk, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_u32_at] at h
      have hlt5 : ¬(step ≥ 5#u32) := by show ¬(5 ≤ step.val); omega
      simp only [hlt5, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o, ho, h⟩
      cases o with
      | none => simp at h
      | some p =>
          rcases p with ⟨b, np⟩
          simp only [uncurry_apply_pair] at h
          have ⟨hread, _, _, _⟩ := read_u8_refines bytes pos end_ np b ho
          simp only [lift, bind_ok] at h
          rw [decodeLebU32At_unfold]
          have hlt5' : ¬((u32ToUInt32 step).toNat ≥ 5) := by change ¬(step.val ≥ 5); omega
          simp only [hlt5', ↓reduceIte, hread]
          have hlow : u32ToUInt32 (UScalar.cast .U32 (b &&& 127#u8)) =
              (u8ToUInt8 b &&& 0x7F).toUInt32 := by
            rw [u8_cast_u32_eq, u8ToUInt8_and]; rfl
          by_cases h4 : step = 4#u32
          · subst h4
            simp only [↓reduceIte] at h
            have h4eq : ((u32ToUInt32 4#u32) == 4) = true := rfl
            simp only [h4eq, ↓reduceIte] at h ⊢
            by_cases hhi : ((b &&& 240#u8) != 0#u8) = true
            · simp [hhi, ok.injEq] at h
            · have hhi' : ((u8ToUInt8 b &&& 0xF0) != 0) = false := by
                have hbf : (b &&& 240#u8) = 0#u8 := UScalar.eq_of_val_eq (uscalar_bne_false hhi)
                change ((u8ToUInt8 b &&& u8ToUInt8 240#u8) != 0) = false
                rw [← u8ToUInt8_and, hbf]; rfl
              simp only [hhi, Bool.false_eq_true, ↓reduceIte, hhi'] at h ⊢
              rcases ok_bind_elim h with ⟨sh, hsh, h⟩
              simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ⟨_, _, hshEq⟩ := u32_shl_i32_ok hsh
              have h28 : UInt32.ofNat (28#i32).val.toNat = 28 := rfl
              rw [h28] at hshEq
              rw [← hlow, ← hshEq]
              exact congrArg (fun x => some (x, np.val)) (u32ToUInt32_or acc sh).symm
          · have h4f : ((u32ToUInt32 step) == 4) = false := by
              rw [beq_eq_false_iff_ne]
              intro he; apply h4
              exact UScalar.eq_of_val_eq (by have := congrArg UInt32.toNat he; simpa [u32ToUInt32_toNat] using this)
            simp only [h4, ↓reduceIte, h4f, Bool.false_eq_true] at h ⊢
            by_cases hsh28 : shift ≥ 28#u32
            · simp [hsh28] at h
            · have hsh28' : ¬((u32ToUInt32 shift).toNat ≥ 28) := fun hc => hsh28 hc
              simp only [hsh28, ↓reduceIte, hsh28'] at h ⊢
              rcases ok_bind_elim h with ⟨sh, hsh, h⟩
              have ⟨_, hshEq⟩ := u32_shl_u32_ok hsh
              have haccEq : u32ToUInt32 (acc ||| sh) =
                  u32ToUInt32 acc ||| ((u8ToUInt8 b &&& 0x7F).toUInt32 <<< u32ToUInt32 shift) := by
                rw [u32ToUInt32_or, hshEq, hlow]
              by_cases hcont : (b &&& 128#u8) = 0#u8
              · have hcont' : ((u8ToUInt8 b &&& 0x80) == 0) = true := by
                  change ((u8ToUInt8 b &&& u8ToUInt8 128#u8) == 0) = true
                  rw [← u8ToUInt8_and, hcont]; rfl
                simp only [hcont, ↓reduceIte, hcont', ok.injEq, Option.some.injEq, Prod.mk.injEq] at h ⊢
                rcases h with ⟨rfl, rfl⟩
                exact ⟨haccEq.symm, rfl⟩
              · have hcont' : ((u8ToUInt8 b &&& 0x80) == 0) = false := by
                  change ((u8ToUInt8 b &&& u8ToUInt8 128#u8) == 0) = false
                  rw [← u8ToUInt8_and, beq_eq_false_iff_ne]
                  intro he; apply hcont; exact u8ToUInt8_inj.mp he
                simp only [hcont, ↓reduceIte, hcont', Bool.false_eq_true] at h ⊢
                rcases ok_bind_elim h with ⟨sh1, hsh1, h⟩
                rcases ok_bind_elim h with ⟨st1, hst1, hrec⟩
                have hst1v : st1.val = step.val + 1 := uscalar_add_ok hst1
                have hsh1Eq : u32ToUInt32 sh1 = u32ToUInt32 shift + 7 := u32ToUInt32_add_ok hsh1
                have hst1Eq : u32ToUInt32 st1 = u32ToUInt32 step + 1 := u32ToUInt32_add_ok hst1
                have hih := decode_leb_u32_at_refines bytes k np end_ nextPos (acc ||| sh) sh1 st1 v
                  (by omega) hrec
                rw [haccEq, hsh1Eq, hst1Eq] at hih
                exact hih

private theorem decode_leb_u32_refines (bytes : Slice Std.U8) (start end_ nextPos : Std.Usize) (v : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_u32 bytes start end_ = ok (some (v, nextPos))) :
    decodeLebU32 (bytesToList bytes.val) start.val end_.val = some (u32ToUInt32 v, nextPos.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_u32 at h
  exact decode_leb_u32_at_refines bytes 5 start end_ nextPos 0#u32 0#u32 0#u32 v rfl h

private theorem decode_leb_s32_at_refines (bytes : Slice Std.U8) :
    ∀ (k : Nat) (pos end_ nextPos : Std.Usize) (acc shift step v : Std.U32),
      5 - step.val = k →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_s32_at bytes pos end_ acc shift step =
        ok (some (v, nextPos)) →
      decodeLebS32At (bytesToList bytes.val) pos.val end_.val
        (u32ToUInt32 acc) (u32ToUInt32 shift) (u32ToUInt32 step) =
          some (u32ToUInt32 v, nextPos.val)
  | 0, pos, end_, nextPos, acc, shift, step, v, hk, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_s32_at] at h
      have hge : step ≥ 5#u32 := by show 5 ≤ step.val; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; simp at h
  | k + 1, pos, end_, nextPos, acc, shift, step, v, hk, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_s32_at] at h
      have hlt5 : ¬(step ≥ 5#u32) := by show ¬(5 ≤ step.val); omega
      simp only [hlt5, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o, ho, h⟩
      cases o with
      | none => simp at h
      | some p =>
          rcases p with ⟨b, np⟩
          simp only [uncurry_apply_pair] at h
          have ⟨hread, _, _, _⟩ := read_u8_refines bytes pos end_ np b ho
          simp only [lift, bind_ok] at h
          rw [decodeLebS32At_unfold]
          have hlt5' : ¬((u32ToUInt32 step).toNat ≥ 5) := by change ¬(step.val ≥ 5); omega
          simp only [hlt5', ↓reduceIte, hread]
          have hlow : u32ToUInt32 (UScalar.cast .U32 (b &&& 127#u8)) =
              (u8ToUInt8 b &&& 0x7F).toUInt32 := by
            rw [u8_cast_u32_eq, u8ToUInt8_and]; rfl
          by_cases h4 : step = 4#u32
          · subst h4
            simp only [↓reduceIte] at h
            have h4eq : ((u32ToUInt32 4#u32) == 4) = true := rfl
            simp only [h4eq, ↓reduceIte] at h ⊢
            by_cases h80 : ((b &&& 128#u8) != 0#u8) = true
            · simp [h80] at h
            · have h80' : ((u8ToUInt8 b &&& 0x80) != 0) = false := by
                have hbf : (b &&& 128#u8) = 0#u8 := UScalar.eq_of_val_eq (uscalar_bne_false h80)
                change ((u8ToUInt8 b &&& u8ToUInt8 128#u8) != 0) = false
                rw [← u8ToUInt8_and, hbf]; rfl
              simp only [h80, Bool.false_eq_true, ↓reduceIte, h80'] at h ⊢
              have htopEq : u8ToUInt8 (b &&& 120#u8) = u8ToUInt8 b &&& 0x78 := by
                rw [u8ToUInt8_and]; rfl
              have hStepEnd : ∀ (hE : (do
                  let i4 ← UScalar.cast .U32 (b &&& 15#u8) <<< 28#i32
                  ok (some (acc ||| i4, np))) = ok (some (v, nextPos))),
                  some (u32ToUInt32 acc ||| ((u8ToUInt8 b &&& 0x0F).toUInt32 <<< 28), np.val) =
                    some (u32ToUInt32 v, nextPos.val) := by
                intro hE
                rcases ok_bind_elim hE with ⟨sh, hsh, hE⟩
                simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hE
                rcases hE with ⟨rfl, rfl⟩
                have ⟨_, _, hshEq⟩ := u32_shl_i32_ok hsh
                have h28 : UInt32.ofNat (28#i32).val.toNat = 28 := rfl
                rw [h28] at hshEq
                have hl15 : u32ToUInt32 (UScalar.cast .U32 (b &&& 15#u8)) =
                    (u8ToUInt8 b &&& 0x0F).toUInt32 := by
                  rw [u8_cast_u32_eq, u8ToUInt8_and]; rfl
                rw [← hl15, ← hshEq]
                exact congrArg (fun x => some (x, np.val)) (u32ToUInt32_or acc sh).symm
              by_cases ht0 : ((b &&& 120#u8) != 0#u8) = true
              · simp only [ht0, ↓reduceIte] at h
                by_cases ht78 : ((b &&& 120#u8) != 120#u8) = true
                · simp [ht78] at h
                · simp only [ht78, Bool.false_eq_true, ↓reduceIte] at h
                  have ht78' : ((u8ToUInt8 b &&& 0x78) != 0x78) = false := by
                    have hbf : (b &&& 120#u8) = 120#u8 := UScalar.eq_of_val_eq (uscalar_bne_false ht78)
                    rw [← htopEq, hbf]; rfl
                  simp only [ht78', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  exact hStepEnd h
              · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at h
                have ht0' : ((u8ToUInt8 b &&& 0x78) != 0x00) = false := by
                  have hbf : (b &&& 120#u8) = 0#u8 := UScalar.eq_of_val_eq (uscalar_bne_false ht0)
                  rw [← htopEq, hbf]; rfl
                simp only [ht0', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                exact hStepEnd h
          · have h4f : ((u32ToUInt32 step) == 4) = false := by
              rw [beq_eq_false_iff_ne]
              intro he; apply h4
              exact UScalar.eq_of_val_eq (by have := congrArg UInt32.toNat he; simpa [u32ToUInt32_toNat] using this)
            simp only [h4, ↓reduceIte, h4f, Bool.false_eq_true] at h ⊢
            by_cases hsh28 : shift ≥ 28#u32
            · simp [hsh28] at h
            · have hsh28' : ¬((u32ToUInt32 shift).toNat ≥ 28) := fun hc => hsh28 hc
              simp only [hsh28, ↓reduceIte, hsh28'] at h ⊢
              rcases ok_bind_elim h with ⟨sh, hsh, h⟩
              rcases ok_bind_elim h with ⟨nextShift, hns, h⟩
              have ⟨_, hshEq⟩ := u32_shl_u32_ok hsh
              have haccEq : u32ToUInt32 (acc ||| sh) =
                  u32ToUInt32 acc ||| ((u8ToUInt8 b &&& 0x7F).toUInt32 <<< u32ToUInt32 shift) := by
                rw [u32ToUInt32_or, hshEq, hlow]
              have hnsEq : u32ToUInt32 nextShift = u32ToUInt32 shift + 7 := u32ToUInt32_add_ok hns
              by_cases hcont : (b &&& 128#u8) = 0#u8
              · have hcont' : ((u8ToUInt8 b &&& 0x80) == 0) = true := by
                  change ((u8ToUInt8 b &&& u8ToUInt8 128#u8) == 0) = true
                  rw [← u8ToUInt8_and, hcont]; rfl
                simp only [hcont, ↓reduceIte, hcont'] at h ⊢
                by_cases hsg : ((b &&& 64#u8) != 0#u8) = true
                · have hsg' : ((u8ToUInt8 b &&& 0x40) != 0) = true := by
                    change ((u8ToUInt8 b &&& u8ToUInt8 64#u8) != 0) = true
                    rw [← u8ToUInt8_and]
                    simp only [bne_iff_ne]; intro he
                    exact uscalar_bne_true hsg (congrArg UScalar.val (u8ToUInt8_inj.mp he))
                  simp only [hsg, ↓reduceIte, hsg', Bool.true_and] at h ⊢
                  by_cases hns32 : nextShift < 32#u32
                  · have hns32' : (u32ToUInt32 nextShift).toNat < 32 := hns32
                    simp only [hns32, ↓reduceIte] at h
                    rw [← hnsEq]; simp only [hns32']
                    rcases ok_bind_elim h with ⟨mask, hmask, h⟩
                    simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    have ⟨_, hmaskEq⟩ := u32_shl_u32_ok hmask
                    have hcomp : u32ToUInt32 (~~~ 0#u32) = (0xFFFFFFFF : UInt32) := rfl
                    rw [hcomp] at hmaskEq
                    rw [← haccEq, ← hmaskEq]
                    exact congrArg (fun x => some (x, np.val)) (u32ToUInt32_or _ _).symm
                  · have hns32' : ¬((u32ToUInt32 nextShift).toNat < 32) := fun hc => hns32 hc
                    simp only [hns32, ↓reduceIte, ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    rw [← hnsEq]; simp only [hns32', decide_false, Bool.false_eq_true, ↓reduceIte]; exact congrArg (fun x => some (x, np.val)) haccEq.symm
                · have hsg' : ((u8ToUInt8 b &&& 0x40) != 0) = false := by
                    have hbf : (b &&& 64#u8) = 0#u8 := UScalar.eq_of_val_eq (uscalar_bne_false hsg)
                    change ((u8ToUInt8 b &&& u8ToUInt8 64#u8) != 0) = false
                    rw [← u8ToUInt8_and, hbf]; rfl
                  simp only [hsg, Bool.false_eq_true, ↓reduceIte, hsg', Bool.false_and,
                    ok.injEq, Option.some.injEq, Prod.mk.injEq] at h ⊢
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨haccEq.symm, rfl⟩
              · have hcont' : ((u8ToUInt8 b &&& 0x80) == 0) = false := by
                  change ((u8ToUInt8 b &&& u8ToUInt8 128#u8) == 0) = false
                  rw [← u8ToUInt8_and, beq_eq_false_iff_ne]
                  intro he; apply hcont; exact u8ToUInt8_inj.mp he
                simp only [hcont, ↓reduceIte, hcont', Bool.false_eq_true] at h ⊢
                rcases ok_bind_elim h with ⟨st1, hst1, hrec⟩
                have hst1v : st1.val = step.val + 1 := uscalar_add_ok hst1
                have hst1Eq : u32ToUInt32 st1 = u32ToUInt32 step + 1 := u32ToUInt32_add_ok hst1
                have hih := decode_leb_s32_at_refines bytes k np end_ nextPos (acc ||| sh) nextShift st1 v
                  (by omega) hrec
                rw [haccEq, hnsEq, hst1Eq] at hih
                exact hih

private theorem decode_leb_s32_refines (bytes : Slice Std.U8) (start end_ nextPos : Std.Usize) (v : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_s32 bytes start end_ = ok (some (v, nextPos))) :
    decodeLebS32 (bytesToList bytes.val) start.val end_.val = some (u32ToUInt32 v, nextPos.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_s32 at h
  exact decode_leb_s32_at_refines bytes 5 start end_ nextPos 0#u32 0#u32 0#u32 v rfl h

private theorem decode_leb_s64_at_refines (bytes : Slice Std.U8) :
    ∀ (k : Nat) (pos end_ nextPos : Std.Usize) (acc : Std.U64) (shift step : Std.U32) (v : Std.U64),
      10 - step.val = k →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_s64_at bytes pos end_ acc shift step =
        ok (some (v, nextPos)) →
      decodeLebS64At (bytesToList bytes.val) pos.val end_.val
        (u64ToUInt64 acc) (u32ToUInt32 shift) (u32ToUInt32 step) =
          some (u64ToUInt64 v, nextPos.val)
  | 0, pos, end_, nextPos, acc, shift, step, v, hk, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_s64_at] at h
      have hge : step ≥ 10#u32 := by show 10 ≤ step.val; omega
      simp only [hge, ↓reduceIte, ok.injEq] at h; simp at h
  | k + 1, pos, end_, nextPos, acc, shift, step, v, hk, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_s64_at] at h
      have hlt10 : ¬(step ≥ 10#u32) := by show ¬(10 ≤ step.val); omega
      simp only [hlt10, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o, ho, h⟩
      cases o with
      | none => simp at h
      | some p =>
          rcases p with ⟨b, np⟩
          simp only [uncurry_apply_pair] at h
          have ⟨hread, _, _, _⟩ := read_u8_refines bytes pos end_ np b ho
          simp only [lift, bind_ok] at h
          rw [decodeLebS64At_unfold]
          have hlt10' : ¬((u32ToUInt32 step).toNat ≥ 10) := by change ¬(step.val ≥ 10); omega
          simp only [hlt10', ↓reduceIte, hread]
          have hlow : u64ToUInt64 (UScalar.cast .U64 (b &&& 127#u8)) =
              (u8ToUInt8 b &&& 0x7F).toUInt64 := by
            rw [u8_cast_u64_eq', u8ToUInt8_and]; rfl
          by_cases h9 : step = 9#u32
          · subst h9
            simp only [↓reduceIte] at h
            have h9eq : ((u32ToUInt32 9#u32) == 9) = true := rfl
            simp only [h9eq, ↓reduceIte] at h ⊢
            have hStepEnd : ∀ (hE : (do
                let i3 ← UScalar.cast .U64 (b &&& 1#u8) <<< 63#i32
                ok (some (acc ||| i3, np))) = ok (some (v, nextPos))),
                some (u64ToUInt64 acc ||| ((u8ToUInt8 b &&& 0x01).toUInt64 <<< 63), np.val) =
                  some (u64ToUInt64 v, nextPos.val) := by
              intro hE
              rcases ok_bind_elim hE with ⟨sh, hsh, hE⟩
              simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hE
              rcases hE with ⟨rfl, rfl⟩
              have ⟨_, _, hshEq⟩ := u64_shl_i32_ok hsh
              have h63 : UInt64.ofNat (63#i32).val.toNat = 63 := rfl
              rw [h63] at hshEq
              have hl1 : u64ToUInt64 (UScalar.cast .U64 (b &&& 1#u8)) =
                  (u8ToUInt8 b &&& 0x01).toUInt64 := by
                rw [u8_cast_u64_eq', u8ToUInt8_and]; rfl
              rw [← hl1, ← hshEq]
              exact congrArg (fun x => some (x, np.val)) (u64ToUInt64_or acc sh).symm
            by_cases hb0 : (b != 0#u8) = true
            · simp only [hb0, ↓reduceIte] at h
              by_cases hb7f : (b != 127#u8) = true
              · simp [hb7f] at h
              · simp only [hb7f, Bool.false_eq_true, ↓reduceIte] at h
                have hb7f' : (u8ToUInt8 b != 0x7F) = false := by
                  have hbf : b = 127#u8 := UScalar.eq_of_val_eq (uscalar_bne_false hb7f)
                  rw [hbf]; rfl
                simp only [hb7f', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                exact hStepEnd h
            · simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h
              have hb0' : (u8ToUInt8 b != 0x00) = false := by
                have hbf : b = 0#u8 := UScalar.eq_of_val_eq (uscalar_bne_false hb0)
                rw [hbf]; rfl
              simp only [hb0', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact hStepEnd h
          · have h9f : ((u32ToUInt32 step) == 9) = false := by
              rw [beq_eq_false_iff_ne]
              intro he; apply h9
              exact UScalar.eq_of_val_eq (by have := congrArg UInt32.toNat he; simpa [u32ToUInt32_toNat] using this)
            simp only [h9, ↓reduceIte, h9f, Bool.false_eq_true] at h ⊢
            by_cases hsh63 : shift ≥ 63#u32
            · simp [hsh63] at h
            · have hsh63' : ¬((u32ToUInt32 shift).toNat ≥ 63) := fun hc => hsh63 hc
              simp only [hsh63, ↓reduceIte, hsh63'] at h ⊢
              rcases ok_bind_elim h with ⟨sh, hsh, h⟩
              rcases ok_bind_elim h with ⟨nextShift, hns, h⟩
              have ⟨hlt64, hshEq⟩ := u64_shl_u32_eq hsh
              have hshEq' : u64ToUInt64 sh = (u8ToUInt8 b &&& 0x7F).toUInt64 <<< (u32ToUInt32 shift).toUInt64 := by
                rw [hshEq, hlow]
              have haccEq : u64ToUInt64 (acc ||| sh) =
                  u64ToUInt64 acc ||| ((u8ToUInt8 b &&& 0x7F).toUInt64 <<< (u32ToUInt32 shift).toUInt64) := by
                rw [u64ToUInt64_or, hshEq']
              have hnsEq : u32ToUInt32 nextShift = u32ToUInt32 shift + 7 := u32ToUInt32_add_ok hns
              by_cases hcont : (b &&& 128#u8) = 0#u8
              · have hcont' : ((u8ToUInt8 b &&& 0x80) == 0) = true := by
                  change ((u8ToUInt8 b &&& u8ToUInt8 128#u8) == 0) = true
                  rw [← u8ToUInt8_and, hcont]; rfl
                simp only [hcont, ↓reduceIte, hcont'] at h ⊢
                by_cases hsg : ((b &&& 64#u8) != 0#u8) = true
                · have hsg' : ((u8ToUInt8 b &&& 0x40) != 0) = true := by
                    change ((u8ToUInt8 b &&& u8ToUInt8 64#u8) != 0) = true
                    rw [← u8ToUInt8_and]
                    simp only [bne_iff_ne]; intro he
                    exact uscalar_bne_true hsg (congrArg UScalar.val (u8ToUInt8_inj.mp he))
                  simp only [hsg, ↓reduceIte, hsg', Bool.true_and] at h ⊢
                  by_cases hns64 : nextShift < 64#u32
                  · have hns64' : (u32ToUInt32 nextShift).toNat < 64 := hns64
                    simp only [hns64, ↓reduceIte] at h
                    rw [← hnsEq]; simp only [hns64']
                    rcases ok_bind_elim h with ⟨mask, hmask, h⟩
                    simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    have ⟨_, hmaskEq⟩ := u64_shl_u32_eq hmask
                    have hcomp : u64ToUInt64 (~~~ 0#u64) = (0xFFFFFFFFFFFFFFFF : UInt64) := rfl
                    have hmaskEq' : u64ToUInt64 mask = (0xFFFFFFFFFFFFFFFF : UInt64) <<< (u32ToUInt32 nextShift).toUInt64 := by
                      rw [hmaskEq, hcomp]
                    rw [← haccEq, ← hmaskEq']
                    exact congrArg (fun x => some (x, np.val)) (u64ToUInt64_or _ _).symm
                  · have hns64' : ¬((u32ToUInt32 nextShift).toNat < 64) := fun hc => hns64 hc
                    simp only [hns64, ↓reduceIte, ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    rw [← hnsEq]; simp only [hns64', decide_false, Bool.false_eq_true, ↓reduceIte]; exact congrArg (fun x => some (x, np.val)) haccEq.symm
                · have hsg' : ((u8ToUInt8 b &&& 0x40) != 0) = false := by
                    have hbf : (b &&& 64#u8) = 0#u8 := UScalar.eq_of_val_eq (uscalar_bne_false hsg)
                    change ((u8ToUInt8 b &&& u8ToUInt8 64#u8) != 0) = false
                    rw [← u8ToUInt8_and, hbf]; rfl
                  simp only [hsg, Bool.false_eq_true, ↓reduceIte, hsg', Bool.false_and,
                    ok.injEq, Option.some.injEq, Prod.mk.injEq] at h ⊢
                  rcases h with ⟨rfl, rfl⟩
                  exact ⟨haccEq.symm, rfl⟩
              · have hcont' : ((u8ToUInt8 b &&& 0x80) == 0) = false := by
                  change ((u8ToUInt8 b &&& u8ToUInt8 128#u8) == 0) = false
                  rw [← u8ToUInt8_and, beq_eq_false_iff_ne]
                  intro he; apply hcont; exact u8ToUInt8_inj.mp he
                simp only [hcont, ↓reduceIte, hcont', Bool.false_eq_true] at h ⊢
                rcases ok_bind_elim h with ⟨st1, hst1, hrec⟩
                have hst1v : st1.val = step.val + 1 := uscalar_add_ok hst1
                have hst1Eq : u32ToUInt32 st1 = u32ToUInt32 step + 1 := u32ToUInt32_add_ok hst1
                have hih := decode_leb_s64_at_refines bytes k np end_ nextPos (acc ||| sh) nextShift st1 v
                  (by omega) hrec
                rw [haccEq, hnsEq, hst1Eq] at hih
                exact hih

private theorem decode_leb_s64_refines (bytes : Slice Std.U8) (start end_ nextPos : Std.Usize) (v : Std.U64)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_s64 bytes start end_ = ok (some (v, nextPos))) :
    decodeLebS64 (bytesToList bytes.val) start.val end_.val = some (u64ToUInt64 v, nextPos.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_s64 at h
  exact decode_leb_s64_at_refines bytes 10 start end_ nextPos 0#u64 0#u32 0#u32 v rfl h

private theorem decode_valtype_refines (b : Std.U8) (vt : RWValType)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_valtype b = ok (some vt)) :
    decodeValType (u8ToUInt8 b) = some (liftWasmV2ValType vt) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_valtype at h
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_VALTYPE_I32
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_VALTYPE_I64 at h
  unfold decodeValType wasmValtypeI32 wasmValtypeI64
  by_cases h1 : b = 127#u8
  · subst h1; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at h; subst h; rfl
  · by_cases h2 : b = 126#u8
    · subst h2; simp only [h1, ↓reduceIte, ok.injEq, Option.some.injEq] at h; subst h; rfl
    · simp only [h1, h2, ↓reduceIte, ok.injEq] at h; simp at h

private theorem decode_blocktype_refines (b : Std.U8) (bt : RWBlockType)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_blocktype b = ok (some bt)) :
    decodeBlockType (u8ToUInt8 b) = some (liftWasmV2BlockType bt) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_blocktype at h
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_BLOCKTYPE_EMPTY at h
  unfold decodeBlockType wasmBlocktypeEmpty
  by_cases h1 : b = 64#u8
  · subst h1; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at h; subst h; rfl
  · have h1' : (u8ToUInt8 b == 0x40) = false := by
      rw [beq_eq_false_iff_ne]; intro he; apply h1; exact u8ToUInt8_inj.mp he
    simp only [h1, ↓reduceIte, h1', Bool.false_eq_true] at h ⊢
    rcases ok_bind_elim h with ⟨o, ho, h⟩
    cases o with
    | none => simp at h
    | some vt =>
        simp only [ok.injEq, Option.some.injEq] at h; subst h
        rw [decode_valtype_refines b vt ho]; rfl

private theorem decode_memarg_refines (bytes : Slice Std.U8) (pos end_ nextPos : Std.Usize) (m : RWMemArg)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_memarg bytes pos end_ = ok (some (m, nextPos))) :
    decodeMemArg (bytesToList bytes.val) pos.val end_.val = some (liftWasmV2MemArg m, nextPos.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_memarg at h
  rcases ok_bind_elim h with ⟨o1, ho1, h⟩
  cases o1 with
  | none => simp at h
  | some p1 =>
      rcases p1 with ⟨al, pos1⟩
      rcases ok_bind_elim h with ⟨o2, ho2, h⟩
      cases o2 with
      | none => simp at h
      | some p2 =>
          rcases p2 with ⟨off, pos2⟩
          have ⟨rfl, rfl⟩ := Prod.mk.inj (ok_some_eq h)
          unfold decodeMemArg
          rw [decode_leb_u32_refines bytes pos end_ pos1 al ho1]; dsimp only
          rw [decode_leb_u32_refines bytes pos1 end_ pos2 off ho2]; rfl

private theorem decode_valtype_vec_at_refines (bytes : Slice Std.U8) :
    ∀ (rem : Nat) (pos end_ nextPos : Std.Usize) (rrem : Std.U32)
      (out res : alloc.vec.Vec RWValType),
      rrem.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_valtype_vec_at bytes pos end_ rrem out =
        ok (some (res, nextPos)) →
      decodeValTypeVecAt (bytesToList bytes.val) pos.val end_.val rem (out.val.map liftWasmV2ValType) =
        some (res.val.map liftWasmV2ValType, nextPos.val)
  | 0, pos, end_, nextPos, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_valtype_vec_at] at h
      have hz : rrem = 0#u32 := UScalar.eq_of_val_eq (by change rrem.val = 0; omega)
      simp only [hz, ↓reduceIte, ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | rem + 1, pos, end_, nextPos, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_valtype_vec_at] at h
      have hnz : rrem ≠ 0#u32 := fun hz => by
        have := congrArg UScalar.val hz; change rrem.val = 0 at this; omega
      simp only [hnz, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩
      cases o1 with
      | none => simp at h
      | some p1 =>
          rcases p1 with ⟨b, np⟩
          rcases ok_bind_elim h with ⟨o2, ho2, h⟩
          cases o2 with
          | none => simp at h
          | some vt =>
              rcases ok_bind_elim h with ⟨out1, hout1, h⟩
              rcases ok_bind_elim h with ⟨r1, hr1, hrec⟩
              have ⟨hread, _, _, _⟩ := read_u8_refines bytes pos end_ np b ho1
              have hvt := decode_valtype_refines b vt ho2
              have ho1v := vec_push_ok hout1
              have hr1v : r1.val = rem := by have := (uscalar_sub_ok hr1).2; change r1.val = rrem.val - 1 at this; omega
              have hih := decode_valtype_vec_at_refines bytes rem np end_ nextPos r1 out1 res hr1v hrec
              rw [decodeValTypeVecAt, hread]; dsimp only; rw [hvt]
              rw [ho1v, List.map_append, List.map_cons, List.map_nil] at hih
              exact hih

private theorem decode_valtype_vec_refines (bytes : Slice Std.U8) (start end_ nextPos : Std.Usize)
    (res : alloc.vec.Vec RWValType)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_valtype_vec bytes start end_ =
      ok (some (res, nextPos))) :
    decodeValTypeVec (bytesToList bytes.val) start.val end_.val =
      some (res.val.map liftWasmV2ValType, nextPos.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_valtype_vec at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  cases o with
  | none => simp at h
  | some p =>
      rcases p with ⟨cnt, pos⟩
      unfold decodeValTypeVec
      rw [decode_leb_u32_refines bytes start end_ pos cnt ho]
      exact decode_valtype_vec_at_refines bytes cnt.val pos end_ nextPos cnt _ res rfl h

private theorem decode_type_section_at_refines (bytes : Slice Std.U8) :
    ∀ (rem : Nat) (pos end_ : Std.Usize) (rrem : Std.U32)
      (out res : alloc.vec.Vec RWFuncType),
      rrem.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_type_section_at bytes pos end_ rrem out =
        ok (some res) →
      decodeTypeSectionAt (bytesToList bytes.val) pos.val end_.val rem (out.val.map liftWasmV2FuncType) =
        some (res.val.map liftWasmV2FuncType)
  | 0, pos, end_, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_type_section_at] at h
      have hz : rrem = 0#u32 := UScalar.eq_of_val_eq (by change rrem.val = 0; omega)
      simp only [hz, ↓reduceIte] at h
      split at h
      · rename_i heq
        simp only [ok.injEq, Option.some.injEq] at h; subst h
        have heqv : pos.val = end_.val := congrArg UScalar.val heq
        simp [decodeTypeSectionAt, heqv]
      · simp at h
  | rem + 1, pos, end_, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_type_section_at] at h
      have hnz : rrem ≠ 0#u32 := fun hz => by
        have := congrArg UScalar.val hz; change rrem.val = 0 at this; omega
      simp only [hnz, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩
      cases o1 with
      | none => simp at h
      | some p1 =>
          rcases p1 with ⟨tag, pos1⟩
          simp only [uncurry_apply_pair] at h
          have ⟨hread, _, _, _⟩ := read_u8_refines bytes pos end_ pos1 tag ho1
          unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_FUNCTYPE at h
          by_cases htag : (tag != 96#u8) = true
          · rw [ite_eq_left htag] at h; simp at h
          rw [ite_eq_right htag] at h
          have htagEq : tag = 96#u8 := UScalar.eq_of_val_eq (uscalar_bne_false htag)
          rcases ok_bind_elim h with ⟨o2, ho2, h⟩
          cases o2 with
          | none => simp at h
          | some p2 =>
              rcases p2 with ⟨params, pos2⟩
              rcases ok_bind_elim h with ⟨o3, ho3, h⟩
              cases o3 with
              | none => simp at h
              | some p3 =>
                  rcases p3 with ⟨results, pos3⟩
                  rcases ok_bind_elim h with ⟨out1, hout1, h⟩
                  rcases ok_bind_elim h with ⟨r1, hr1, hrec⟩
                  have hp := decode_valtype_vec_refines bytes pos1 end_ pos2 params ho2
                  have hr := decode_valtype_vec_refines bytes pos2 end_ pos3 results ho3
                  have ho1v := vec_push_ok hout1
                  have hr1v : r1.val = rem := by have := (uscalar_sub_ok hr1).2; change r1.val = rrem.val - 1 at this; omega
                  have hih := decode_type_section_at_refines bytes rem pos3 end_ r1 out1 res hr1v hrec
                  rw [decodeTypeSectionAt, hread, htagEq]
                  have htagF : (u8ToUInt8 96#u8 != wasmFunctype) = false := rfl
                  simp only [htagF, Bool.false_eq_true, ↓reduceIte, hp, hr]
                  rw [ho1v, List.map_append, List.map_cons, List.map_nil] at hih
                  exact hih

private theorem decode_type_section_refines (bytes : Slice Std.U8) (start end_ : Std.Usize)
    (res : alloc.vec.Vec RWFuncType)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_type_section bytes start end_ =
      ok (some res)) :
    decodeTypeSection (bytesToList bytes.val) start.val end_.val =
      some (res.val.map liftWasmV2FuncType) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_type_section at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  cases o with
  | none => simp at h
  | some p =>
      rcases p with ⟨cnt, pos⟩
      unfold decodeTypeSection
      rw [decode_leb_u32_refines bytes start end_ pos cnt ho]
      exact decode_type_section_at_refines bytes cnt.val pos end_ cnt _ res rfl h

private theorem decode_u32_vec_at_refines (bytes : Slice Std.U8) :
    ∀ (rem : Nat) (pos end_ nextPos : Std.Usize) (rrem : Std.U32)
      (out res : alloc.vec.Vec Std.U32),
      rrem.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_u32_vec_at bytes pos end_ rrem out =
        ok (some (res, nextPos)) →
      decodeU32VecAt (bytesToList bytes.val) pos.val end_.val rem (u32sToUInt32List out.val) =
        some (u32sToUInt32List res.val, nextPos.val)
  | 0, pos, end_, nextPos, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_u32_vec_at] at h
      have hz : rrem = 0#u32 := UScalar.eq_of_val_eq (by change rrem.val = 0; omega)
      simp only [hz, ↓reduceIte, ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | rem + 1, pos, end_, nextPos, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_u32_vec_at] at h
      have hnz : rrem ≠ 0#u32 := fun hz => by
        have := congrArg UScalar.val hz; change rrem.val = 0 at this; omega
      simp only [hnz, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o, ho, h⟩
      cases o with
      | none => simp at h
      | some p =>
          rcases p with ⟨v, np⟩
          rcases ok_bind_elim h with ⟨out1, hout1, h⟩
          rcases ok_bind_elim h with ⟨r1, hr1, hrec⟩
          have ho1v := vec_push_ok hout1
          have hr1v : r1.val = rem := by have := (uscalar_sub_ok hr1).2; change r1.val = rrem.val - 1 at this; omega
          have hih := decode_u32_vec_at_refines bytes rem np end_ nextPos r1 out1 res hr1v hrec
          rw [decodeU32VecAt, decode_leb_u32_refines bytes pos end_ np v ho]
          rw [ho1v] at hih
          simpa [u32sToUInt32List, List.map_append] using hih

private theorem decode_func_section_refines (bytes : Slice Std.U8) (start end_ : Std.Usize)
    (res : alloc.vec.Vec Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_func_section bytes start end_ =
      ok (some res)) :
    decodeFuncSection (bytesToList bytes.val) start.val end_.val =
      some (u32sToUInt32List res.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_func_section at h
  rcases ok_bind_elim h with ⟨o1, ho1, h⟩
  cases o1 with
  | none => simp at h
  | some p1 =>
      rcases p1 with ⟨cnt, pos⟩
      rcases ok_bind_elim h with ⟨o2, ho2, h⟩
      cases o2 with
      | none => simp at h
      | some p2 =>
          rcases p2 with ⟨funcs, endPos⟩
          simp only [uncurry_apply_pair] at h
          split at h
          · rename_i heq
            simp only [ok.injEq, Option.some.injEq] at h; subst h
            have heqv : endPos.val = end_.val := congrArg UScalar.val heq
            unfold decodeFuncSection
            rw [decode_leb_u32_refines bytes start end_ pos cnt ho1]; dsimp only
            have hvec := decode_u32_vec_at_refines bytes cnt.val pos end_ endPos cnt _ funcs rfl ho2
            change decodeU32VecAt (bytesToList bytes.val) pos.val end_.val cnt.val [] =
              some (u32sToUInt32List funcs.val, endPos.val) at hvec
            have hcn : (u32ToUInt32 cnt).toNat = cnt.val := rfl
            rw [hcn, hvec]; simp [heqv]
          · simp at h

private theorem decode_memory_section_at_refines (bytes : Slice Std.U8) :
    ∀ (rem : Nat) (pos end_ : Std.Usize) (rrem : Std.U32)
      (out res : alloc.vec.Vec RWMemLimits),
      rrem.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_memory_section_at bytes pos end_ rrem out =
        ok (some res) →
      decodeMemorySectionAt (bytesToList bytes.val) pos.val end_.val rem (out.val.map liftWasmV2MemLimits) =
        some (res.val.map liftWasmV2MemLimits)
  | 0, pos, end_, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_memory_section_at] at h
      have hz : rrem = 0#u32 := UScalar.eq_of_val_eq (by change rrem.val = 0; omega)
      simp only [hz, ↓reduceIte] at h
      split at h
      · rename_i heq
        simp only [ok.injEq, Option.some.injEq] at h; subst h
        have heqv : pos.val = end_.val := congrArg UScalar.val heq
        simp [decodeMemorySectionAt, heqv]
      · simp at h
  | rem + 1, pos, end_, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_memory_section_at] at h
      have hnz : rrem ≠ 0#u32 := fun hz => by
        have := congrArg UScalar.val hz; change rrem.val = 0 at this; omega
      simp only [hnz, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩
      cases o1 with
      | none => simp at h
      | some p1 =>
          rcases p1 with ⟨tag, pos1⟩
          simp only [uncurry_apply_pair] at h
          have ⟨hread, _, _, _⟩ := read_u8_refines bytes pos end_ pos1 tag ho1
          unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_LIMITS_MIN
            magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_LIMITS_MIN_MAX at h
          rw [decodeMemorySectionAt, hread]
          by_cases h0 : tag = 0#u8
          · subst h0
            simp only [↓reduceIte] at h
            have h0' : (u8ToUInt8 0#u8 == wasmLimitsMin) = true := rfl
            simp only [h0', ↓reduceIte]
            rcases ok_bind_elim h with ⟨o2, ho2, h⟩
            cases o2 with
            | none => simp at h
            | some p2 =>
                rcases p2 with ⟨mn, pos2⟩
                rcases ok_bind_elim h with ⟨out1, hout1, h⟩
                rcases ok_bind_elim h with ⟨r1, hr1, hrec⟩
                have ho1v := vec_push_ok hout1
                have hr1v : r1.val = rem := by have := (uscalar_sub_ok hr1).2; change r1.val = rrem.val - 1 at this; omega
                have hih := decode_memory_section_at_refines bytes rem pos2 end_ r1 out1 res hr1v hrec
                rw [decode_leb_u32_refines bytes pos1 end_ pos2 mn ho2]
                rw [ho1v] at hih
                simpa [liftWasmV2MemLimits, List.map_append] using hih
          · by_cases h1 : tag = 1#u8
            · subst h1
              simp only [h0, ↓reduceIte] at h
              have h0' : (u8ToUInt8 1#u8 == wasmLimitsMin) = false := rfl
              have h1' : (u8ToUInt8 1#u8 == wasmLimitsMinMax) = true := rfl
              simp only [h0', h1', Bool.false_eq_true, ↓reduceIte]
              rcases ok_bind_elim h with ⟨o2, ho2, h⟩
              cases o2 with
              | none => simp at h
              | some p2 =>
                  rcases p2 with ⟨mn, pos2⟩
                  rcases ok_bind_elim h with ⟨o3, ho3, h⟩
                  cases o3 with
                  | none => simp at h
                  | some p3 =>
                      rcases p3 with ⟨mx, pos3⟩
                      simp only [uncurry_apply_pair] at h
                      split at h; · simp at h
                      rename_i hge
                      have hge' : ¬(u32ToUInt32 mx < u32ToUInt32 mn) := fun hc => hge hc
                      rcases ok_bind_elim h with ⟨out1, hout1, h⟩
                      rcases ok_bind_elim h with ⟨r1, hr1, hrec⟩
                      have ho1v := vec_push_ok hout1
                      have hr1v : r1.val = rem := by have := (uscalar_sub_ok hr1).2; change r1.val = rrem.val - 1 at this; omega
                      have hih := decode_memory_section_at_refines bytes rem pos3 end_ r1 out1 res hr1v hrec
                      rw [decode_leb_u32_refines bytes pos1 end_ pos2 mn ho2]; dsimp only
                      rw [decode_leb_u32_refines bytes pos2 end_ pos3 mx ho3]; dsimp only
                      simp only [hge', ↓reduceIte]
                      rw [ho1v] at hih
                      simpa [liftWasmV2MemLimits, List.map_append] using hih
            · simp only [h0, h1, ↓reduceIte, ok.injEq] at h; simp at h

private theorem decode_memory_section_refines (bytes : Slice Std.U8) (start end_ : Std.Usize)
    (res : alloc.vec.Vec RWMemLimits)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_memory_section bytes start end_ =
      ok (some res)) :
    decodeMemorySection (bytesToList bytes.val) start.val end_.val =
      some (res.val.map liftWasmV2MemLimits) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_memory_section at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  cases o with
  | none => simp at h
  | some p =>
      rcases p with ⟨cnt, pos⟩
      unfold decodeMemorySection
      rw [decode_leb_u32_refines bytes start end_ pos cnt ho]
      exact decode_memory_section_at_refines bytes cnt.val pos end_ cnt _ res rfl h

private theorem decode_bytes_at_refines (bytes : Slice Std.U8) :
    ∀ (rem : Nat) (pos end_ nextPos : Std.Usize) (rrem : Std.Usize)
      (out res : alloc.vec.Vec Std.U8),
      rrem.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_bytes_at bytes pos end_ rrem out =
        ok (some (res, nextPos)) →
      decodeBytesAt (bytesToList bytes.val) pos.val end_.val rem (bytesToList out.val) =
        some (bytesToList res.val, nextPos.val)
  | 0, pos, end_, nextPos, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_bytes_at] at h
      have hz : rrem = 0#usize := UScalar.eq_of_val_eq (by change rrem.val = 0; omega)
      simp only [hz, ↓reduceIte, ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | rem + 1, pos, end_, nextPos, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_bytes_at] at h
      have hnz : rrem ≠ 0#usize := fun hz => by
        have := congrArg UScalar.val hz; change rrem.val = 0 at this; omega
      simp only [hnz, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o, ho, h⟩
      cases o with
      | none => simp at h
      | some p =>
          rcases p with ⟨b, np⟩
          simp only [uncurry_apply_pair] at h
          rcases ok_bind_elim h with ⟨out1, hout1, h⟩
          rcases ok_bind_elim h with ⟨r1, hr1, hrec⟩
          have ⟨hread, _, _, _⟩ := read_u8_refines bytes pos end_ np b ho
          have ho1v := vec_push_ok hout1
          have hr1v : r1.val = rem := by have := (uscalar_sub_ok hr1).2; change r1.val = rrem.val - 1 at this; omega
          have hih := decode_bytes_at_refines bytes rem np end_ nextPos r1 out1 res hr1v hrec
          rw [decodeBytesAt, hread]
          rw [ho1v] at hih
          simpa [bytesToList, List.map_append] using hih

private theorem decode_name_refines (bytes : Slice Std.U8) (start end_ nextPos : Std.Usize)
    (res : alloc.vec.Vec Std.U8)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_name bytes start end_ =
      ok (some (res, nextPos))) :
    decodeName (bytesToList bytes.val) start.val end_.val =
      some (bytesToList res.val, nextPos.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_name at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  cases o with
  | none => simp at h
  | some p =>
      rcases p with ⟨len, pos⟩
      simp only [uncurry_apply_pair] at h
      simp only [lift, bind_ok] at h
      by_cases hle : pos > end_
      · rw [ite_eq_left hle] at h; simp at h
      rw [ite_eq_right hle] at h
      rcases ok_bind_elim h with ⟨rem, hrem, h⟩
      by_cases hfit : UScalar.cast .Usize len > rem
      · simp [hfit, ok.injEq] at h
      simp only [hfit, ↓reduceIte] at h
      have hremv : rem.val = end_.val - pos.val := (uscalar_sub_ok hrem).2
      have hlenv : (UScalar.cast .Usize len).val = len.val := u32_cast_usize_val' len
      have hcond : ¬(pos.val > end_.val ∨ (u32ToUInt32 len).toNat > end_.val - pos.val) := by
        intro hc; rcases hc with hc | hc
        · exact hle hc
        · apply hfit; show rem.val < (UScalar.cast .Usize len).val
          rw [hremv, hlenv]; exact hc
      unfold decodeName
      rw [decode_leb_u32_refines bytes start end_ pos len ho]
      have hc1 : ¬(pos.val > end_.val) := hle
      have hc2 : ¬((u32ToUInt32 len).toNat > end_.val - pos.val) := by
        intro hc; apply hfit; show rem.val < (UScalar.cast .Usize len).val
        rw [hremv, hlenv]; exact hc
      dsimp only
      simp only [hc1, hc2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      have hdb := decode_bytes_at_refines bytes len.val pos end_ nextPos (UScalar.cast .Usize len) _ res hlenv h
      have h0 : bytesToList (alloc.vec.Vec.new Std.U8).val = [] := rfl
      rw [h0] at hdb
      simpa [u32ToUInt32_toNat] using hdb

private theorem decode_export_section_at_refines (bytes : Slice Std.U8) :
    ∀ (rem : Nat) (pos end_ : Std.Usize) (rrem : Std.U32)
      (out res : alloc.vec.Vec RWExport),
      rrem.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_export_section_at bytes pos end_ rrem out =
        ok (some res) →
      decodeExportSectionAt (bytesToList bytes.val) pos.val end_.val rem (out.val.map liftWasmV2Export) =
        some (res.val.map liftWasmV2Export)
  | 0, pos, end_, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_export_section_at] at h
      have hz : rrem = 0#u32 := UScalar.eq_of_val_eq (by change rrem.val = 0; omega)
      simp only [hz, ↓reduceIte] at h
      split at h
      · rename_i heq
        simp only [ok.injEq, Option.some.injEq] at h; subst h
        have heqv : pos.val = end_.val := congrArg UScalar.val heq
        simp [decodeExportSectionAt, heqv]
      · simp at h
  | rem + 1, pos, end_, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_export_section_at] at h
      have hnz : rrem ≠ 0#u32 := fun hz => by
        have := congrArg UScalar.val hz; change rrem.val = 0 at this; omega
      simp only [hnz, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩
      cases o1 with
      | none => simp at h
      | some p1 =>
          rcases p1 with ⟨nm, pos1⟩
          rcases ok_bind_elim h with ⟨o2, ho2, h⟩
          cases o2 with
          | none => simp at h
          | some p2 =>
              rcases p2 with ⟨kind, pos2⟩
              rcases ok_bind_elim h with ⟨o3, ho3, h⟩
              cases o3 with
              | none => simp at h
              | some p3 =>
                  rcases p3 with ⟨idx, pos3⟩
                  have ⟨hread, _, _, _⟩ := read_u8_refines bytes pos1 end_ pos2 kind ho2
                  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_EXPORT_FUNC
                    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_EXPORT_MEM at h
                  rw [decodeExportSectionAt,
                      decode_name_refines bytes pos end_ pos1 nm ho1]; dsimp only
                  rw [hread]; dsimp only
                  rw [decode_leb_u32_refines bytes pos2 end_ pos3 idx ho3]; dsimp only
                  by_cases hf : kind = 0#u8
                  · subst hf
                    simp only [↓reduceIte] at h
                    rcases ok_bind_elim h with ⟨out1, hout1, h⟩
                    rcases ok_bind_elim h with ⟨r1, hr1, hrec⟩
                    have ho1v := vec_push_ok hout1
                    have hr1v : r1.val = rem := by have := (uscalar_sub_ok hr1).2; change r1.val = rrem.val - 1 at this; omega
                    have hih := decode_export_section_at_refines bytes rem pos3 end_ r1 out1 res hr1v hrec
                    rw [ho1v] at hih
                    rw [List.map_append] at hih
                    simp only [wasmExportFunc]
                    exact hih
                  · by_cases hm : kind = 2#u8
                    · subst hm
                      simp only [hf, ↓reduceIte] at h
                      rcases ok_bind_elim h with ⟨out1, hout1, h⟩
                      rcases ok_bind_elim h with ⟨r1, hr1, hrec⟩
                      have ho1v := vec_push_ok hout1
                      have hr1v : r1.val = rem := by have := (uscalar_sub_ok hr1).2; change r1.val = rrem.val - 1 at this; omega
                      have hih := decode_export_section_at_refines bytes rem pos3 end_ r1 out1 res hr1v hrec
                      rw [ho1v] at hih
                      rw [List.map_append] at hih
                      have hne : (u8ToUInt8 2#u8 == wasmExportFunc) = false := rfl
                      simp only [hne, wasmExportMem, Bool.false_eq_true, ↓reduceIte]
                      exact hih
                    · simp only [hf, hm, ↓reduceIte] at h; simp at h

private theorem decode_export_section_refines (bytes : Slice Std.U8) (start end_ : Std.Usize)
    (res : alloc.vec.Vec RWExport)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_export_section bytes start end_ =
      ok (some res)) :
    decodeExportSection (bytesToList bytes.val) start.val end_.val =
      some (res.val.map liftWasmV2Export) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_export_section at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  cases o with
  | none => simp at h
  | some p =>
      rcases p with ⟨cnt, pos⟩
      unfold decodeExportSection
      rw [decode_leb_u32_refines bytes start end_ pos cnt ho]
      exact decode_export_section_at_refines bytes cnt.val pos end_ cnt _ res rfl h

private theorem decode_mem_instr_refines (op : Std.U8) (bytes : Slice Std.U8)
    (pos1 end_ nextPos : Std.Usize) (ins : RWInstr)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_mem_instr op bytes pos1 end_ =
      ok (some (ins, nextPos))) :
    decodeMemInstr (u8ToUInt8 op) (bytesToList bytes.val) pos1.val end_.val =
      some (liftWasmV2Instr ins, nextPos.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_mem_instr at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  cases o with
  | none => simp at h
  | some p =>
      rcases p with ⟨m, np⟩
      simp only [uncurry_apply_pair] at h
      unfold decodeMemInstr
      rw [decode_memarg_refines bytes pos1 end_ np m ho]
      split at h
      all_goals first
        | (have ⟨rfl, rfl⟩ := Prod.mk.inj (ok_some_eq h); rfl)
        | (simp at h)

private theorem decode_simple_op_refines (op : Std.U8) (ins : RWInstr)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_simple_op op = ok (some ins)) :
    decodeSimpleOp (u8ToUInt8 op) = some (liftWasmV2Instr ins) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_simple_op at h
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.OP_I32_GE_U
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.OP_I64_GE_U
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.OP_I32_SHR_U at h
  by_cases h1 : op ≤ 79#u8
  · simp only [h1, ↓reduceIte] at h
    split at h <;> simp only [ok.injEq, Option.some.injEq] at h
    all_goals first | (subst h; rfl) | simp at h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : op ≤ 90#u8
    · simp only [h2, ↓reduceIte] at h
      split at h <;> simp only [ok.injEq, Option.some.injEq] at h
      all_goals first | (subst h; rfl) | simp at h
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : op ≤ 118#u8
      · simp only [h3, ↓reduceIte] at h
        split at h <;> simp only [ok.injEq, Option.some.injEq] at h
        all_goals first | (subst h; rfl) | simp at h
      · simp only [h3, ↓reduceIte] at h
        split at h <;> simp only [ok.injEq, Option.some.injEq] at h
        all_goals first | (subst h; rfl) | simp at h

private theorem decode_ctrl_or_var_refines (op : Std.U8) (bytes : Slice Std.U8)
    (pos1 end_ nextPos : Std.Usize) (ins : RWInstr)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_ctrl_or_var op bytes pos1 end_ =
      ok (some (ins, nextPos))) :
    decodeCtrlOrVar (u8ToUInt8 op) (bytesToList bytes.val) pos1.val end_.val =
      some (liftWasmV2Instr ins, nextPos.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_ctrl_or_var at h
  split at h
  · simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  · 
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
    rcases p1 with ⟨btb, p2⟩
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some bt =>
    have ⟨rfl, rfl⟩ := Prod.mk.inj (ok_some_eq h)
    unfold decodeCtrlOrVar
    rw [(read_u8_refines bytes pos1 end_ p2 btb ho1).1]; dsimp only
    rw [decode_blocktype_refines btb bt ho2]; rfl
  · 
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
    rcases p1 with ⟨btb, p2⟩
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some bt =>
    have ⟨rfl, rfl⟩ := Prod.mk.inj (ok_some_eq h)
    unfold decodeCtrlOrVar
    rw [(read_u8_refines bytes pos1 end_ p2 btb ho1).1]; dsimp only
    rw [decode_blocktype_refines btb bt ho2]; rfl
  · 
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
    rcases p1 with ⟨btb, p2⟩
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some bt =>
    have ⟨rfl, rfl⟩ := Prod.mk.inj (ok_some_eq h)
    unfold decodeCtrlOrVar
    rw [(read_u8_refines bytes pos1 end_ p2 btb ho1).1]; dsimp only
    rw [decode_blocktype_refines btb bt ho2]; rfl
  · simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  · simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  · 
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
    rcases p1 with ⟨lbl, p2⟩
    have ⟨rfl, rfl⟩ := Prod.mk.inj (ok_some_eq h)
    unfold decodeCtrlOrVar
    rw [decode_leb_u32_refines bytes pos1 end_ p2 lbl ho1]; rfl
  · 
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
    rcases p1 with ⟨cnt, p2⟩
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2' =>
    rcases p2' with ⟨ls, p3⟩
    rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p3' =>
    rcases p3' with ⟨dfl, pEnd⟩
    have ⟨rfl, rfl⟩ := Prod.mk.inj (ok_some_eq h)
    unfold decodeCtrlOrVar
    rw [decode_leb_u32_refines bytes pos1 end_ p2 cnt ho1]; dsimp only
    have hvec := decode_u32_vec_at_refines bytes cnt.val p2 end_ p3 cnt _ ls rfl ho2
    change decodeU32VecAt (bytesToList bytes.val) p2.val end_.val cnt.val [] =
      some (u32sToUInt32List ls.val, p3.val) at hvec
    have hcn : (u32ToUInt32 cnt).toNat = cnt.val := rfl
    rw [hcn, hvec]; dsimp only
    rw [decode_leb_u32_refines bytes p3 end_ pEnd dfl ho3]; rfl
  · simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  · 
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
    rcases p1 with ⟨fi, p2⟩
    have ⟨rfl, rfl⟩ := Prod.mk.inj (ok_some_eq h)
    unfold decodeCtrlOrVar
    rw [decode_leb_u32_refines bytes pos1 end_ p2 fi ho1]; rfl
  · 
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
    rcases p1 with ⟨li, p2⟩
    have ⟨rfl, rfl⟩ := Prod.mk.inj (ok_some_eq h)
    unfold decodeCtrlOrVar
    rw [decode_leb_u32_refines bytes pos1 end_ p2 li ho1]; rfl
  · 
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
    rcases p1 with ⟨li, p2⟩
    have ⟨rfl, rfl⟩ := Prod.mk.inj (ok_some_eq h)
    unfold decodeCtrlOrVar
    rw [decode_leb_u32_refines bytes pos1 end_ p2 li ho1]; rfl
  · simp at h

private theorem decode_one_instr_refines (bytes : Slice Std.U8) (pos end_ nextPos : Std.Usize) (ins : RWInstr)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_one_instr bytes pos end_ =
      ok (some (ins, nextPos))) :
    decodeOneInstr (bytesToList bytes.val) pos.val end_.val =
      some (liftWasmV2Instr ins, nextPos.val) ∧
    pos.val < nextPos.val ∧ nextPos.val ≤ end_.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_one_instr at h
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.OP_LOCAL_SET
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.OP_I32_LOAD
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.OP_I64_STORE32
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.OP_I32_CONST
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.OP_I64_CONST at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  cases o with
  | none => simp at h
  | some p =>
      rcases p with ⟨op, pos1⟩
      simp only [uncurry_apply_pair] at h
      have ⟨hread, hposLt, hpos1, _⟩ := read_u8_refines bytes pos end_ pos1 op ho
      have hDec : decodeOneInstr (bytesToList bytes.val) pos.val end_.val =
          some (liftWasmV2Instr ins, nextPos.val) := by
        unfold decodeOneInstr; rw [hread]
        by_cases h1 : op ≤ 33#u8
        · have h1' : u8ToUInt8 op ≤ opLocalSet := (u8ToUInt8_le_iff op 33#u8).mpr h1
          simp only [h1, ↓reduceIte, h1'] at h ⊢
          exact decode_ctrl_or_var_refines op bytes pos1 end_ nextPos ins h
        · have h1' : ¬(u8ToUInt8 op ≤ opLocalSet) := fun hc => h1 ((u8ToUInt8_le_iff op 33#u8).mp hc)
          simp only [h1, ↓reduceIte, h1'] at h ⊢
          by_cases h2 : op ≥ 40#u8 ∧ op ≤ 62#u8
          · have h2a : op ≥ 40#u8 := h2.1
            have h2b : op ≤ 62#u8 := h2.2
            have h2' : (u8ToUInt8 op ≥ opI32Load && u8ToUInt8 op ≤ opI64Store32) = true := by
              rw [Bool.and_eq_true]
              exact ⟨decide_eq_true ((u8ToUInt8_le_iff 40#u8 op).mpr h2a),
                     decide_eq_true ((u8ToUInt8_le_iff op 62#u8).mpr h2b)⟩
            simp only [h2a, h2b, ↓reduceIte, h2'] at h ⊢
            exact decode_mem_instr_refines op bytes pos1 end_ nextPos ins h
          · have h2' : (u8ToUInt8 op ≥ opI32Load && u8ToUInt8 op ≤ opI64Store32) = false := by
              rw [Bool.and_eq_false_iff]
              by_cases h2a : op ≥ 40#u8
              · right; rw [decide_eq_false_iff_not]; intro hc
                exact h2 ⟨h2a, (u8ToUInt8_le_iff op 62#u8).mp hc⟩
              · left; rw [decide_eq_false_iff_not]; intro hc
                exact h2a ((u8ToUInt8_le_iff 40#u8 op).mp hc)
            simp only [h2'] at h ⊢
            have hM : ∀ (hR : (if op = 65#u8 then do
                let o1 ← magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_s32 bytes pos1 end_
                match o1 with
                | none => ok none
                | some x => ok (some (magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2Instr.I32Const x.1, x.2))
              else if op = 66#u8 then do
                let o1 ← magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_leb_s64 bytes pos1 end_
                match o1 with
                | none => ok none
                | some x => ok (some (magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2Instr.I64Const x.1, x.2))
              else do
                let o1 ← magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_simple_op op
                match o1 with
                | none => ok none
                | some instr => ok (some (instr, pos1))) = ok (some (ins, nextPos))),
                (if (u8ToUInt8 op == opI32Const) = true then
                  match decodeLebS32 (bytesToList bytes.val) pos1.val end_.val with
                  | none => none | some (v, p) => some (.i32Const v, p)
                else if (u8ToUInt8 op == opI64Const) = true then
                  match decodeLebS64 (bytesToList bytes.val) pos1.val end_.val with
                  | none => none | some (v, p) => some (.i64Const v, p)
                else
                  match decodeSimpleOp (u8ToUInt8 op) with
                  | none => none | some instr => some (instr, pos1.val)) =
                some (liftWasmV2Instr ins, nextPos.val) := by
              intro hR
              by_cases h3 : op = 65#u8
              · subst h3; simp only [↓reduceIte] at hR
                rcases ok_bind_elim hR with ⟨o1, ho1, hR⟩
                cases o1 with | none => simp at hR | some p1 =>
                rcases p1 with ⟨v, np⟩
                simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hR; rcases hR with ⟨rfl, rfl⟩
                rw [decode_leb_s32_refines bytes pos1 end_ np v ho1]; rfl
              · have h3' : (u8ToUInt8 op == opI32Const) = false := by
                  rw [beq_eq_false_iff_ne]; intro he; apply h3; exact u8ToUInt8_inj.mp he
                simp only [h3, ↓reduceIte, h3', Bool.false_eq_true] at hR ⊢
                by_cases h4 : op = 66#u8
                · subst h4; simp only [↓reduceIte] at hR
                  rcases ok_bind_elim hR with ⟨o1, ho1, hR⟩
                  cases o1 with | none => simp at hR | some p1 =>
                  rcases p1 with ⟨v, np⟩
                  simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hR; rcases hR with ⟨rfl, rfl⟩
                  rw [decode_leb_s64_refines bytes pos1 end_ np v ho1]; rfl
                · have h4' : (u8ToUInt8 op == opI64Const) = false := by
                    rw [beq_eq_false_iff_ne]; intro he; apply h4; exact u8ToUInt8_inj.mp he
                  simp only [h4, ↓reduceIte, h4', Bool.false_eq_true] at hR ⊢
                  rcases ok_bind_elim hR with ⟨o1, ho1, hR⟩
                  cases o1 with | none => simp at hR | some i1 =>
                  simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hR; rcases hR with ⟨rfl, rfl⟩
                  rw [decode_simple_op_refines op i1 ho1]
            by_cases h2a : op ≥ 40#u8
            · have h2b : ¬(op ≤ 62#u8) := fun hc => h2 ⟨h2a, hc⟩
              simp only [h2a, h2b, ↓reduceIte] at h
              exact hM h
            · simp only [h2a, ↓reduceIte] at h
              exact hM h
      have ⟨a, b⟩ := decodeOneInstr_pos hDec
      exact ⟨hDec, a, b⟩

private theorem decode_local_groups_at_refines (bytes : Slice Std.U8) :
    ∀ (rem : Nat) (pos end_ nextPos : Std.Usize) (rrem : Std.U32)
      (out res : alloc.vec.Vec RWLocalGroup),
      rrem.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_local_groups_at bytes pos end_ rrem out =
        ok (some (res, nextPos)) →
      decodeLocalGroupsAt (bytesToList bytes.val) pos.val end_.val rem (out.val.map liftWasmV2LocalGroup) =
        some (res.val.map liftWasmV2LocalGroup, nextPos.val)
  | 0, pos, end_, nextPos, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_local_groups_at] at h
      have hz : rrem = 0#u32 := UScalar.eq_of_val_eq (by change rrem.val = 0; omega)
      simp only [hz, ↓reduceIte, ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | rem + 1, pos, end_, nextPos, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_local_groups_at] at h
      have hnz : rrem ≠ 0#u32 := fun hz => by
        have := congrArg UScalar.val hz; change rrem.val = 0 at this; omega
      simp only [hnz, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
      rcases p1 with ⟨cnt, p1'⟩
      rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
      rcases p2 with ⟨tyb, p2'⟩
      rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some ty =>
      rcases ok_bind_elim h with ⟨out1, hout1, h⟩
      rcases ok_bind_elim h with ⟨r1, hr1, hrec⟩
      have ho1v := vec_push_ok hout1
      have hr1v : r1.val = rem := by have := (uscalar_sub_ok hr1).2; change r1.val = rrem.val - 1 at this; omega
      have hih := decode_local_groups_at_refines bytes rem p2' end_ nextPos r1 out1 res hr1v hrec
      rw [decodeLocalGroupsAt,
          decode_leb_u32_refines bytes pos end_ p1' cnt ho1]; dsimp only
      rw [(read_u8_refines bytes p1' end_ p2' tyb ho2).1]; dsimp only
      rw [decode_valtype_refines tyb ty ho3]; dsimp only
      rw [ho1v] at hih
      simpa [liftWasmV2LocalGroup, List.map_append] using hih

private theorem decode_body_instrs_at_refines (bytes : Slice Std.U8) :
    ∀ (k : Nat) (pos end_ nextPos : Std.Usize) (depth : Std.U32)
      (out res : alloc.vec.Vec RWInstr),
      end_.val - pos.val = k →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_body_instrs_at bytes pos end_ depth out =
        ok (some (res, nextPos)) →
      decodeBodyInstrsAt (bytesToList bytes.val) pos.val end_.val (u32ToUInt32 depth)
        (out.val.map liftWasmV2Instr) = some (res.val.map liftWasmV2Instr, nextPos.val)
  | k, pos, end_, nextPos, depth, out, res, hk, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_body_instrs_at] at h
      by_cases hd0 : depth = 0#u32
      · subst hd0
        simp only [↓reduceIte, ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [decodeBodyInstrsAt_unfold]; rfl
      · have hd0' : (u32ToUInt32 depth == 0) = false := by
          rw [beq_eq_false_iff_ne]; intro he; apply hd0
          exact UScalar.eq_of_val_eq (by have := congrArg UInt32.toNat he; simpa [u32ToUInt32_toNat] using this)
        simp only [hd0, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨o, ho, h⟩
        cases o with
        | none => simp at h
        | some p =>
            rcases p with ⟨instr, np⟩
            have ⟨hdec, hlt, hle⟩ := decode_one_instr_refines bytes pos end_ np instr ho
            have hk' : end_.val - np.val < k := by omega
            have hrec_plain : ∀ (i' : RWInstr),
                (do
                  let out1 ← alloc.vec.Vec.push out i'
                  magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_body_instrs_at bytes np end_ depth out1) =
                ok (some (res, nextPos)) →
                decodeBodyInstrsAt (bytesToList bytes.val) np.val end_.val (u32ToUInt32 depth)
                  (out.val.map liftWasmV2Instr ++ [liftWasmV2Instr i']) =
                some (res.val.map liftWasmV2Instr, nextPos.val) := by
              intro i' hR
              rcases ok_bind_elim hR with ⟨out1, hout1, hrec⟩
              have ho1v := vec_push_ok hout1
              have hih := decode_body_instrs_at_refines bytes (end_.val - np.val) np end_ nextPos depth out1 res rfl hrec
              rw [ho1v] at hih
              simpa [List.map_append] using hih
            have hrec_open : ∀ (i' : RWInstr),
                (if depth = core.num.U32.MAX then ok none else do
                  let nd ← depth + 1#u32
                  let out1 ← alloc.vec.Vec.push out i'
                  magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_body_instrs_at bytes np end_ nd out1) =
                ok (some (res, nextPos)) →
                (match (if u32ToUInt32 depth == 0xFFFFFFFF then none else some (u32ToUInt32 depth + 1)) with
                 | none => none
                 | some nd => decodeBodyInstrsAt (bytesToList bytes.val) np.val end_.val nd
                     (out.val.map liftWasmV2Instr ++ [liftWasmV2Instr i'])) =
                some (res.val.map liftWasmV2Instr, nextPos.val) := by
              intro i' hR
              split at hR; · simp at hR
              rename_i hneMax
              have hneMax' : (u32ToUInt32 depth == 0xFFFFFFFF) = false := by
                rw [beq_eq_false_iff_ne]; intro he; apply hneMax
                exact UScalar.eq_of_val_eq (by
                  have := congrArg UInt32.toNat he
                  change depth.val = 4294967295 at this; exact this)
              simp only [hneMax', Bool.false_eq_true, ↓reduceIte]
              rcases ok_bind_elim hR with ⟨nd, hnd, hR⟩
              rcases ok_bind_elim hR with ⟨out1, hout1, hrec⟩
              have ho1v := vec_push_ok hout1
              have hndEq : u32ToUInt32 nd = u32ToUInt32 depth + 1 := u32ToUInt32_add_ok hnd
              have hih := decode_body_instrs_at_refines bytes (end_.val - np.val) np end_ nextPos nd out1 res rfl hrec
              rw [hndEq, ho1v] at hih
              simpa [List.map_append] using hih
            rw [decodeBodyInstrsAt_unfold]
            simp only [hd0', Bool.false_eq_true, ↓reduceIte]
            split
            · rename_i hnone; rw [hdec] at hnone; cases hnone
            · rename_i ins2 np2 hsome
              rw [hdec] at hsome; cases hsome
              cases instr with
              | Block bt => exact hrec_open _ h
              | Loop bt => exact hrec_open _ h
              | If bt => exact hrec_open _ h
              | Else =>
                dsimp only [liftWasmV2Instr] at h ⊢
                by_cases hlt2 : depth < 2#u32
                · simp [hlt2] at h
                · simp only [hlt2, ↓reduceIte] at h
                  have hge2' : ¬((u32ToUInt32 depth).toNat < 2) := fun hc => hlt2 hc
                  simp only [hge2', ↓reduceIte]
                  exact hrec_plain _ h
              | End =>
                dsimp only [liftWasmV2Instr] at h ⊢
                rcases ok_bind_elim h with ⟨nd, hnd, h⟩
                rcases ok_bind_elim h with ⟨out1, hout1, hrec⟩
                have ho1v := vec_push_ok hout1
                have hndEq : u32ToUInt32 nd = u32ToUInt32 depth - 1 := u32ToUInt32_sub_ok hnd
                have hih := decode_body_instrs_at_refines bytes (end_.val - np.val) np end_ nextPos nd out1 res rfl hrec
                rw [hndEq, ho1v] at hih
                simpa [liftWasmV2Instr, List.map_append] using hih
              | _ => exact hrec_plain _ h

private theorem decode_code_body_refines (bytes : Slice Std.U8) (start end_ : Std.Usize) (cb : RWCodeBody)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_code_body bytes start end_ =
      ok (some cb)) :
    decodeCodeBody (bytesToList bytes.val) start.val end_.val = some (liftWasmV2CodeBody cb) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_code_body at h
  rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
  rcases p1 with ⟨gc, pos1⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
  rcases p2 with ⟨lgs, pos2⟩; simp only [uncurry_apply_pair] at h
  rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p3 =>
  rcases p3 with ⟨body, pos3⟩
  simp only [uncurry_apply_pair] at h
  split at h
  · rename_i heq
    have hcb := ok_some_eq h; subst hcb
    have heqv : pos3.val = end_.val := congrArg UScalar.val heq
    unfold decodeCodeBody
    rw [decode_leb_u32_refines bytes start end_ pos1 gc ho1]; dsimp only
    have hlg := decode_local_groups_at_refines bytes gc.val pos1 end_ pos2 gc _ lgs rfl ho2
    have hlg0 : (alloc.vec.Vec.new magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2LocalGroup).val.map liftWasmV2LocalGroup = [] := rfl
    rw [hlg0] at hlg
    rw [show (u32ToUInt32 gc).toNat = gc.val from rfl, hlg]; dsimp only
    have hbi := decode_body_instrs_at_refines bytes (end_.val - pos2.val) pos2 end_ pos3 1#u32 _ body rfl ho3
    have h0 : (alloc.vec.Vec.new RWInstr).val.map liftWasmV2Instr = [] := rfl
    rw [h0] at hbi
    have h1 : u32ToUInt32 1#u32 = 1 := rfl
    rw [h1] at hbi
    rw [hbi]; simp [heqv, liftWasmV2CodeBody]
  · simp at h

private theorem decode_code_section_at_refines (bytes : Slice Std.U8) :
    ∀ (rem : Nat) (pos end_ : Std.Usize) (rrem : Std.U32)
      (out res : alloc.vec.Vec RWCodeBody),
      rrem.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_code_section_at bytes pos end_ rrem out =
        ok (some res) →
      decodeCodeSectionAt (bytesToList bytes.val) pos.val end_.val rem (out.val.map liftWasmV2CodeBody) =
        some (res.val.map liftWasmV2CodeBody)
  | 0, pos, end_, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_code_section_at] at h
      have hz : rrem = 0#u32 := UScalar.eq_of_val_eq (by change rrem.val = 0; omega)
      simp only [hz, ↓reduceIte] at h
      split at h
      · rename_i heq
        simp only [ok.injEq, Option.some.injEq] at h; subst h
        have heqv : pos.val = end_.val := congrArg UScalar.val heq
        simp [decodeCodeSectionAt, heqv]
      · simp at h
  | rem + 1, pos, end_, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_code_section_at] at h
      have hnz : rrem ≠ 0#u32 := fun hz => by
        have := congrArg UScalar.val hz; change rrem.val = 0 at this; omega
      simp only [hnz, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
      rcases p1 with ⟨bsz, bstart⟩
      simp only [uncurry_apply_pair] at h
      simp only [lift, bind_ok] at h
      split at h; · simp at h
      rename_i hle
      rcases ok_bind_elim h with ⟨remB, hremB, h⟩
      split at h; · simp at h
      rename_i hfit
      rcases ok_bind_elim h with ⟨bend, hbend, h⟩
      rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some cb =>
      rcases ok_bind_elim h with ⟨out1, hout1, h⟩
      rcases ok_bind_elim h with ⟨r1, hr1, hrec⟩
      have hremBv : remB.val = end_.val - bstart.val := (uscalar_sub_ok hremB).2
      have hbszv : (UScalar.cast .Usize bsz).val = bsz.val := u32_cast_usize_val' bsz
      have hbendv : bend.val = bstart.val + bsz.val := by
        have := uscalar_add_ok hbend; rw [hbszv] at this; exact this
      have hc1 : ¬(bstart.val > end_.val) := hle
      have hc2 : ¬((u32ToUInt32 bsz).toNat > end_.val - bstart.val) := by
        intro hc; apply hfit; show remB.val < (UScalar.cast .Usize bsz).val
        rw [hremBv, hbszv]; exact hc
      have ho1v := vec_push_ok hout1
      have hr1v : r1.val = rem := by have := (uscalar_sub_ok hr1).2; change r1.val = rrem.val - 1 at this; omega
      have hih := decode_code_section_at_refines bytes rem bend end_ r1 out1 res hr1v hrec
      rw [decodeCodeSectionAt, decode_leb_u32_refines bytes pos end_ bstart bsz ho1]; dsimp only
      simp only [hc1, hc2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      have hcb := decode_code_body_refines bytes bstart bend cb ho2
      rw [show (u32ToUInt32 bsz).toNat = bsz.val from rfl]
      rw [hbendv] at hcb hih
      rw [hcb]; dsimp only
      rw [ho1v] at hih
      simpa [List.map_append] using hih

private theorem decode_code_section_refines (bytes : Slice Std.U8) (start end_ : Std.Usize)
    (res : alloc.vec.Vec RWCodeBody)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_code_section bytes start end_ =
      ok (some res)) :
    decodeCodeSection (bytesToList bytes.val) start.val end_.val =
      some (res.val.map liftWasmV2CodeBody) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_code_section at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨cnt, pos⟩
  unfold decodeCodeSection
  rw [decode_leb_u32_refines bytes start end_ pos cnt ho]
  exact decode_code_section_at_refines bytes cnt.val pos end_ cnt _ res rfl h

private theorem apply_one_section_refines (bytes : Slice Std.U8) (secId : Std.U8)
    (secStart secEnd : Std.Usize) (acc nextAcc : RWSecAcc)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.apply_one_section bytes secId secStart secEnd acc =
      ok (some nextAcc)) :
    applyOneSection (bytesToList bytes.val) (u8ToUInt8 secId) secStart.val secEnd.val
      (liftWasmV2SectionAcc acc) = some (liftWasmV2SectionAcc nextAcc) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.apply_one_section at h
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_SECTION_TYPE
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_SECTION_FUNCTION
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_SECTION_MEMORY
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_SECTION_EXPORT
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_SECTION_CODE at h
  split at h; · simp at h
  rename_i hgt
  have hgt' : ¬(u8ToUInt8 secId ≤ (liftWasmV2SectionAcc acc).prevSec) :=
    fun hc => hgt ((u8ToUInt8_le_iff secId acc.prev_sec).mp hc)
  unfold applyOneSection
  simp only [hgt', ↓reduceIte]
  by_cases hT : secId = 1#u8
  · subst hT; simp only [↓reduceIte] at h
    split at h; · simp at h
    rename_i hseen
    rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some v =>
    simp only [ok.injEq, Option.some.injEq] at h; subst h
    simp [wasmSectionType, hseen, decode_type_section_refines bytes secStart secEnd v ho, liftWasmV2SectionAcc, show u8ToUInt8 1#u8 = 1 from rfl]
  · by_cases hF : secId = 3#u8
    · subst hF; simp only [hT, ↓reduceIte] at h
      split at h; · simp at h
      rename_i hseen
      rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some v =>
      simp only [ok.injEq, Option.some.injEq] at h; subst h
      simp [wasmSectionType, wasmSectionFunction, hseen, decode_func_section_refines bytes secStart secEnd v ho, liftWasmV2SectionAcc, show u8ToUInt8 3#u8 = 3 from rfl]
    · by_cases hM : secId = 5#u8
      · subst hM; simp only [hT, hF, ↓reduceIte] at h
        split at h; · simp at h
        rename_i hseen
        rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some v =>
        simp only [ok.injEq, Option.some.injEq] at h; subst h
        simp [wasmSectionType, wasmSectionFunction, wasmSectionMemory, hseen, decode_memory_section_refines bytes secStart secEnd v ho, liftWasmV2SectionAcc, show u8ToUInt8 5#u8 = 5 from rfl]
      · by_cases hE : secId = 7#u8
        · subst hE; simp only [hT, hF, hM, ↓reduceIte] at h
          split at h; · simp at h
          rename_i hseen
          rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some v =>
          simp only [ok.injEq, Option.some.injEq] at h; subst h
          simp [wasmSectionType, wasmSectionFunction, wasmSectionMemory, wasmSectionExport, hseen,
            decode_export_section_refines bytes secStart secEnd v ho, liftWasmV2SectionAcc, show u8ToUInt8 7#u8 = 7 from rfl]
        · by_cases hC : secId = 10#u8
          · subst hC; simp only [hT, hF, hM, hE, ↓reduceIte] at h
            split at h; · simp at h
            rename_i hseen
            rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some v =>
            simp only [ok.injEq, Option.some.injEq] at h; subst h
            simp [wasmSectionType, wasmSectionFunction, wasmSectionMemory, wasmSectionExport, wasmSectionCode, hseen,
              decode_code_section_refines bytes secStart secEnd v ho, liftWasmV2SectionAcc, show u8ToUInt8 10#u8 = 10 from rfl]
          · simp only [hT, hF, hM, hE, hC, ↓reduceIte, ok.injEq] at h; simp at h

private theorem decode_sections_at_refines (bytes : Slice Std.U8) :
    ∀ (k : Nat) (pos total : Std.Usize) (acc : RWSecAcc) (wm : RWModule),
      total.val - pos.val = k →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_sections_at bytes pos total acc =
        ok (some wm) →
      decodeSectionsAt (bytesToList bytes.val) pos.val total.val (liftWasmV2SectionAcc acc) =
        some (liftWasmV2Module wm)
  | k, pos, total, acc, wm, hk, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_sections_at] at h
      by_cases hge : pos ≥ total
      · simp only [hge, ↓reduceIte] at h
        rw [decodeSectionsAt_unfold]; simp only [show pos.val ≥ total.val from hge, ↓reduceIte]
        cases hT : acc.seen_type <;> cases hF : acc.seen_func <;>
          cases hE : acc.seen_export <;> cases hC : acc.seen_code <;>
          simp only [hT, hF, hE, hC, Bool.false_eq_true, ↓reduceIte] at h
        all_goals simp at h
        subst h; simp [liftWasmV2SectionAcc, liftWasmV2Module, hT, hF, hE, hC]
      · simp only [hge, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
        rcases p1 with ⟨secId, pos1⟩
        rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
        rcases p2 with ⟨secSize, secStart⟩
        simp only [uncurry_apply_pair] at h
        simp only [lift, bind_ok] at h
        split at h; · simp at h
        rename_i hle
        rcases ok_bind_elim h with ⟨rem, hrem, h⟩
        split at h; · simp at h
        rename_i hfit
        rcases ok_bind_elim h with ⟨secEnd, hsecEnd, h⟩
        rcases ok_bind_elim h with ⟨o3, ho3, hrec⟩; cases o3 with | none => simp at hrec | some nextAcc =>
        have ⟨hread, hposLt, _, _⟩ := read_u8_refines bytes pos total pos1 secId ho1
        have hleb := decode_leb_u32_refines bytes pos1 total secStart secSize ho2
        have ⟨hlebPos, _⟩ := decodeLebU32_pos hleb
        have hremv : rem.val = total.val - secStart.val := (uscalar_sub_ok hrem).2
        have hszv : (UScalar.cast .Usize secSize).val = secSize.val := u32_cast_usize_val' secSize
        have hsecEndv : secEnd.val = secStart.val + secSize.val := by
          have := uscalar_add_ok hsecEnd; rw [hszv] at this; exact this
        have hc1 : ¬(secStart.val > total.val) := hle
        have hc2 : ¬((u32ToUInt32 secSize).toNat > total.val - secStart.val) := by
          intro hc; apply hfit; show rem.val < (UScalar.cast .Usize secSize).val
          rw [hremv, hszv]; exact hc
        have hih := decode_sections_at_refines bytes (total.val - secEnd.val) secEnd total nextAcc wm rfl hrec
        rw [decodeSectionsAt_unfold]
        simp only [show ¬(pos.val ≥ total.val) from hge, ↓reduceIte]
        split
        · rename_i h1; rw [hread] at h1; cases h1
        · rename_i sid p1 h1; rw [hread] at h1; cases h1
          split
          · rename_i h2; rw [hleb] at h2; cases h2
          · rename_i ssz ss h2; rw [hleb] at h2; cases h2
            have hcondF : (decide (secStart.val > total.val) || decide ((u32ToUInt32 secSize).toNat > total.val - secStart.val)) = false := by
              simp [hc1, hc2]
            simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
            have happ := apply_one_section_refines bytes secId secStart secEnd acc nextAcc ho3
            have hsecEndv' : secEnd.val = secStart.val + (u32ToUInt32 secSize).toNat := by
              simpa [u32ToUInt32_toNat] using hsecEndv
            rw [hsecEndv'] at happ hih
            rw [happ]; exact hih

private theorem decode_u32_vec_at_len (bytes : Slice Std.U8) :
    ∀ (rem : Nat) (pos end_ nextPos : Std.Usize) (rrem : Std.U32)
      (out res : alloc.vec.Vec Std.U32),
      rrem.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_u32_vec_at bytes pos end_ rrem out =
        ok (some (res, nextPos)) →
      res.val.length = out.val.length + rem
  | 0, pos, end_, nextPos, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_u32_vec_at] at h
      have hz : rrem = 0#u32 := UScalar.eq_of_val_eq (by change rrem.val = 0; omega)
      simp only [hz, ↓reduceIte, ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; simp
  | rem + 1, pos, end_, nextPos, rrem, out, res, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_u32_vec_at] at h
      have hnz : rrem ≠ 0#u32 := fun hz => by
        have := congrArg UScalar.val hz; change rrem.val = 0 at this; omega
      simp only [hnz, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o, _, h⟩; cases o with | none => simp at h | some p =>
      rcases p with ⟨_, np⟩
      rcases ok_bind_elim h with ⟨out1, hout1, h⟩
      rcases ok_bind_elim h with ⟨r1, hr1, hrec⟩
      have ho1v := vec_push_ok hout1
      have hr1v : r1.val = rem := by have := (uscalar_sub_ok hr1).2; change r1.val = rrem.val - 1 at this; omega
      have hih := decode_u32_vec_at_len bytes rem np end_ nextPos r1 out1 res hr1v hrec
      rw [ho1v, List.length_append, List.length_singleton] at hih; omega

private theorem decode_func_section_bound (bytes : Slice Std.U8) (start end_ : Std.Usize)
    (res : alloc.vec.Vec Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_func_section bytes start end_ =
      ok (some res)) :
    res.val.length < 4294967296 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_func_section at h
  rcases ok_bind_elim h with ⟨o1, _, h⟩; cases o1 with | none => simp at h | some p1 =>
  rcases p1 with ⟨cnt, pos⟩
  rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
  rcases p2 with ⟨funcs, endPos⟩
  simp only [uncurry_apply_pair] at h
  split at h
  · simp only [ok.injEq, Option.some.injEq] at h; subst h
    have hlen := decode_u32_vec_at_len bytes cnt.val pos end_ endPos cnt _ funcs rfl ho2
    have h0 : (alloc.vec.Vec.new Std.U32).val.length = 0 := rfl
    have hc : cnt.val < 4294967296 := cnt.hBounds
    omega
  · simp at h

private theorem apply_one_section_funcs_bound (bytes : Slice Std.U8) (secId : Std.U8)
    (secStart secEnd : Std.Usize) (acc nextAcc : RWSecAcc)
    (hAcc : acc.funcs.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.apply_one_section bytes secId secStart secEnd acc =
      ok (some nextAcc)) :
    nextAcc.funcs.val.length < 4294967296 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.apply_one_section at h
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_SECTION_TYPE
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_SECTION_FUNCTION
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_SECTION_MEMORY
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_SECTION_EXPORT
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_SECTION_CODE at h
  split at h; · simp at h
  by_cases hT : secId = 1#u8
  · subst hT; simp only [↓reduceIte] at h
    split at h; · simp at h
    rcases ok_bind_elim h with ⟨o, _, h⟩; cases o with | none => simp at h | some v =>
    simp only [ok.injEq, Option.some.injEq] at h; subst h; exact hAcc
  · by_cases hF : secId = 3#u8
    · subst hF; simp only [hT, ↓reduceIte] at h
      split at h; · simp at h
      rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some v =>
      simp only [ok.injEq, Option.some.injEq] at h; subst h
      exact decode_func_section_bound bytes secStart secEnd v ho
    · by_cases hM : secId = 5#u8
      · subst hM; simp only [hT, hF, ↓reduceIte] at h
        split at h; · simp at h
        rcases ok_bind_elim h with ⟨o, _, h⟩; cases o with | none => simp at h | some v =>
        simp only [ok.injEq, Option.some.injEq] at h; subst h; exact hAcc
      · by_cases hE : secId = 7#u8
        · subst hE; simp only [hT, hF, hM, ↓reduceIte] at h
          split at h; · simp at h
          rcases ok_bind_elim h with ⟨o, _, h⟩; cases o with | none => simp at h | some v =>
          simp only [ok.injEq, Option.some.injEq] at h; subst h; exact hAcc
        · by_cases hC : secId = 10#u8
          · subst hC; simp only [hT, hF, hM, hE, ↓reduceIte] at h
            split at h; · simp at h
            rcases ok_bind_elim h with ⟨o, _, h⟩; cases o with | none => simp at h | some v =>
            simp only [ok.injEq, Option.some.injEq] at h; subst h; exact hAcc
          · simp only [hT, hF, hM, hE, hC, ↓reduceIte, ok.injEq] at h; simp at h

private theorem decode_sections_at_funcs_bound (bytes : Slice Std.U8) :
    ∀ (k : Nat) (pos total : Std.Usize) (acc : RWSecAcc) (wm : RWModule),
      total.val - pos.val = k →
      acc.funcs.val.length < 4294967296 →
      magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_sections_at bytes pos total acc =
        ok (some wm) →
      wm.funcs.val.length < 4294967296
  | k, pos, total, acc, wm, hk, hAcc, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_sections_at] at h
      by_cases hge : pos ≥ total
      · simp only [hge, ↓reduceIte] at h
        cases hT : acc.seen_type <;> cases hF : acc.seen_func <;>
          cases hE : acc.seen_export <;> cases hC : acc.seen_code <;>
          simp only [hT, hF, hE, hC, Bool.false_eq_true, ↓reduceIte] at h
        all_goals simp at h
        subst h; exact hAcc
      · simp only [hge, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
        rcases p1 with ⟨secId, pos1⟩
        rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
        rcases p2 with ⟨secSize, secStart⟩
        simp only [uncurry_apply_pair] at h
        simp only [lift, bind_ok] at h
        split at h; · simp at h
        rcases ok_bind_elim h with ⟨_, _, h⟩
        split at h; · simp at h
        rcases ok_bind_elim h with ⟨secEnd, hsecEnd, h⟩
        rcases ok_bind_elim h with ⟨o3, ho3, hrec⟩; cases o3 with | none => simp at hrec | some nextAcc =>
        have ⟨_, hposLt, _, _⟩ := read_u8_refines bytes pos total pos1 secId ho1
        have hleb := decode_leb_u32_refines bytes pos1 total secStart secSize ho2
        have ⟨hlebPos, _⟩ := decodeLebU32_pos hleb
        have hszv : (UScalar.cast .Usize secSize).val = secSize.val := u32_cast_usize_val' secSize
        have hsecEndv : secEnd.val = secStart.val + secSize.val := by
          have := uscalar_add_ok hsecEnd; rw [hszv] at this; exact this
        have hNext := apply_one_section_funcs_bound bytes secId secStart secEnd acc nextAcc hAcc ho3
        exact decode_sections_at_funcs_bound bytes (total.val - secEnd.val) secEnd total nextAcc wm rfl hNext hrec
termination_by k _ _ _ _ _ _ => k

/-- Every module accepted by Rust `decode_wasm_v2_module` has `< 2^32` functions (bounded by the
    LEB128 `u32` function-section count). -/
theorem decode_wasm_v2_module_funcs_bound (bytes : Slice Std.U8) (wm : RWModule)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_wasm_v2_module bytes = ok (some wm)) :
    wm.funcs.val.length < 4294967296 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_wasm_v2_module at h
  by_cases hlen : Slice.len bytes < 8#usize
  · simp [hlen] at h
  simp only [hlen, ↓reduceIte] at h
  rcases ok_bind_elim h with ⟨_, _, h⟩; split at h; · simp at h
  rcases ok_bind_elim h with ⟨_, _, h⟩; split at h; · simp at h
  rcases ok_bind_elim h with ⟨_, _, h⟩; split at h; · simp at h
  rcases ok_bind_elim h with ⟨_, _, h⟩; split at h; · simp at h
  rcases ok_bind_elim h with ⟨_, _, h⟩; split at h; · simp at h
  rcases ok_bind_elim h with ⟨_, _, h⟩; split at h; · simp at h
  rcases ok_bind_elim h with ⟨_, _, h⟩; split at h; · simp at h
  rcases ok_bind_elim h with ⟨_, _, h⟩; split at h; · simp at h
  exact decode_sections_at_funcs_bound bytes (bytes.val.length - 8) 8#usize (Slice.len bytes) _ wm rfl (by decide) h

/-- Unconditional Aeneas refinement of `magnetite_v2_validator::wasm_bin::decode_wasm_v2_module`. -/
theorem decode_wasm_v2_module_refines (bytes : Slice Std.U8) (wm : RWModule)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_wasm_v2_module bytes = ok (some wm)) :
    decodeWasmV2Module (bytesToList bytes.val) = some (liftWasmV2Module wm) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.decode_wasm_v2_module at h
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_MAGIC_0
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_MAGIC_1
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_MAGIC_2
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_MAGIC_3
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_VERSION_0
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_VERSION_1
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_VERSION_2
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WASM_VERSION_3 at h
  by_cases hlen : Slice.len bytes < 8#usize
  · simp [hlen] at h
  simp only [hlen, ↓reduceIte] at h
  have hlen' : ¬((bytesToList bytes.val).length < 8) := by
    simp only [bytesToList, List.length_map]; exact hlen
  rcases ok_bind_elim h with ⟨b0, hb0, h⟩; split at h; · simp at h
  rename_i h0; have hb0Eq := uscalar_bne_false h0
  rcases ok_bind_elim h with ⟨b1, hb1, h⟩; split at h; · simp at h
  rename_i h1; have hb1Eq := uscalar_bne_false h1
  rcases ok_bind_elim h with ⟨b2, hb2, h⟩; split at h; · simp at h
  rename_i h2; have hb2Eq := uscalar_bne_false h2
  rcases ok_bind_elim h with ⟨b3, hb3, h⟩; split at h; · simp at h
  rename_i h3; have hb3Eq := uscalar_bne_false h3
  rcases ok_bind_elim h with ⟨b4, hb4, h⟩; split at h; · simp at h
  rename_i h4; have hb4Eq := uscalar_bne_false h4
  rcases ok_bind_elim h with ⟨b5, hb5, h⟩; split at h; · simp at h
  rename_i h5; have hb5Eq := uscalar_bne_false h5
  rcases ok_bind_elim h with ⟨b6, hb6, h⟩; split at h; · simp at h
  rename_i h6; have hb6Eq := uscalar_bne_false h6
  rcases ok_bind_elim h with ⟨b7, hb7, h⟩; split at h; · simp at h
  rename_i h7; have hb7Eq := uscalar_bne_false h7
  unfold decodeWasmV2Module
  have g0 := slice_index_u8_eq hb0
  have g1 := slice_index_u8_eq hb1
  have g2 := slice_index_u8_eq hb2
  have g3 := slice_index_u8_eq hb3
  have g4 := slice_index_u8_eq hb4
  have g5 := slice_index_u8_eq hb5
  have g6 := slice_index_u8_eq hb6
  have g7 := slice_index_u8_eq hb7
  have e0 : u8ToUInt8 b0 = wasmMagic0 := u8ToUInt8_inj.mpr (UScalar.eq_of_val_eq hb0Eq)
  have e1 : u8ToUInt8 b1 = wasmMagic1 := u8ToUInt8_inj.mpr (UScalar.eq_of_val_eq hb1Eq)
  have e2 : u8ToUInt8 b2 = wasmMagic2 := u8ToUInt8_inj.mpr (UScalar.eq_of_val_eq hb2Eq)
  have e3 : u8ToUInt8 b3 = wasmMagic3 := u8ToUInt8_inj.mpr (UScalar.eq_of_val_eq hb3Eq)
  have e4 : u8ToUInt8 b4 = wasmVersion0 := u8ToUInt8_inj.mpr (UScalar.eq_of_val_eq hb4Eq)
  have e5 : u8ToUInt8 b5 = wasmVersion1 := u8ToUInt8_inj.mpr (UScalar.eq_of_val_eq hb5Eq)
  have e6 : u8ToUInt8 b6 = wasmVersion2 := u8ToUInt8_inj.mpr (UScalar.eq_of_val_eq hb6Eq)
  have e7 : u8ToUInt8 b7 = wasmVersion3 := u8ToUInt8_inj.mpr (UScalar.eq_of_val_eq hb7Eq)
  have hsec := decode_sections_at_refines bytes (bytes.val.length - 8) 8#usize (Slice.len bytes) _ wm rfl h
  have hT0 : (alloc.vec.Vec.new RWFuncType).val.map liftWasmV2FuncType = [] := rfl
  have hF0 : u32sToUInt32List (alloc.vec.Vec.new Std.U32).val = [] := rfl
  have hM0 : (alloc.vec.Vec.new RWMemLimits).val.map liftWasmV2MemLimits = [] := rfl
  have hE0 : (alloc.vec.Vec.new RWExport).val.map liftWasmV2Export = [] := rfl
  have hC0 : (alloc.vec.Vec.new RWCodeBody).val.map liftWasmV2CodeBody = [] := rfl
  simp only [liftWasmV2SectionAcc, slice_len_val, bytesToList, hT0, hF0, hM0, hE0, hC0,
    show u8ToUInt8 0#u8 = 0 from rfl, show (8#usize).val = 8 from rfl] at hsec
  have hlen'' : ¬(bytes.val.length < 8) := by simpa [bytesToList] using hlen'
  simp only [bytesToList, List.length_map, hlen'', ↓reduceIte]
  rw [show (List.map u8ToUInt8 bytes.val)[0]? = some (u8ToUInt8 b0) by simpa [bytesToList] using g0,
      show (List.map u8ToUInt8 bytes.val)[1]? = some (u8ToUInt8 b1) by simpa [bytesToList] using g1,
      show (List.map u8ToUInt8 bytes.val)[2]? = some (u8ToUInt8 b2) by simpa [bytesToList] using g2,
      show (List.map u8ToUInt8 bytes.val)[3]? = some (u8ToUInt8 b3) by simpa [bytesToList] using g3,
      show (List.map u8ToUInt8 bytes.val)[4]? = some (u8ToUInt8 b4) by simpa [bytesToList] using g4,
      show (List.map u8ToUInt8 bytes.val)[5]? = some (u8ToUInt8 b5) by simpa [bytesToList] using g5,
      show (List.map u8ToUInt8 bytes.val)[6]? = some (u8ToUInt8 b6) by simpa [bytesToList] using g6,
      show (List.map u8ToUInt8 bytes.val)[7]? = some (u8ToUInt8 b7) by simpa [bytesToList] using g7,
      e0, e1, e2, e3, e4, e5, e6, e7]
  simp only [wasmMagic0, wasmMagic1, wasmMagic2, wasmMagic3, wasmVersion0, wasmVersion1, wasmVersion2, wasmVersion3,
    bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact by convert hsec using 2

/-! ## 4. `wasm_val` Validator Refinement -/

private theorem wasm_val_type_refines (ty : magnetite_ir_v2.IntTy) :
    magnetite_ir_v2.magnetite_v2_validator.wasm_val.wasm_val_type ty =
      ok (match wasmValType (liftIntTy ty) with | .i32 => .I32 | .i64 => .I64) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.wasm_val_type
  cases ty <;> simp [magnetite_ir_v2.IntTy.is_64, liftIntTy, wasmValType, IntTy.is64]

private theorem wasm_val_type_lift (ty : magnetite_ir_v2.IntTy) (vt : RWValType)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.wasm_val_type ty = ok vt) :
    liftWasmV2ValType vt = wasmValType (liftIntTy ty) := by
  rw [wasm_val_type_refines] at h
  simp only [ok.injEq] at h; subst h
  cases ty <;> rfl

private def rwvtTag : RWValType → Int | .I32 => 0 | .I64 => 1

private theorem rwvt_disc_val (x : RWValType) :
    (x.read_discriminant).val = rwvtTag x := by
  cases x <;> simp [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ValType.read_discriminant, rwvtTag]

private def rwvtEqBool : RWValType → RWValType → Bool
  | .I32, .I32 | .I64, .I64 => true
  | _, _ => false

private theorem rwvtEqBool_eq_true_iff (a b : RWValType) : rwvtEqBool a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [rwvtEqBool]

private theorem rwvt_eq_spec (a b : RWValType) :
    magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ValType.Insts.CoreCmpPartialEqWasmV2ValType.eq a b =
      ok (rwvtEqBool a b) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ValType.Insts.CoreCmpPartialEqWasmV2ValType.eq
  have hdisc : (a.read_discriminant = b.read_discriminant) ↔ (rwvtTag a = rwvtTag b) := by
    constructor
    · intro h; have := congrArg IScalar.val h; rwa [rwvt_disc_val, rwvt_disc_val] at this
    · intro h; apply IScalar.eq_of_val_eq; rwa [rwvt_disc_val, rwvt_disc_val]
  dsimp only
  apply congrArg ok
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, hdisc, rwvtEqBool_eq_true_iff]
  cases a <;> cases b <;> simp [rwvtTag]

private theorem mem_width_align_log2_refines (w : magnetite_ir_v2.MemWidth) (a : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.mem_width_align_log2 w = ok a) :
    u32ToUInt32 a = memWidthAlignLog2 (liftMemWidth w) := by
  cases w <;> (simp [magnetite_ir_v2.magnetite_v2_validator.wasm_val.mem_width_align_log2, liftMemWidth, memWidthAlignLog2] at h ⊢; subst h; rfl)

private theorem memarg_matches_refines (m : RWMemArg) (w : magnetite_ir_v2.MemWidth) (b : Bool)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.memarg_matches m w = ok b) :
    b = memargMatches (liftWasmV2MemArg m) (liftMemWidth w) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.memarg_matches at h
  rcases ok_bind_elim h with ⟨a, ha, h⟩
  have haEq := mem_width_align_log2_refines w a ha
  unfold memargMatches liftWasmV2MemArg
  rw [← haEq]
  split at h
  · rename_i heq
    simp only [ok.injEq] at h; subst h
    have h1 : (u32ToUInt32 m.align == u32ToUInt32 a) = true := by rw [heq]; exact beq_self_eq_true _
    rw [h1, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro ho; rw [decide_eq_true_iff.mp ho]; rfl
    · intro ho; exact decide_eq_true (u32ToUInt32_inj.mp ho)
  · rename_i hne
    simp only [ok.injEq] at h; subst h
    have h1 : (u32ToUInt32 m.align == u32ToUInt32 a) = false := by
      rw [beq_eq_false_iff_ne]; intro he; exact hne (u32ToUInt32_inj.mp he)
    simp [h1]

private theorem wasm_mem_pages_refines (sz : Std.U32) (p : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.wasm_mem_pages sz = ok p) :
    p.val = wasmMemPages sz.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.wasm_mem_pages at h
  unfold wasmMemPages wasmPageSize
  by_cases hz : sz = 0#u32
  · subst hz; simp only [↓reduceIte, ok.injEq] at h; subst h; rfl
  · have hzv : sz.val ≠ 0 := fun hc => hz (UScalar.eq_of_val_eq hc)
    simp only [hz, ↓reduceIte, beq_iff_eq, hzv] at h ⊢
    rcases ok_bind_elim h with ⟨s1, hs1, h⟩
    rcases ok_bind_elim h with ⟨q, hq, h⟩
    have hs1v : s1.val = sz.val - 1 := (uscalar_sub_ok hs1).2
    have hqv : q.val = s1.val / 65536 := uscalar_div_65536_val hq
    have hpv : p.val = q.val + 1 := uscalar_add_ok h
    rw [hpv, hqv, hs1v]

private theorem expect_instr_refines (body : Slice RWInstr) (pos np : Std.Usize) (ins : RWInstr)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_instr body pos = ok (some (ins, np))) :
    expectInstr (body.val.map liftWasmV2Instr) pos.val = some (liftWasmV2Instr ins, np.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_instr at h
  by_cases hge : pos ≥ Slice.len body
  · simp [hge] at h
  simp only [hge, ↓reduceIte] at h
  rcases ok_bind_elim h with ⟨w, hw, h⟩
  rcases ok_bind_elim h with ⟨np1, hnp1, h⟩
  simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  have ⟨_, hg⟩ := slice_index_ok hw
  have hnpv : np1.val = pos.val + 1 := uscalar_add_ok hnp1
  simp [expectInstr, hg, hnpv]

private theorem expect_local_get_refines (body : Slice RWInstr) (pos np : Std.Usize) (expected : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_local_get body pos expected = ok (some np)) :
    expectLocalGet (body.val.map liftWasmV2Instr) pos.val (u32ToUInt32 expected) = some np.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_local_get at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩
  have hex := expect_instr_refines body pos p1 ins ho
  cases ins <;> simp at h
  rename_i idx
  split at h
  · rename_i heq
    have hnp := ok_some_eq h; subst hnp
    simp [expectLocalGet, hex, liftWasmV2Instr, heq]
  · simp at h

private theorem expect_local_set_refines (body : Slice RWInstr) (pos np : Std.Usize) (expected : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_local_set body pos expected = ok (some np)) :
    expectLocalSet (body.val.map liftWasmV2Instr) pos.val (u32ToUInt32 expected) = some np.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_local_set at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩
  have hex := expect_instr_refines body pos p1 ins ho
  cases ins <;> simp at h
  rename_i idx
  split at h
  · rename_i heq
    have hnp := ok_some_eq h; subst hnp
    simp [expectLocalSet, hex, liftWasmV2Instr, heq]
  · simp at h

private theorem expect_i32_const_refines (body : Slice RWInstr) (pos np : Std.Usize) (expected : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_const body pos expected = ok (some np)) :
    expectI32Const (body.val.map liftWasmV2Instr) pos.val (u32ToUInt32 expected) = some np.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_const at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩
  have hex := expect_instr_refines body pos p1 ins ho
  cases ins <;> simp at h
  rename_i v
  split at h
  · rename_i heq
    have hnp := ok_some_eq h; subst hnp
    simp [expectI32Const, hex, liftWasmV2Instr, heq]
  · simp at h

private theorem expect_i64_const_refines (body : Slice RWInstr) (pos np : Std.Usize) (expected : Std.U64)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i64_const body pos expected = ok (some np)) :
    expectI64Const (body.val.map liftWasmV2Instr) pos.val (u64ToUInt64 expected) = some np.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i64_const at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩
  have hex := expect_instr_refines body pos p1 ins ho
  cases ins <;> simp at h
  rename_i v
  split at h
  · rename_i heq
    have hnp := ok_some_eq h; subst hnp
    simp [expectI64Const, hex, liftWasmV2Instr, heq]
  · simp at h

private theorem expect_i64_ne_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i64_ne body pos = ok (some np)) :
    expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.i64Ne, np.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i64_ne at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h; subst h
  exact expect_instr_refines body pos p1 .I64Ne ho

private theorem expect_if_empty_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_if_empty body pos = ok (some np)) :
    expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.if_ .empty, np.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_if_empty at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h
  rename_i bt; cases bt <;> simp at h; subst h
  exact expect_instr_refines body pos p1 (.If .Empty) ho

private theorem expect_else_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_else body pos = ok (some np)) :
    expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.else_, np.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_else at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h; subst h
  exact expect_instr_refines body pos p1 .Else ho

private theorem expect_end_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_end body pos = ok (some np)) :
    expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.end, np.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_end at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h; subst h
  exact expect_instr_refines body pos p1 .End ho

private theorem expect_return_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_return body pos = ok (some np)) :
    expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.ret, np.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_return at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h; subst h
  exact expect_instr_refines body pos p1 .Return ho

private theorem expect_unreachable_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_unreachable body pos = ok (some np)) :
    expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.unreachable, np.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_unreachable at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h; subst h
  exact expect_instr_refines body pos p1 .Unreachable ho

private theorem expect_loop_empty_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_loop_empty body pos = ok (some np)) :
    expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.loop .empty, np.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_loop_empty at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h
  rename_i bt; cases bt <;> simp at h; subst h
  exact expect_instr_refines body pos p1 (.Loop .Empty) ho

private theorem expect_br_depth_refines (body : Slice RWInstr) (pos np : Std.Usize) (expected : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_br_depth body pos expected = ok (some np)) :
    ∃ d, expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.br d, np.val) ∧ d = u32ToUInt32 expected := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_br_depth at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h
  rename_i d
  split at h
  · rename_i hdEq; have hnp := ok_some_eq h; subst hnp
    exact ⟨u32ToUInt32 d, expect_instr_refines body pos p1 (.Br d) ho, congrArg u32ToUInt32 hdEq⟩
  · simp at h

private theorem expect_br_if_cond_refines (body : Slice RWInstr) (pos np : Std.Usize) (is64 : Bool) (cLoc : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_br_if_cond body pos is64 cLoc = ok (some np)) :
    (match expectLocalGet (body.val.map liftWasmV2Instr) pos.val (u32ToUInt32 cLoc) with
     | none => none
     | some p2a =>
       if is64 then
         match expectI64Const (body.val.map liftWasmV2Instr) p2a 0 with
         | none => none
         | some pc0 =>
           match expectInstr (body.val.map liftWasmV2Instr) pc0 with
           | some (.i64Ne, p2) => some p2
           | _ => none
       else some p2a) = some np.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_br_if_cond at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p2a =>
  rw [expect_local_get_refines body pos p2a cLoc ho]
  cases is64 with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Option.some.injEq] at h ⊢
      subst h; rfl
  | true =>
      simp only [↓reduceIte] at h ⊢
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some pc0 =>
      have hz : u64ToUInt64 0#u64 = 0 := rfl
      rw [← hz, expect_i64_const_refines body p2a pc0 0#u64 ho1]; dsimp only
      rw [expect_i64_ne_refines body pc0 np h]

private theorem expect_i32_and_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_and body pos = ok (some np)) :
    expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.i32And, np.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_and at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h; subst h
  exact expect_instr_refines body pos p1 .I32And ho

private theorem expect_i32_shl_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_shl body pos = ok (some np)) :
    expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.i32Shl, np.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_shl at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h; subst h
  exact expect_instr_refines body pos p1 .I32Shl ho

private theorem expect_i32_shr_u_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_shr_u body pos = ok (some np)) :
    expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.i32ShrU, np.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_shr_u at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h; subst h
  exact expect_instr_refines body pos p1 .I32ShrU ho

private theorem expect_i32_shr_s_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_shr_s body pos = ok (some np)) :
    expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.i32ShrS, np.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_shr_s at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h; subst h
  exact expect_instr_refines body pos p1 .I32ShrS ho

private theorem expect_i32_wrap_i64_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_wrap_i64 body pos = ok (some np)) :
    expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.i32WrapI64, np.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_wrap_i64 at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h; subst h
  exact expect_instr_refines body pos p1 .I32WrapI64 ho

private theorem expect_i64_extend_i32_u_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i64_extend_i32_u body pos = ok (some np)) :
    expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.i64ExtendI32U, np.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i64_extend_i32_u at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h; subst h
  exact expect_instr_refines body pos p1 .I64ExtendI32U ho

private theorem expect_i64_extend_i32_s_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i64_extend_i32_s body pos = ok (some np)) :
    expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.i64ExtendI32S, np.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i64_extend_i32_s at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h; subst h
  exact expect_instr_refines body pos p1 .I64ExtendI32S ho

private theorem expect_call_refines (body : Slice RWInstr) (pos np : Std.Usize) (callee : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_call body pos callee = ok (some np)) :
    ∃ c, expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.call c, np.val) ∧ c.toNat = callee.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_call at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; cases ins <;> simp at h
  rename_i c
  split at h
  · rename_i hcEq; have hnp := ok_some_eq h; subst hnp
    exact ⟨u32ToUInt32 c, expect_instr_refines body pos p1 (.Call c) ho, congrArg UScalar.val hcEq⟩
  · simp at h

private theorem expect_i32_mask_refines (body : Slice RWInstr) (pos np : Std.Usize) (mask : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_mask body pos mask = ok (some np)) :
    expectI32Mask (body.val.map liftWasmV2Instr) pos.val (u32ToUInt32 mask) = some np.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_mask at h
  rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
  unfold expectI32Mask
  rw [expect_i32_const_refines body pos p1 mask ho1]; dsimp only
  rw [expect_i32_and_refines body p1 np h]

private theorem expect_i32_sext_from_bits_refines (body : Slice RWInstr) (pos np : Std.Usize) (wb : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_sext_from_bits body pos wb = ok (some np)) :
    expectI32SextFromBits (body.val.map liftWasmV2Instr) pos.val wb.val = some np.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_sext_from_bits at h
  unfold expectI32SextFromBits
  by_cases h32 : wb = 32#u32
  · have h32v : wb.val = 32 := congrArg UScalar.val h32
    simp only [h32, ↓reduceIte, ok.injEq, Option.some.injEq] at h; subst h
    simp [h32v]
  · by_cases h16 : wb = 16#u32
    · have h16v : wb.val = 16 := congrArg UScalar.val h16
      simp only [h16, show ¬(16#u32 = 32#u32) by decide, ↓reduceIte, bind_ok] at h
      simp only [h16v, beq_self_eq_true, show (16 == 32) = false from by decide,
        Bool.true_or, ↓reduceIte]
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
      rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
      rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p3 =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h16e : (16 : UInt32) = u32ToUInt32 16#u32 := by decide
      simp only [h16e,
        expect_i32_const_refines body pos p1 16#u32 ho1,
        expect_i32_shl_refines body p1 p2 ho2,
        expect_i32_const_refines body p2 p3 16#u32 ho3,
        expect_i32_shr_s_refines body p3 np h]
    · by_cases h8 : wb = 8#u32
      · have h8v : wb.val = 8 := congrArg UScalar.val h8
        simp only [h8, show ¬(8#u32 = 32#u32) by decide,
          show ¬(8#u32 = 16#u32) by decide, ↓reduceIte, bind_ok] at h
        simp only [h8v, beq_self_eq_true, show (8 == 32) = false from by decide,
          show (8 == 16) = false from by decide, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
        rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
        rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
        rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p3 =>
        simp only [show (24 : UInt32) = u32ToUInt32 24#u32 from by decide,
          expect_i32_const_refines body pos p1 24#u32 ho1,
          expect_i32_shl_refines body p1 p2 ho2,
          expect_i32_const_refines body p2 p3 24#u32 ho3,
          expect_i32_shr_s_refines body p3 np h]
      · simp only [h32, h16, h8, ↓reduceIte] at h; simp at h

private def specBinOpTag : BinOpV2 → Nat
  | .add => 1 | .sub => 2 | .and => 3 | .or => 4 | .xor => 5
  | .shl => 6 | .shrU => 7 | .shrS => 8 | .eq => 9 | .ne => 10
  | .ltU => 11 | .leU => 12 | .gtU => 13 | .geU => 14
  | .ltS => 15 | .leS => 16 | .gtS => 17 | .geS => 18

private def specI32BinOpTag : Instr → Nat
  | .i32Add => 1 | .i32Sub => 2 | .i32And => 3 | .i32Or => 4 | .i32Xor => 5
  | .i32Shl => 6 | .i32ShrU => 7 | .i32ShrS => 8 | .i32Eq => 9 | .i32Ne => 10
  | .i32LtU => 11 | .i32LeU => 12 | .i32GtU => 13 | .i32GeU => 14
  | .i32LtS => 15 | .i32LeS => 16 | .i32GtS => 17 | .i32GeS => 18
  | _ => 0

private def specI64BinOpTag : Instr → Nat
  | .i64Add => 1 | .i64Sub => 2 | .i64And => 3 | .i64Or => 4 | .i64Xor => 5
  | .i64Shl => 6 | .i64ShrU => 7 | .i64ShrS => 8 | .i64Eq => 9 | .i64Ne => 10
  | .i64LtU => 11 | .i64LeU => 12 | .i64GtU => 13 | .i64GeU => 14
  | .i64LtS => 15 | .i64LeS => 16 | .i64GtS => 17 | .i64GeS => 18
  | _ => 0

private theorem matches_i32_binop_spec_tag (ins : Instr) (op : BinOpV2) :
    matchesI32BinOp ins op = (specI32BinOpTag ins == specBinOpTag op) := by
  cases op <;> cases ins <;> rfl

private theorem matches_i64_binop_spec_tag (ins : Instr) (op : BinOpV2) :
    matchesI64BinOp ins op = (specI64BinOpTag ins == specBinOpTag op) := by
  cases op <;> cases ins <;> rfl

private theorem binop_tag_val (op : magnetite_ir_v2.BinOpV2) :
    ∃ t : Std.U8, magnetite_ir_v2.magnetite_v2_validator.wasm_val.binop_tag op = ok t ∧
      t.val = specBinOpTag (liftBinOpV2 op) := by
  cases op <;> exact ⟨_, rfl, rfl⟩

private theorem i32_binop_instr_tag_val (ins : RWInstr) :
    ∃ t : Std.U8, magnetite_ir_v2.magnetite_v2_validator.wasm_val.i32_binop_instr_tag ins = ok t ∧
      t.val = specI32BinOpTag (liftWasmV2Instr ins) := by
  cases ins <;> exact ⟨_, rfl, rfl⟩

private theorem i64_binop_instr_tag_val (ins : RWInstr) :
    ∃ t : Std.U8, magnetite_ir_v2.magnetite_v2_validator.wasm_val.i64_binop_instr_tag ins = ok t ∧
      t.val = specI64BinOpTag (liftWasmV2Instr ins) := by
  cases ins <;> exact ⟨_, rfl, rfl⟩

private theorem matches_i32_binop_refines (ins : RWInstr) (op : magnetite_ir_v2.BinOpV2) :
    magnetite_ir_v2.magnetite_v2_validator.wasm_val.matches_i32_binop ins op =
      ok (matchesI32BinOp (liftWasmV2Instr ins) (liftBinOpV2 op)) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.matches_i32_binop
  rcases i32_binop_instr_tag_val ins with ⟨t1, ht1, hv1⟩
  rcases binop_tag_val op with ⟨t2, ht2, hv2⟩
  rw [ht1, bind_ok, ht2, bind_ok, matches_i32_binop_spec_tag, ← hv1, ← hv2]
  congr 1
  by_cases h : t1 = t2
  · simp [h]
  · have hv : t1.val ≠ t2.val := fun he => h (UScalar.eq_of_val_eq he)
    simp [h, hv]

private theorem matches_i64_binop_refines (ins : RWInstr) (op : magnetite_ir_v2.BinOpV2) :
    magnetite_ir_v2.magnetite_v2_validator.wasm_val.matches_i64_binop ins op =
      ok (matchesI64BinOp (liftWasmV2Instr ins) (liftBinOpV2 op)) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.matches_i64_binop
  rcases i64_binop_instr_tag_val ins with ⟨t1, ht1, hv1⟩
  rcases binop_tag_val op with ⟨t2, ht2, hv2⟩
  rw [ht1, bind_ok, ht2, bind_ok, matches_i64_binop_spec_tag, ← hv1, ← hv2]
  congr 1
  by_cases h : t1 = t2
  · simp [h]
  · have hv : t1.val ≠ t2.val := fun he => h (UScalar.eq_of_val_eq he)
    simp [h, hv]

private theorem expect_i32_binop_refines (body : Slice RWInstr) (pos np : Std.Usize) (op : magnetite_ir_v2.BinOpV2)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_binop body pos op = ok (some np)) :
    ∃ ins, expectInstr (body.val.map liftWasmV2Instr) pos.val = some (ins, np.val) ∧
      matchesI32BinOp ins (liftBinOpV2 op) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_binop at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; simp only [matches_i32_binop_refines, bind_ok] at h
  change (if matchesI32BinOp (liftWasmV2Instr ins) (liftBinOpV2 op) = true then ok (some p1) else ok none) = ok (some np) at h
  cases hm : matchesI32BinOp (liftWasmV2Instr ins) (liftBinOpV2 op) with
  | false => rw [hm] at h; simp at h
  | true =>
      rw [hm] at h; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at h; subst h
      exact ⟨liftWasmV2Instr ins, expect_instr_refines body pos p1 ins ho, hm⟩

private theorem expect_i64_binop_refines (body : Slice RWInstr) (pos np : Std.Usize) (op : magnetite_ir_v2.BinOpV2)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i64_binop body pos op = ok (some np)) :
    ∃ ins, expectInstr (body.val.map liftWasmV2Instr) pos.val = some (ins, np.val) ∧
      matchesI64BinOp ins (liftBinOpV2 op) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i64_binop at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨ins, p1⟩; simp only [matches_i64_binop_refines, bind_ok] at h
  change (if matchesI64BinOp (liftWasmV2Instr ins) (liftBinOpV2 op) = true then ok (some p1) else ok none) = ok (some np) at h
  cases hm : matchesI64BinOp (liftWasmV2Instr ins) (liftBinOpV2 op) with
  | false => rw [hm] at h; simp at h
  | true =>
      rw [hm] at h; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at h; subst h
      exact ⟨liftWasmV2Instr ins, expect_instr_refines body pos p1 ins ho, hm⟩

private theorem load_instr_info_spec (ins : RWInstr) :
    magnetite_ir_v2.magnetite_v2_validator.wasm_val.load_instr_info ins =
      ok (match ins with
        | .I64Load8U m => some (1#u8, false, true, false, m)
        | .I64Load8S m => some (1#u8, true, true, false, m)
        | .I64Load16U m => some (2#u8, false, true, false, m)
        | .I64Load16S m => some (2#u8, true, true, false, m)
        | .I64Load32U m => some (3#u8, false, true, false, m)
        | .I64Load32S m => some (3#u8, true, true, false, m)
        | .I64Load m => some (4#u8, false, true, true, m)
        | .I32Load8U m => some (1#u8, false, false, false, m)
        | .I32Load8S m => some (1#u8, true, false, false, m)
        | .I32Load16U m => some (2#u8, false, false, false, m)
        | .I32Load16S m => some (2#u8, true, false, false, m)
        | .I32Load m => some (3#u8, false, false, true, m)
        | _ => none) := by
  cases ins <;> rfl

private theorem store_instr_info_spec (ins : RWInstr) :
    magnetite_ir_v2.magnetite_v2_validator.wasm_val.store_instr_info ins =
      ok (match ins with
        | .I64Store8 m => some (1#u8, true, m)
        | .I64Store16 m => some (2#u8, true, m)
        | .I64Store32 m => some (3#u8, true, m)
        | .I64Store m => some (4#u8, true, m)
        | .I32Store8 m => some (1#u8, false, m)
        | .I32Store16 m => some (2#u8, false, m)
        | .I32Store m => some (3#u8, false, m)
        | _ => none) := by
  cases ins <;> rfl

private theorem matches_load_instr_refines (ins : RWInstr) (w : magnetite_ir_v2.MemWidth)
    (signed dstIs64 b : Bool)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.matches_load_instr ins w signed dstIs64 = ok b) :
    b = matchesLoadInstr (liftWasmV2Instr ins) (liftMemWidth w) signed dstIs64 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.matches_load_instr at h
  have hcheck : ∀ (t : Std.U8 × Bool × Bool × Bool × RWMemArg) (wt : Std.U8),
      (let (iw, isig, i64d, anySign, m) := t
       if iw = wt then if anySign = true then if i64d = dstIs64 then
        magnetite_ir_v2.magnetite_v2_validator.wasm_val.memarg_matches m w else ok false
       else if isig = signed then if i64d = dstIs64 then
        magnetite_ir_v2.magnetite_v2_validator.wasm_val.memarg_matches m w else ok false
       else ok false else ok false) = ok b →
      b = (let (iw, isig, i64d, anySign, m) := t
        if iw.val == wt.val && (anySign || isig == signed) && i64d == dstIs64 then
          memargMatches (liftWasmV2MemArg m) (liftMemWidth w) else false) := by
    intro ⟨iw, isig, i64d, anySign, m⟩ wt hh
    dsimp only at hh ⊢
    by_cases h1 : iw = wt
    · have h1v : iw.val = wt.val := congrArg UScalar.val h1
      simp only [h1, ↓reduceIte] at hh; simp only [h1v, beq_self_eq_true, Bool.true_and]
      cases anySign with
      | true =>
          simp only [↓reduceIte, Bool.true_or, Bool.true_and] at hh ⊢
          by_cases h3 : i64d = dstIs64
          · simp only [h3, ↓reduceIte, beq_self_eq_true] at hh ⊢
            exact memarg_matches_refines m w b hh
          · simp only [h3, ↓reduceIte, ok.injEq] at hh
            have h3b : (i64d == dstIs64) = false := beq_false_of_ne h3
            simp [h3b, hh]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hh ⊢
          by_cases h2 : isig = signed
          · simp only [h2, ↓reduceIte, beq_self_eq_true, Bool.true_and] at hh ⊢
            by_cases h3 : i64d = dstIs64
            · simp only [h3, ↓reduceIte, beq_self_eq_true] at hh ⊢
              exact memarg_matches_refines m w b hh
            · simp only [h3, ↓reduceIte, ok.injEq] at hh
              have h3b : (i64d == dstIs64) = false := beq_false_of_ne h3
              simp [h3b, hh]
          · simp only [h2, ↓reduceIte, ok.injEq] at hh
            have h2b : (isig == signed) = false := beq_false_of_ne h2
            simp [h2b, hh]
    · simp only [h1, ↓reduceIte, ok.injEq] at hh
      have h1b : (iw.val == wt.val) = false := beq_false_of_ne (fun he => h1 (UScalar.eq_of_val_eq he))
      simp [h1b, hh]
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  rw [load_instr_info_spec, ok.injEq] at ho
  cases o with
  | none =>
      simp only [ok.injEq] at h; subst h
      cases ins <;> simp at ho
      all_goals (cases dstIs64 <;> cases w <;> cases signed <;> rfl)
  | some t =>
      dsimp only at h
      rcases ok_bind_elim h with ⟨wt, hwt, h⟩
      have hr := hcheck t wt h
      subst hr
      cases ins <;> simp at ho
      all_goals (subst ho; cases w <;> simp only [magnetite_ir_v2.magnetite_v2_validator.wasm_val.mem_width_tag, ok.injEq] at hwt <;> subst hwt <;> cases signed <;> cases dstIs64 <;> rfl)

private theorem matches_store_instr_refines (ins : RWInstr) (w : magnetite_ir_v2.MemWidth)
    (valIs64 b : Bool)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.matches_store_instr ins w valIs64 = ok b) :
    b = matchesStoreInstr (liftWasmV2Instr ins) (liftMemWidth w) valIs64 := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.matches_store_instr at h
  have hcheck : ∀ (t : Std.U8 × Bool × RWMemArg) (wt : Std.U8),
      (let (iw, i64v, m) := t
       if iw = wt then if i64v = valIs64 then
        magnetite_ir_v2.magnetite_v2_validator.wasm_val.memarg_matches m w else ok false
       else ok false) = ok b →
      b = (let (iw, i64v, m) := t
        if iw.val == wt.val && i64v == valIs64 then
          memargMatches (liftWasmV2MemArg m) (liftMemWidth w) else false) := by
    intro ⟨iw, i64v, m⟩ wt hh
    dsimp only at hh ⊢
    by_cases h1 : iw = wt
    · have h1v : iw.val = wt.val := congrArg UScalar.val h1
      simp only [h1, ↓reduceIte] at hh; simp only [h1v, beq_self_eq_true, Bool.true_and]
      by_cases h2 : i64v = valIs64
      · simp only [h2, ↓reduceIte, beq_self_eq_true] at hh ⊢
        exact memarg_matches_refines m w b hh
      · simp only [h2, ↓reduceIte, ok.injEq] at hh
        have h2b : (i64v == valIs64) = false := beq_false_of_ne h2
        simp [h2b, hh]
    · simp only [h1, ↓reduceIte, ok.injEq] at hh
      have h1b : (iw.val == wt.val) = false := beq_false_of_ne (fun he => h1 (UScalar.eq_of_val_eq he))
      simp [h1b, hh]
  rcases ok_bind_elim h with ⟨o, ho, h⟩
  rw [store_instr_info_spec, ok.injEq] at ho
  cases o with
  | none =>
      simp only [ok.injEq] at h; subst h
      cases ins <;> simp at ho
      all_goals (cases valIs64 <;> cases w <;> rfl)
  | some t =>
      dsimp only at h
      rcases ok_bind_elim h with ⟨wt, hwt, h⟩
      have hr := hcheck t wt h
      subst hr
      cases ins <;> simp at ho
      all_goals (subst ho; cases w <;> simp only [magnetite_ir_v2.magnetite_v2_validator.wasm_val.mem_width_tag, ok.injEq] at hwt <;> subst hwt <;> cases valIs64 <;> rfl)

private theorem expect_load_instr_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (w : magnetite_ir_v2.MemWidth) (signed dstIs64 : Bool)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_load_instr body pos w signed dstIs64 = ok (some np)) :
    ∃ ins, expectInstr (body.val.map liftWasmV2Instr) pos.val = some (ins, np.val) ∧
      matchesLoadInstr ins (liftMemWidth w) signed dstIs64 = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_load_instr at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨wIns, p1⟩
  rcases ok_bind_elim h with ⟨bL, hbL, h⟩
  have hbLEq := matches_load_instr_refines wIns w signed dstIs64 bL hbL
  cases bL with
  | false => simp at h
  | true =>
      have hnp := ok_some_eq h; subst hnp
      exact ⟨liftWasmV2Instr wIns, expect_instr_refines body pos p1 wIns ho, hbLEq.symm⟩

private theorem expect_store_instr_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (w : magnetite_ir_v2.MemWidth) (valIs64 : Bool)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_store_instr body pos w valIs64 = ok (some np)) :
    ∃ ins, expectInstr (body.val.map liftWasmV2Instr) pos.val = some (ins, np.val) ∧
      matchesStoreInstr ins (liftMemWidth w) valIs64 = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_store_instr at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some p =>
  rcases p with ⟨wIns, p1⟩
  rcases ok_bind_elim h with ⟨bS, hbS, h⟩
  have hbSEq := matches_store_instr_refines wIns w valIs64 bS hbS
  cases bS with
  | false => simp at h
  | true =>
      have hnp := ok_some_eq h; subst hnp
      exact ⟨liftWasmV2Instr wIns, expect_instr_refines body pos p1 wIns ho, hbSEq.symm⟩

private theorem val_loc_refines (fp : RWFuncPlan) (ssaId loc : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.val_loc fp ssaId = ok (some loc)) :
    valLoc (liftWasmV2FuncPlan fp) ssaId.val = some (u32ToUInt32 loc) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.val_loc at h
  simp only [lift, bind_ok] at h
  split at h; · simp at h
  rcases ok_bind_elim h with ⟨l1, hl1, h⟩
  simp only [ok.injEq, Option.some.injEq] at h; subst h
  have ⟨_, hg⟩ := vec_index_ok hl1
  rw [u32_cast_usize_val'] at hg
  simp [valLoc, liftWasmV2FuncPlan, u32sToUInt32List, List.getElem?_map, hg]

private theorem check_holding_refines (holding : Slice Std.U32) (fp : RWFuncPlan) (ssaId loc : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_holding holding fp ssaId = ok (some loc)) :
    checkHolding (u32sToUInt32List holding.val) (liftWasmV2FuncPlan fp) ssaId.val = some (u32ToUInt32 loc) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_holding at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some l1 =>
  simp only [lift, bind_ok] at h
  split at h; · simp at h
  rcases ok_bind_elim h with ⟨hv, hhv, h⟩
  split at h; · simp at h
  rename_i heq
  have hvl := val_loc_refines fp ssaId l1 ho
  have hlEq := ok_some_eq h; subst hlEq
  have ⟨_, hg⟩ := vec_index_ok hhv
  rw [u32_cast_usize_val'] at hg
  have heqv : hv.val = ssaId.val := uscalar_bne_false heq
  unfold checkHolding
  rw [hvl]; dsimp only
  have hg' : (u32sToUInt32List holding.val)[(u32ToUInt32 l1).toNat]? = some (u32ToUInt32 hv) := by
    simp only [u32sToUInt32List, List.getElem?_map, u32ToUInt32_toNat]
    have hg0 : holding.val[l1.val]? = some hv := hg
    simp [hg0]
  rw [hg']
  simp [u32ToUInt32_toNat, heqv]

private theorem set_holding_refines (holding out : alloc.vec.Vec Std.U32) (loc ssaId : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.set_holding holding loc ssaId = ok (some out)) :
    setHolding (u32sToUInt32List holding.val) (u32ToUInt32 loc) (u32ToUInt32 ssaId) =
      some (u32sToUInt32List out.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.set_holding at h
  simp only [lift, bind_ok] at h
  split at h; · simp at h
  rename_i hlt
  rcases ok_bind_elim h with ⟨⟨_, back⟩, him, h⟩
  simp only [uncurry_apply_pair, ok.injEq, Option.some.injEq] at h; subst h
  have ⟨_, _, hBack⟩ := vec_index_mut_ok him
  have hSet := hBack ssaId
  rw [u32_cast_usize_val'] at hSet
  have hlt' : ¬(loc.val ≥ holding.val.length) := by
    intro hc; apply hlt
    show (alloc.vec.Vec.len holding).val ≤ (UScalar.cast .Usize loc).val
    rw [vec_len_val, u32_cast_usize_val']; exact hc
  unfold setHolding
  simp only [u32sToUInt32List, List.length_map, u32ToUInt32_toNat, hlt', ↓reduceIte, hSet, List.map_set]

private theorem int_ty_bit_width_refines (ty : magnetite_ir_v2.IntTy) (wb : Std.U32)
    (h : magnetite_ir_v2.IntTy.bit_width ty = ok wb) :
    wb.val = (liftIntTy ty).bitWidth := by
  cases ty <;> (simp [magnetite_ir_v2.IntTy.bit_width, liftIntTy, IntTy.bitWidth] at h ⊢; subst h; rfl)

private theorem int_ty_is_64_refines (ty : magnetite_ir_v2.IntTy) :
    magnetite_ir_v2.IntTy.is_64 ty = ok (liftIntTy ty).is64 := by
  cases ty <;> rfl

private theorem int_ty_mask_refines (ty : magnetite_ir_v2.IntTy) (m : Std.U64)
    (h : magnetite_ir_v2.IntTy.mask ty = ok m) :
    u64ToUInt64 m = (liftIntTy ty).mask := by
  cases ty <;> (simp [magnetite_ir_v2.IntTy.mask, liftIntTy, IntTy.mask] at h ⊢; subst h; rfl)

private theorem int_ty_shift_mask_refines (ty : magnetite_ir_v2.IntTy) (m : Std.U32)
    (h : magnetite_ir_v2.IntTy.shift_mask ty = ok m) :
    u32ToUInt32 m = (liftIntTy ty).shiftMask := by
  cases ty <;> (simp [magnetite_ir_v2.IntTy.shift_mask, liftIntTy, IntTy.shiftMask] at h ⊢; subst h; rfl)

private theorem mask_val_refines (ty : magnetite_ir_v2.IntTy) (v r : Std.U64)
    (h : magnetite_ir_v2.mask_val ty v = ok r) :
    u64ToUInt64 r = maskVal (liftIntTy ty) (u64ToUInt64 v) := by
  unfold magnetite_ir_v2.mask_val at h
  rcases ok_bind_elim h with ⟨m, hm, h⟩
  simp only [ok.injEq] at h; subst h
  unfold maskVal
  rw [u64ToUInt64_and, int_ty_mask_refines ty m hm, UInt64.and_comm]

private theorem check_narrow_binary_ops_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (lLoc rLoc : Std.U32) (op : magnetite_ir_v2.BinOpV2) (opTy : magnetite_ir_v2.IntTy)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_narrow_binary_ops
      body pos lLoc rLoc op opTy = ok (some np)) :
    checkNarrowBinaryOps (body.val.map liftWasmV2Instr) pos.val
      (u32ToUInt32 lLoc) (u32ToUInt32 rLoc) (liftBinOpV2 op) (liftIntTy opTy) = some np.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_narrow_binary_ops at h
  rcases ok_bind_elim h with ⟨wb, hwb, h⟩
  rcases ok_bind_elim h with ⟨m64, hm64, h⟩
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨sm, hsm, h⟩
  have hwbEq := int_ty_bit_width_refines opTy wb hwb
  have hmEq : u32ToUInt32 (UScalar.cast .U32 m64) = (liftIntTy opTy).mask.toUInt32 := by
    rw [← u64ToUInt64_toUInt32_eq, int_ty_mask_refines opTy m64 hm64]
  have hsmEq := int_ty_shift_mask_refines opTy sm hsm
  have hBinMask : (do
      let o1 ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_local_get body pos lLoc
      match o1 with | none => ok none | some p1 => do
      let o2 ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_local_get body p1 rLoc
      match o2 with | none => ok none | some p2 => do
      let o3 ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_instr body p2
      match o3 with | none => ok none | some p3 => do
      let b ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.matches_i32_binop p3.1 op
      if b then magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_mask body p3.2 (UScalar.cast .U32 m64)
      else ok none) = ok (some np) →
      (match expectLocalGet (body.val.map liftWasmV2Instr) pos.val (u32ToUInt32 lLoc) with
       | none => none | some p1 =>
       match expectLocalGet (body.val.map liftWasmV2Instr) p1 (u32ToUInt32 rLoc) with
       | none => none | some p2 =>
       match expectInstr (body.val.map liftWasmV2Instr) p2 with
       | none => none | some (ins, p3) =>
       if matchesI32BinOp ins (liftBinOpV2 op) then
         expectI32Mask (body.val.map liftWasmV2Instr) p3 (liftIntTy opTy).mask.toUInt32
       else none) = some np.val := by
    intro hB
    rcases ok_bind_elim hB with ⟨o1, ho1, hB⟩; cases o1 with | none => simp at hB | some p1 =>
    rcases ok_bind_elim hB with ⟨o2, ho2, hB⟩; cases o2 with | none => simp at hB | some p2 =>
    rcases ok_bind_elim hB with ⟨o3, ho3, hB⟩; cases o3 with | none => simp at hB | some pr3 =>
    rcases pr3 with ⟨ins, p3⟩; simp only at hB
    rw [matches_i32_binop_refines, bind_ok] at hB
    split at hB
    · rename_i hm
      simp only [expect_local_get_refines body pos p1 lLoc ho1,
        expect_local_get_refines body p1 p2 rLoc ho2,
        expect_instr_refines body p2 p3 ins ho3, hm, ↓reduceIte, ← hmEq]
      exact expect_i32_mask_refines body p3 np _ hB
    · simp at hB
  have hBinPlain : (do
      let o1 ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_local_get body pos lLoc
      match o1 with | none => ok none | some p1 => do
      let o2 ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_local_get body p1 rLoc
      match o2 with | none => ok none | some p2 => do
      let o3 ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_instr body p2
      match o3 with | none => ok none | some p3 => do
      let b ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.matches_i32_binop p3.1 op
      if b then ok (some p3.2) else ok none) = ok (some np) →
      (match expectLocalGet (body.val.map liftWasmV2Instr) pos.val (u32ToUInt32 lLoc) with
       | none => none | some p1 =>
       match expectLocalGet (body.val.map liftWasmV2Instr) p1 (u32ToUInt32 rLoc) with
       | none => none | some p2 =>
       match expectInstr (body.val.map liftWasmV2Instr) p2 with
       | none => none | some (ins, p3) =>
       if matchesI32BinOp ins (liftBinOpV2 op) then some p3 else none) = some np.val := by
    intro hB
    rcases ok_bind_elim hB with ⟨o1, ho1, hB⟩; cases o1 with | none => simp at hB | some p1 =>
    rcases ok_bind_elim hB with ⟨o2, ho2, hB⟩; cases o2 with | none => simp at hB | some p2 =>
    rcases ok_bind_elim hB with ⟨o3, ho3, hB⟩; cases o3 with | none => simp at hB | some pr3 =>
    rcases pr3 with ⟨ins, p3⟩; simp only at hB
    rw [matches_i32_binop_refines, bind_ok] at hB
    split at hB
    · rename_i hm
      have hnp := ok_some_eq hB; subst hnp
      simp only [expect_local_get_refines body pos p1 lLoc ho1,
        expect_local_get_refines body p1 p2 rLoc ho2,
        expect_instr_refines body p2 p3 ins ho3, hm, ↓reduceIte]
    · simp at hB
  have hBinSext : (do
      let o1 ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_local_get body pos lLoc
      match o1 with | none => ok none | some p1 => do
      let o2 ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_sext_from_bits body p1 wb
      match o2 with | none => ok none | some p2 => do
      let o3 ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_local_get body p2 rLoc
      match o3 with | none => ok none | some p3 => do
      let o4 ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_sext_from_bits body p3 wb
      match o4 with | none => ok none | some p4 => do
      let o5 ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_instr body p4
      match o5 with | none => ok none | some p5 => do
      let b ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.matches_i32_binop p5.1 op
      if b then ok (some p5.2) else ok none) = ok (some np) →
      (match expectLocalGet (body.val.map liftWasmV2Instr) pos.val (u32ToUInt32 lLoc) with
       | none => none | some p1 =>
       match expectI32SextFromBits (body.val.map liftWasmV2Instr) p1 (liftIntTy opTy).bitWidth with
       | none => none | some p2 =>
       match expectLocalGet (body.val.map liftWasmV2Instr) p2 (u32ToUInt32 rLoc) with
       | none => none | some p3 =>
       match expectI32SextFromBits (body.val.map liftWasmV2Instr) p3 (liftIntTy opTy).bitWidth with
       | none => none | some p4 =>
       match expectInstr (body.val.map liftWasmV2Instr) p4 with
       | none => none | some (ins, p5) =>
       if matchesI32BinOp ins (liftBinOpV2 op) then some p5 else none) = some np.val := by
    intro hB
    rcases ok_bind_elim hB with ⟨o1, ho1, hB⟩; cases o1 with | none => simp at hB | some p1 =>
    rcases ok_bind_elim hB with ⟨o2, ho2, hB⟩; cases o2 with | none => simp at hB | some p2 =>
    rcases ok_bind_elim hB with ⟨o3, ho3, hB⟩; cases o3 with | none => simp at hB | some p3 =>
    rcases ok_bind_elim hB with ⟨o4, ho4, hB⟩; cases o4 with | none => simp at hB | some p4 =>
    rcases ok_bind_elim hB with ⟨o5, ho5, hB⟩; cases o5 with | none => simp at hB | some pr5 =>
    rcases pr5 with ⟨ins, p5⟩; simp only at hB
    rw [matches_i32_binop_refines, bind_ok] at hB
    split at hB
    · rename_i hm
      have hnp := ok_some_eq hB; subst hnp
      simp only [expect_local_get_refines body pos p1 lLoc ho1,
        ← hwbEq, expect_i32_sext_from_bits_refines body p1 p2 wb ho2,
        expect_local_get_refines body p2 p3 rLoc ho3,
        expect_i32_sext_from_bits_refines body p3 p4 wb ho4,
        expect_instr_refines body p4 p5 ins ho5, hm, ↓reduceIte]
    · simp at hB
  unfold checkNarrowBinaryOps
  cases op with
  | Add =>
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
    rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p3 =>
    rcases expect_i32_binop_refines body p2 p3 .Add ho3 with ⟨ins, hIns, hM⟩
    simp only [liftBinOpV2, expect_local_get_refines body pos p1 lLoc ho1,
      expect_local_get_refines body p1 p2 rLoc ho2, hIns]
    simp only [liftBinOpV2] at hM; simp only [hM, ↓reduceIte, ← hmEq]
    exact expect_i32_mask_refines body p3 np _ h
  | Sub =>
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
    rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p3 =>
    rcases expect_i32_binop_refines body p2 p3 .Sub ho3 with ⟨ins, hIns, hM⟩
    simp only [liftBinOpV2, expect_local_get_refines body pos p1 lLoc ho1,
      expect_local_get_refines body p1 p2 rLoc ho2, hIns]
    simp only [liftBinOpV2] at hM; simp only [hM, ↓reduceIte, ← hmEq]
    exact expect_i32_mask_refines body p3 np _ h
  | Shl =>
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
    rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p3 =>
    rcases ok_bind_elim h with ⟨o4, ho4, h⟩; cases o4 with | none => simp at h | some p4 =>
    simp only [liftBinOpV2, expect_local_get_refines body pos p1 lLoc ho1,
      expect_local_get_refines body p1 p2 rLoc ho2,
      ← hsmEq, expect_i32_mask_refines body p2 p3 sm ho3,
      expect_i32_shl_refines body p3 p4 ho4, ← hmEq]
    exact expect_i32_mask_refines body p4 np _ h
  | ShrU =>
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
    rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p3 =>
    simp only [liftBinOpV2, expect_local_get_refines body pos p1 lLoc ho1,
      expect_local_get_refines body p1 p2 rLoc ho2,
      ← hsmEq, expect_i32_mask_refines body p2 p3 sm ho3,
      expect_i32_shr_u_refines body p3 np h]
  | ShrS =>
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
    rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p3 =>
    rcases ok_bind_elim h with ⟨o4, ho4, h⟩; cases o4 with | none => simp at h | some p4 =>
    rcases ok_bind_elim h with ⟨o5, ho5, h⟩; cases o5 with | none => simp at h | some p5 =>
    simp only [liftBinOpV2, expect_local_get_refines body pos p1 lLoc ho1,
      ← hwbEq, expect_i32_sext_from_bits_refines body p1 p2 wb ho2,
      expect_local_get_refines body p2 p3 rLoc ho3,
      ← hsmEq, expect_i32_mask_refines body p3 p4 sm ho4,
      expect_i32_shr_s_refines body p4 p5 ho5, ← hmEq]
    exact expect_i32_mask_refines body p5 np _ h
  | LtS | LeS | GtS | GeS =>
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
    rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p3 =>
    rcases ok_bind_elim h with ⟨o4, ho4, h⟩; cases o4 with | none => simp at h | some p4 =>
    rcases expect_i32_binop_refines body p4 np _ h with ⟨ins, hIns, hM⟩
    simp only [liftBinOpV2] at hM
    simp only [liftBinOpV2, expect_local_get_refines body pos p1 lLoc ho1,
      ← hwbEq, expect_i32_sext_from_bits_refines body p1 p2 wb ho2,
      expect_local_get_refines body p2 p3 rLoc ho3,
      expect_i32_sext_from_bits_refines body p3 p4 wb ho4,
      hIns, hM, ↓reduceIte]
  | _ =>
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
    rcases expect_i32_binop_refines body p2 np _ h with ⟨ins, hIns, hM⟩
    simp only [liftBinOpV2] at hM
    simp only [liftBinOpV2, expect_local_get_refines body pos p1 lLoc ho1,
      expect_local_get_refines body p1 p2 rLoc ho2,
      hIns, hM, ↓reduceIte]

private theorem check_binary_ops_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (lLoc rLoc : Std.U32) (op : magnetite_ir_v2.BinOpV2) (opTy : magnetite_ir_v2.IntTy)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_binary_ops
      body pos lLoc rLoc op opTy = ok (some np)) :
    checkBinaryOps (body.val.map liftWasmV2Instr) pos.val
      (u32ToUInt32 lLoc) (u32ToUInt32 rLoc) (liftBinOpV2 op) (liftIntTy opTy) = some np.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_binary_ops at h
  rw [int_ty_is_64_refines, bind_ok] at h
  unfold checkBinaryOps
  cases h64 : (liftIntTy opTy).is64 with
  | true =>
      simp only [h64, ↓reduceIte] at h ⊢
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
      rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
      rcases expect_i64_binop_refines body p2 np op h with ⟨ins, hIns, hM⟩
      simp only [expect_local_get_refines body pos p1 lLoc ho1,
        expect_local_get_refines body p1 p2 rLoc ho2,
        hIns, hM, ↓reduceIte]
  | false =>
      simp only [h64, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rcases ok_bind_elim h with ⟨wb, hwb, h⟩
      have hwbEq := int_ty_bit_width_refines opTy wb hwb
      by_cases h32 : wb = 32#u32
      · have h32' : ((liftIntTy opTy).bitWidth == 32) = true := by rw [← hwbEq, h32]; rfl
        simp only [h32, ↓reduceIte, h32'] at h ⊢
        rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
        rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
        rcases expect_i32_binop_refines body p2 np op h with ⟨ins, hIns, hM⟩
        simp only [expect_local_get_refines body pos p1 lLoc ho1,
          expect_local_get_refines body p1 p2 rLoc ho2,
          hIns, hM, ↓reduceIte]
      · have h32' : ((liftIntTy opTy).bitWidth == 32) = false := by
          rw [← hwbEq, beq_eq_false_iff_ne]; intro he; apply h32; exact UScalar.eq_of_val_eq he
        simp only [h32, ↓reduceIte, h32', Bool.false_eq_true] at h ⊢
        exact check_narrow_binary_ops_refines body pos np lLoc rLoc op opTy h

private theorem check_cast_ops_refines (body : Slice RWInstr) (pos np : Std.Usize)
    (sLoc : Std.U32) (op : magnetite_ir_v2.CastOp) (srcTy dstTy : magnetite_ir_v2.IntTy)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_cast_ops
      body pos sLoc op srcTy dstTy = ok (some np)) :
    checkCastOps (body.val.map liftWasmV2Instr) pos.val
      (u32ToUInt32 sLoc) (liftCastOp op) (liftIntTy srcTy) (liftIntTy dstTy) = some np.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_cast_ops at h
  rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
  rcases ok_bind_elim h with ⟨sw, hsw, h⟩
  rcases ok_bind_elim h with ⟨dw, hdw, h⟩
  have hswEq := int_ty_bit_width_refines srcTy sw hsw
  have hdwEq := int_ty_bit_width_refines dstTy dw hdw
  unfold checkCastOps
  rw [expect_local_get_refines body pos p1 sLoc ho1, ← hswEq, ← hdwEq]
  cases op <;> simp only [liftCastOp] at h ⊢
  · -- ZExt
    split at h; · simp at h
    rename_i hlt
    have hlt' : ¬(sw.val ≥ dw.val) := hlt
    simp only [hlt', ↓reduceIte]
    by_cases hdw64 : dw = 64#u32
    · have hdw64v : dw.val = 64 := congrArg UScalar.val hdw64
      simp only [hdw64, ↓reduceIte] at h
      simp only [hdw64v, beq_self_eq_true, ↓reduceIte]
      rw [expect_i64_extend_i32_u_refines body p1 np h]
    · have h64' : (dw.val == 64) = false := by
        rw [beq_eq_false_iff_ne]; intro he; apply hdw64; exact UScalar.eq_of_val_eq he
      simp only [hdw64, ↓reduceIte, ok.injEq, Option.some.injEq] at h; subst h
      simp only [h64', Bool.false_eq_true, ↓reduceIte]
  · -- SExt
    split at h; · simp at h
    rename_i hlt
    have hlt' : ¬(sw.val ≥ dw.val) := hlt
    simp only [hlt', ↓reduceIte]
    have hTail : ∀ (p2 : Std.Usize),
        (if dw = 64#u32 then
          magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i64_extend_i32_s body p2
        else if dw < 32#u32 then do
          let m64 ← magnetite_ir_v2.IntTy.mask dstTy
          let m32 ← lift (UScalar.cast .U32 m64)
          magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_mask body p2 m32
        else ok (some p2)) = ok (some np) →
        (if dw.val == 64 then
          match expectInstr (body.val.map liftWasmV2Instr) p2.val with
          | some (.i64ExtendI32S, np) => some np | _ => none
         else if dw.val < 32 then
          expectI32Mask (body.val.map liftWasmV2Instr) p2.val (liftIntTy dstTy).mask.toUInt32
         else some p2.val) = some np.val := by
      intro p2 hT
      by_cases hdw64 : dw = 64#u32
      · have hdw64v : dw.val = 64 := congrArg UScalar.val hdw64
        simp only [hdw64, ↓reduceIte] at hT
        simp only [hdw64v, beq_self_eq_true, ↓reduceIte]
        rw [expect_i64_extend_i32_s_refines body p2 np hT]
      · have h64' : (dw.val == 64) = false := by
          rw [beq_eq_false_iff_ne]; intro he; apply hdw64; exact UScalar.eq_of_val_eq he
        simp only [hdw64, ↓reduceIte] at hT
        simp only [h64', Bool.false_eq_true, ↓reduceIte]
        by_cases hdw32 : dw < 32#u32
        · simp only [hdw32, ↓reduceIte] at hT
          rcases ok_bind_elim hT with ⟨m64, hm64, hT⟩; simp only [lift, bind_ok] at hT
          have hmEq : u32ToUInt32 (UScalar.cast .U32 m64) = (liftIntTy dstTy).mask.toUInt32 := by
            rw [← u64ToUInt64_toUInt32_eq, int_ty_mask_refines dstTy m64 hm64]
          simp only [show dw.val < 32 from hdw32, ↓reduceIte, ← hmEq]
          exact expect_i32_mask_refines body p2 np _ hT
        · simp only [hdw32, ↓reduceIte, ok.injEq, Option.some.injEq] at hT; subst hT
          simp only [show ¬(dw.val < 32) from hdw32, ↓reduceIte]
    by_cases hsw32 : sw < 32#u32
    · simp only [hsw32, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
      simp only [show sw.val < 32 from hsw32, ↓reduceIte,
        expect_i32_sext_from_bits_refines body p1 p2 sw ho2]
      exact hTail p2 h
    · simp only [hsw32, ↓reduceIte] at h
      simp only [show ¬(sw.val < 32) from hsw32, ↓reduceIte]
      exact hTail p1 h
  · -- Trunc
    split at h; · simp at h
    rename_i hgt
    have hgt' : ¬(sw.val ≤ dw.val) := hgt
    simp only [hgt', ↓reduceIte]
    have hTail : ∀ (p2 : Std.Usize),
        (if dw < 32#u32 then do
          let m64 ← magnetite_ir_v2.IntTy.mask dstTy
          let m32 ← lift (UScalar.cast .U32 m64)
          magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_i32_mask body p2 m32
        else ok (some p2)) = ok (some np) →
        (if dw.val < 32 then expectI32Mask (body.val.map liftWasmV2Instr) p2.val (liftIntTy dstTy).mask.toUInt32
         else some p2.val) = some np.val := by
      intro p2 hT
      by_cases hdw32 : dw < 32#u32
      · simp only [hdw32, ↓reduceIte] at hT
        rcases ok_bind_elim hT with ⟨m64, hm64, hT⟩; simp only [lift, bind_ok] at hT
        have hmEq : u32ToUInt32 (UScalar.cast .U32 m64) = (liftIntTy dstTy).mask.toUInt32 := by
          rw [← u64ToUInt64_toUInt32_eq, int_ty_mask_refines dstTy m64 hm64]
        simp only [show dw.val < 32 from hdw32, ↓reduceIte, ← hmEq]
        exact expect_i32_mask_refines body p2 np _ hT
      · simp only [hdw32, ↓reduceIte, ok.injEq, Option.some.injEq] at hT; subst hT
        simp only [show ¬(dw.val < 32) from hdw32, ↓reduceIte]
    by_cases hsw64 : sw = 64#u32
    · have hsw64v : sw.val = 64 := congrArg UScalar.val hsw64
      simp only [hsw64, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
      simp only [hsw64v, beq_self_eq_true, ↓reduceIte, expect_i32_wrap_i64_refines body p1 p2 ho2]
      exact hTail p2 h
    · have h64' : (sw.val == 64) = false := by
        rw [beq_eq_false_iff_ne]; intro he; apply hsw64; exact UScalar.eq_of_val_eq he
      simp only [hsw64, ↓reduceIte] at h
      simp only [h64', Bool.false_eq_true, ↓reduceIte]
      exact hTail p1 h
  · -- Bitcast
    split at h; · simp at h
    rename_i hne
    have hne' : (sw.val != dw.val) = false := by
      rw [show sw.val = dw.val from uscalar_bne_false hne]; exact bne_self_eq_false _
    simp only [ok.injEq, Option.some.injEq] at h; subst h
    simp [hne']

private theorem check_call_args_get_refines (body : Slice RWInstr) (fp : RWFuncPlan)
    (holding : Slice Std.U32) (args : Slice Std.U32) :
    ∀ (n : Nat) (pos np ai : Std.Usize),
      args.val.length - ai.val = n →
      magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_call_args_get
        body pos fp holding args ai = ok (some np) →
      checkCallArgsGet (body.val.map liftWasmV2Instr) pos.val (liftWasmV2FuncPlan fp)
        (u32sToUInt32List holding.val) (u32sToNatList args.val) ai.val = some np.val
  | 0, pos, np, ai, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_call_args_get] at h
      have hge : ai ≥ Slice.len args := by show (Slice.len args).val ≤ ai.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Option.some.injEq] at h; cases h
      rw [checkCallArgsGet_unfold]; rw [show (u32sToNatList args.val)[ai.val]? = none by simp [u32sToNatList]; omega]
  | n + 1, pos, np, ai, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_call_args_get] at h
      have hlt : ¬(ai ≥ Slice.len args) := by show ¬((Slice.len args).val ≤ ai.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨a, ha, h⟩
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some aLoc =>
      rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some nextPos =>
      rcases ok_bind_elim h with ⟨ai1, hai1, hrec⟩
      have ⟨_, hg⟩ := slice_index_ok ha
      have hai1v : ai1.val = ai.val + 1 := uscalar_add_ok hai1
      have hih := check_call_args_get_refines body fp holding args n nextPos np ai1 (by omega) hrec
      rw [hai1v] at hih
      rw [checkCallArgsGet_unfold]
      rw [show (u32sToNatList args.val)[ai.val]? = some a.val by simp [u32sToNatList, hg]]; dsimp only
      simp only [check_holding_refines holding fp a aLoc ho1,
        expect_local_get_refines body pos nextPos aLoc ho2]
      exact hih

private theorem check_one_ir_instr_refines (opt : magnetite_ir_v2.ModuleV2)
    (f : magnetite_ir_v2.FunctionV2) (fp : RWFuncPlan) (holding : alloc.vec.Vec Std.U32)
    (body : Slice RWInstr) (pos np : Std.Usize) (ins : magnetite_ir_v2.InstrV2)
    (nextHold : alloc.vec.Vec Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_one_ir_instr
      opt f fp holding body pos ins = ok (some (np, nextHold))) :
    checkOneIrInstr (liftModuleV2 opt) (liftFunctionV2 f) (liftWasmV2FuncPlan fp)
      (u32sToUInt32List holding.val) (body.val.map liftWasmV2Instr) pos.val (liftInstrV2 ins) =
        some (np.val, u32sToUInt32List nextHold.val) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_one_ir_instr at h
  cases ins <;> simp only [liftInstrV2, checkOneIrInstr, vec_deref_ok] at h ⊢
  · -- Const dst ty val
    rename_i dst ty val
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some dLoc =>
    rcases ok_bind_elim h with ⟨masked, hmask, h⟩
    rcases ok_bind_elim h with ⟨b64, hb64, h⟩
    rw [int_ty_is_64_refines] at hb64; simp only [ok.injEq] at hb64; subst hb64
    have hmaskEq := mask_val_refines ty val masked hmask
    rw [val_loc_refines fp dst dLoc ho1, ← hmaskEq]
    cases h64 : (liftIntTy ty).is64 with
    | true =>
        simp only [h64, ↓reduceIte] at h ⊢
        rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p1 =>
        rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p2 =>
        rcases ok_bind_elim h with ⟨o4, ho4, h⟩; cases o4 with | none => simp at h | some h1 =>
        have ⟨rfl, rfl⟩ := Prod.mk.inj (ok_some_eq h)
        simp only [expect_i64_const_refines body pos p1 masked ho2,
          expect_local_set_refines body p1 p2 dLoc ho3,
          u32ToUInt32_ofNat_val dst,
          set_holding_refines holding h1 dLoc dst ho4]
    | false =>
        simp only [h64, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h ⊢
        rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p1 =>
        rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p2 =>
        rcases ok_bind_elim h with ⟨o4, ho4, h⟩; cases o4 with | none => simp at h | some h1 =>
        have ⟨rfl, rfl⟩ := Prod.mk.inj (ok_some_eq h)
        simp only [u64ToUInt64_toUInt32_eq,
          expect_i32_const_refines body pos p1 (UScalar.cast .U32 masked) ho2,
          expect_local_set_refines body p1 p2 dLoc ho3,
          u32ToUInt32_ofNat_val dst,
          set_holding_refines holding h1 dLoc dst ho4]
  · -- Copy dst src
    rename_i dst src
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some sLoc =>
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some dLoc =>
    rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p1 =>
    rcases ok_bind_elim h with ⟨o4, ho4, h⟩; cases o4 with | none => simp at h | some p2 =>
    rcases ok_bind_elim h with ⟨o5, ho5, h⟩; cases o5 with | none => simp at h | some h1 =>
    have ⟨rfl, rfl⟩ := Prod.mk.inj (ok_some_eq h)
    have hsh := check_holding_refines holding.slice fp src sLoc ho1; rw [vec_slice_val_eq] at hsh
    simp only [hsh, val_loc_refines fp dst dLoc ho2,
      expect_local_get_refines body pos p1 sLoc ho3,
      expect_local_set_refines body p1 p2 dLoc ho4,
      u32ToUInt32_ofNat_val dst,
      set_holding_refines holding h1 dLoc dst ho5]
  · -- Binary dst op opTy lhs rhs
    rename_i dst op opTy lhs rhs
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some lLoc =>
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some rLoc =>
    rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some dLoc =>
    rcases ok_bind_elim h with ⟨o4, ho4, h⟩; cases o4 with | none => simp at h | some p1 =>
    rcases ok_bind_elim h with ⟨o5, ho5, h⟩; cases o5 with | none => simp at h | some p2 =>
    rcases ok_bind_elim h with ⟨o6, ho6, h⟩; cases o6 with | none => simp at h | some h1 =>
    have ⟨rfl, rfl⟩ := Prod.mk.inj (ok_some_eq h)
    have hlh := check_holding_refines holding.slice fp lhs lLoc ho1; rw [vec_slice_val_eq] at hlh
    have hrh := check_holding_refines holding.slice fp rhs rLoc ho2; rw [vec_slice_val_eq] at hrh
    simp only [hlh, hrh,
      val_loc_refines fp dst dLoc ho3,
      check_binary_ops_refines body pos p1 lLoc rLoc op opTy ho4,
      expect_local_set_refines body p1 p2 dLoc ho5,
      u32ToUInt32_ofNat_val dst,
      set_holding_refines holding h1 dLoc dst ho6]
  · -- Cast dst op srcTy dstTy src
    rename_i dst op srcTy dstTy src
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some sLoc =>
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some dLoc =>
    rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p1 =>
    rcases ok_bind_elim h with ⟨o4, ho4, h⟩; cases o4 with | none => simp at h | some p2 =>
    rcases ok_bind_elim h with ⟨o5, ho5, h⟩; cases o5 with | none => simp at h | some h1 =>
    have ⟨rfl, rfl⟩ := Prod.mk.inj (ok_some_eq h)
    have hsh := check_holding_refines holding.slice fp src sLoc ho1; rw [vec_slice_val_eq] at hsh
    simp only [hsh, val_loc_refines fp dst dLoc ho2,
      check_cast_ops_refines body pos p1 sLoc op srcTy dstTy ho3,
      expect_local_set_refines body p1 p2 dLoc ho4,
      u32ToUInt32_ofNat_val dst,
      set_holding_refines holding h1 dLoc dst ho5]
  · -- Load dst width signed dstTy addr
    rename_i dst width signed dstTy addr
    split at h; · simp at h
    rename_i hmemNz
    have hmemNz' : ((liftModuleV2 opt).memSize == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro he; apply hmemNz
      exact UScalar.eq_of_val_eq (by simpa [liftModuleV2] using he)
    simp only [hmemNz', Bool.false_eq_true, ↓reduceIte]
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some aLoc =>
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some dLoc =>
    rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p1 =>
    simp only [int_ty_is_64_refines, bind_ok] at h
    rcases ok_bind_elim h with ⟨o4, ho4, h⟩; cases o4 with | none => simp at h | some p2 =>
    rcases expect_load_instr_refines body p1 p2 width signed (liftIntTy dstTy).is64 ho4 with ⟨wIns, hWIns, hML⟩
    have hah := check_holding_refines holding.slice fp addr aLoc ho1; rw [vec_slice_val_eq] at hah
    simp only [hah, val_loc_refines fp dst dLoc ho2,
      expect_local_get_refines body pos p1 aLoc ho3,
      hWIns, hML, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hTail : ∀ (p3 : Std.Usize),
        (do
          let o5 ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_local_set body p3 dLoc
          match o5 with
          | none => ok none
          | some p4 => do
            let o6 ← magnetite_ir_v2.magnetite_v2_validator.wasm_val.set_holding holding dLoc dst
            match o6 with | none => ok none | some h1 => ok (some (p4, h1))) =
        ok (some (np, nextHold)) →
        (match expectLocalSet (body.val.map liftWasmV2Instr) p3.val (u32ToUInt32 dLoc) with
         | none => none
         | some p4 => match setHolding (u32sToUInt32List holding.val) (u32ToUInt32 dLoc) (UInt32.ofNat dst.val) with
           | none => none | some h => some (p4, h)) = some (np.val, u32sToUInt32List nextHold.val) := by
      intro p3 hT
      rcases ok_bind_elim hT with ⟨o5, ho5, hT⟩; cases o5 with | none => simp at hT | some p4 =>
      rcases ok_bind_elim hT with ⟨o6, ho6, hT⟩; cases o6 with | none => simp at hT | some h1 =>
      simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hT; rcases hT with ⟨rfl, rfl⟩
      simp only [expect_local_set_refines body p3 p4 dLoc ho5,
        u32ToUInt32_ofNat_val dst,
        set_holding_refines holding h1 dLoc dst ho6]
    cases signed with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h ⊢
        exact hTail p2 h
    | true =>
        simp only [↓reduceIte, Bool.true_and] at h ⊢
        cases h64 : (liftIntTy dstTy).is64 with
        | true =>
            simp only [h64, ↓reduceIte, Bool.not_true] at h ⊢
            exact hTail p2 h
        | false =>
            simp only [h64, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
            rcases ok_bind_elim h with ⟨wb, hwb, h⟩
            have hwbEq := int_ty_bit_width_refines dstTy wb hwb
            by_cases hlt32 : wb < 32#u32
            · simp only [hlt32, ↓reduceIte] at h
              rcases ok_bind_elim h with ⟨m64, hm64, h⟩; simp only [lift, bind_ok] at h
              rcases ok_bind_elim h with ⟨o3m, ho3m, h⟩; cases o3m with | none => simp at h | some p3 =>
              have hmEq : u32ToUInt32 (UScalar.cast .U32 m64) = (liftIntTy dstTy).mask.toUInt32 := by
                rw [← u64ToUInt64_toUInt32_eq, int_ty_mask_refines dstTy m64 hm64]
              simp only [← hwbEq, show wb.val < 32 from hlt32, ← hmEq,
                expect_i32_mask_refines body p2 p3 _ ho3m]
              exact hTail p3 h
            · simp only [hlt32, ↓reduceIte] at h
              simp only [← hwbEq, show ¬(wb.val < 32) from hlt32]
              exact hTail p2 h
  · -- Store width addr val
    rename_i width addr val
    split at h; · simp at h
    rename_i hmemNz
    have hmemNz' : ((liftModuleV2 opt).memSize == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro he; apply hmemNz
      exact UScalar.eq_of_val_eq (by simpa [liftModuleV2] using he)
    simp only [hmemNz', Bool.false_eq_true, ↓reduceIte]
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some aLoc =>
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some vLoc =>
    simp only [lift, bind_ok] at h
    split at h; · simp at h
    rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p1 =>
    rcases ok_bind_elim h with ⟨o4, ho4, h⟩; cases o4 with | none => simp at h | some p2 =>
    rcases ok_bind_elim h with ⟨vTy, hvTy, h⟩
    rw [int_ty_is_64_refines, bind_ok] at h
    rcases ok_bind_elim h with ⟨o5, ho5, h⟩; cases o5 with | none => simp at h | some p3 =>
    have ⟨_, hgvTy⟩ := vec_index_ok hvTy
    rw [u32_cast_usize_val'] at hgvTy
    simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rcases expect_store_instr_refines body p2 p3 width (liftIntTy vTy).is64 ho5 with ⟨wIns, hWIns, hMS⟩
    have hah := check_holding_refines holding.slice fp addr aLoc ho1; rw [vec_slice_val_eq] at hah
    have hvh := check_holding_refines holding.slice fp val vLoc ho2; rw [vec_slice_val_eq] at hvh
    rw [hah, hvh]
    simp only [liftFunctionV2, List.getElem?_map, hgvTy, Option.map_some]
    simp only [expect_local_get_refines body pos p1 aLoc ho3,
      expect_local_get_refines body p1 p2 vLoc ho4,
      hWIns, hMS, ↓reduceIte]
  · -- Call dst callee args
    rename_i dst callee args
    rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some dLoc =>
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p1 =>
    rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p2 =>
    rcases expect_call_refines body p1 p2 callee ho3 with ⟨c, hcEq, hcVal⟩
    rcases ok_bind_elim h with ⟨o4, ho4, h⟩; cases o4 with | none => simp at h | some p3 =>
    rcases ok_bind_elim h with ⟨o5, ho5, h⟩; cases o5 with | none => simp at h | some h1 =>
    simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    have hArgs := check_call_args_get_refines body fp holding.slice args.slice args.val.length pos p1 0#usize (by simp) ho2
    have h0u : (0#usize).val = 0 := rfl
    simp only [vec_slice_val_eq, h0u] at hArgs
    have hSH := set_holding_refines holding h1 dLoc dst ho5
    rw [← u32ToUInt32_ofNat_val dst] at hSH
    simp only [val_loc_refines fp dst dLoc ho1, hArgs, hcEq, hcVal,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      expect_local_set_refines body p2 p3 dLoc ho4, hSH]

private theorem check_block_instrs_at_refines (opt : magnetite_ir_v2.ModuleV2)
    (f : magnetite_ir_v2.FunctionV2) (fp : RWFuncPlan) (instrs : Slice magnetite_ir_v2.InstrV2)
    (body : Slice RWInstr) :
    ∀ (n : Nat) (ii pos np : Std.Usize) (holding nextHold : alloc.vec.Vec Std.U32),
      instrs.val.length - ii.val = n →
      magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_block_instrs_at
        opt f fp instrs ii holding body pos = ok (some (np, nextHold)) →
      checkBlockInstrsAt (liftModuleV2 opt) (liftFunctionV2 f) (liftWasmV2FuncPlan fp)
        (instrs.val.map liftInstrV2) ii.val (u32sToUInt32List holding.val)
        (body.val.map liftWasmV2Instr) pos.val = some (np.val, u32sToUInt32List nextHold.val)
  | 0, ii, pos, np, holding, nextHold, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_block_instrs_at] at h
      have hge : ii ≥ Slice.len instrs := by show (Slice.len instrs).val ≤ ii.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [checkBlockInstrsAt_unfold]; rw [show (instrs.val.map liftInstrV2)[ii.val]? = none by simp; omega]
  | n + 1, ii, pos, np, holding, nextHold, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_block_instrs_at] at h
      have hlt : ¬(ii ≥ Slice.len instrs) := by show ¬((Slice.len instrs).val ≤ ii.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨ins, hins, h⟩
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some pr1 =>
      rcases pr1 with ⟨npos, nhold⟩
      rcases ok_bind_elim h with ⟨ii1, hii1, hrec⟩
      have ⟨_, hg⟩ := slice_index_ok hins
      have hii1v : ii1.val = ii.val + 1 := uscalar_add_ok hii1
      have hih := check_block_instrs_at_refines opt f fp instrs body n ii1 npos np nhold nextHold (by omega) hrec
      rw [hii1v] at hih
      rw [checkBlockInstrsAt_unfold]
      rw [show (instrs.val.map liftInstrV2)[ii.val]? = some (liftInstrV2 ins) by simp [hg]]; dsimp only
      rw [check_one_ir_instr_refines opt f fp holding body pos npos ins nhold ho1]
      exact hih

private theorem loc_not_in_rest_refines (fp : RWFuncPlan) (params : Slice Std.U32) (li : Std.U32) :
    ∀ (n : Nat) (j : Std.Usize),
      params.val.length - j.val = n →
      magnetite_ir_v2.magnetite_v2_validator.wasm_val.loc_not_in_rest fp params li j = ok true →
      locNotInRest (liftWasmV2FuncPlan fp) (u32sToNatList params.val) (u32ToUInt32 li) j.val = true
  | 0, j, hn, _ => by
      rw [locNotInRest_unfold]; rw [show (u32sToNatList params.val)[j.val]? = none by simp [u32sToNatList]; omega]
  | n + 1, j, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.loc_not_in_rest] at h
      have hlt : ¬(j ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ j.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨p, hp, h⟩
      rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some lj =>
      by_cases heq : li = lj
      · simp [heq] at h
      · simp only [heq, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨j1, hj1, hrec⟩
        have ⟨_, hg⟩ := slice_index_ok hp
        have hj1v : j1.val = j.val + 1 := uscalar_add_ok hj1
        have hih := loc_not_in_rest_refines fp params li n j1 (by omega) hrec
        rw [hj1v] at hih
        have hne' : (u32ToUInt32 li != u32ToUInt32 lj) = true := by
          simp only [bne_iff_ne]; intro he; exact heq (u32ToUInt32_inj.mp he)
        rw [locNotInRest_unfold]; rw [show (u32sToNatList params.val)[j.val]? = some p.val by simp [u32sToNatList, hg]]; dsimp only
        simp only [val_loc_refines fp p lj ho, hne', ↓reduceIte]
        exact hih

private theorem block_params_distinct_locals_at_refines (fp : RWFuncPlan) (params : Slice Std.U32) :
    ∀ (n : Nat) (i : Std.Usize),
      params.val.length - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.wasm_val.block_params_distinct_locals_at fp params i = ok true →
      blockParamsDistinctLocalsAt (liftWasmV2FuncPlan fp) (u32sToNatList params.val) i.val = true
  | 0, i, hn, _ => by
      rw [blockParamsDistinctLocalsAt_unfold]; rw [show (u32sToNatList params.val)[i.val]? = none by simp [u32sToNatList]; omega]
  | n + 1, i, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.block_params_distinct_locals_at] at h
      have hlt : ¬(i ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ i.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨p, hp, h⟩
      rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some li =>
      rcases ok_bind_elim h with ⟨i1, hi1, h⟩
      rcases ok_bind_elim h with ⟨b1, hb1, h⟩
      cases b1 with
      | false => simp at h
      | true =>
          simp only [↓reduceIte] at h
          have ⟨_, hg⟩ := slice_index_ok hp
          have hi1v : i1.val = i.val + 1 := uscalar_add_ok hi1
          have hln := loc_not_in_rest_refines fp params li (params.val.length - i1.val) i1 rfl hb1
          have hih := block_params_distinct_locals_at_refines fp params n i1 (by omega) h
          rw [hi1v] at hln hih
          rw [blockParamsDistinctLocalsAt_unfold]
          rw [show (u32sToNatList params.val)[i.val]? = some p.val by simp [u32sToNatList, hg]]
          simp only [val_loc_refines fp p li ho, hln, hih, Bool.and_self]

private theorem check_edge_sets_rev_refines (body : Slice RWInstr) (fp : RWFuncPlan) (params : Slice Std.U32) :
    ∀ (rem : Nat) (pos np : Std.Usize) (rrem : Std.Usize),
      rrem.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_edge_sets_rev body pos fp params rrem = ok (some np) →
      checkEdgeSetsRev (body.val.map liftWasmV2Instr) pos.val (liftWasmV2FuncPlan fp)
        (u32sToNatList params.val) rem = some np.val
  | 0, pos, np, rrem, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_edge_sets_rev] at h
      have hz : rrem = 0#usize := UScalar.eq_of_val_eq (by change rrem.val = 0; omega)
      simp only [hz, ↓reduceIte, ok.injEq, Option.some.injEq] at h; subst h; rfl
  | rem + 1, pos, np, rrem, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_edge_sets_rev] at h
      have hnz : rrem ≠ 0#usize := fun hz => by
        have := congrArg UScalar.val hz; change rrem.val = 0 at this; omega
      simp only [hnz, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨idx, hidx, h⟩
      rcases ok_bind_elim h with ⟨p, hp, h⟩
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some pLoc =>
      rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some nextPos =>
      have hidxv : idx.val = rem := by have := (uscalar_sub_ok hidx).2; change idx.val = rrem.val - 1 at this; omega
      have ⟨_, hg⟩ := slice_index_ok hp
      rw [hidxv] at hg
      rw [checkEdgeSetsRev]
      simp only [u32sToNatList, List.getElem?_map, hg, Option.map_some]
      rw [val_loc_refines fp p pLoc ho1]; dsimp only; rw [expect_local_set_refines body pos nextPos pLoc ho2]
      exact check_edge_sets_rev_refines body fp params rem nextPos np idx hidxv h

private theorem check_edge_transfer_refines (f : magnetite_ir_v2.FunctionV2) (fp : RWFuncPlan)
    (holding : Slice Std.U32) (body : Slice RWInstr) (pos np : Std.Usize)
    (target : Std.U32) (args : Slice Std.U32) (expectedBrDepth : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_edge_transfer
      f fp holding body pos target args expectedBrDepth = ok (some np)) :
    checkEdgeTransfer (liftFunctionV2 f) (liftWasmV2FuncPlan fp) (u32sToUInt32List holding.val)
      (body.val.map liftWasmV2Instr) pos.val target.val (u32sToNatList args.val)
      (u32ToUInt32 expectedBrDepth) = some np.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_edge_transfer at h
  simp only [lift, bind_ok] at h
  split at h; · simp at h
  rcases ok_bind_elim h with ⟨tb, htb, h⟩
  have ⟨_, hgtb⟩ := vec_index_ok htb; rw [u32_cast_usize_val'] at hgtb
  split at h; · simp at h
  rename_i hlenEq
  have hlenEq' : (args.val.length != tb.params.val.length) = false := by
    cases hc : (Slice.len args == alloc.vec.Vec.len tb.params)
    · exfalso; apply hlenEq; simp [bne, hc]
    · have := congrArg UScalar.val (beq_iff_eq.mp hc); simpa [slice_len_val, vec_len_val] using this
  rcases ok_bind_elim h with ⟨bDist, hbDist, h⟩
  cases bDist with | false => simp at h | true =>
  simp only [↓reduceIte, vec_deref_ok] at h
  rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
  rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
  rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p3 =>
  rcases ok_bind_elim h with ⟨o4, ho4, h⟩; cases o4 with | none => simp at h | some p4 =>
  rcases expect_br_depth_refines body p4 np expectedBrDepth h with ⟨d, hdInstr, hdEq⟩
  unfold checkEdgeTransfer
  simp only [liftFunctionV2, List.getElem?_map, hgtb, Option.map_some, liftBlockV2,
    u32sToNatList, List.length_map, hlenEq', Bool.false_eq_true, ↓reduceIte]
  have hDist := block_params_distinct_locals_at_refines fp tb.params.deref tb.params.val.length 0#usize (by simp [alloc.vec.Vec.deref]) hbDist
  have hDist' : blockParamsDistinctLocalsAt (liftWasmV2FuncPlan fp) (tb.params.val.map (fun x => x.val)) 0 = true := by
    simpa [alloc.vec.Vec.deref, u32sToNatList] using hDist
  simp only [hDist', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hArgs := check_call_args_get_refines body fp holding args args.val.length pos p1 0#usize (by simp) ho1
  have h0u : (0#usize).val = 0 := rfl
  simp only [h0u, u32sToNatList] at hArgs
  have hES := check_edge_sets_rev_refines body fp tb.params.slice tb.params.val.length p1 p2 (alloc.vec.Vec.len tb.params) (by rfl) ho2
  simp only [vec_slice_val_eq, u32sToNatList] at hES
  simp only [hArgs, hES, u32ToUInt32_ofNat_val target,
    expect_i32_const_refines body p2 p3 target ho3]
  simp only [liftWasmV2FuncPlan, expect_local_set_refines body p3 p4 fp.pc_local ho4,
    hdInstr, hdEq, beq_self_eq_true, ↓reduceIte]

private theorem init_block_holding_at_refines (fp : RWFuncPlan) (params : Slice Std.U32) :
    ∀ (n : Nat) (pi : Std.Usize) (holding res : alloc.vec.Vec Std.U32),
      params.val.length - pi.val = n →
      magnetite_ir_v2.magnetite_v2_validator.wasm_val.init_block_holding_at fp params pi holding = ok (some res) →
      initBlockHoldingAt (liftWasmV2FuncPlan fp) (u32sToNatList params.val) pi.val
        (u32sToUInt32List holding.val) = some (u32sToUInt32List res.val)
  | 0, pi, holding, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.init_block_holding_at] at h
      have hge : pi ≥ Slice.len params := by show (Slice.len params).val ≤ pi.val; rw [slice_len_val]; omega
      simp only [hge, ↓reduceIte, ok.injEq, Option.some.injEq] at h; cases h
      rw [initBlockHoldingAt_unfold]; rw [show (u32sToNatList params.val)[pi.val]? = none by simp [u32sToNatList]; omega]
  | n + 1, pi, holding, res, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.init_block_holding_at] at h
      have hlt : ¬(pi ≥ Slice.len params) := by show ¬((Slice.len params).val ≤ pi.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨p, hp, h⟩
      rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some loc =>
      simp only [lift, bind_ok] at h
      split at h; · simp at h
      rcases ok_bind_elim h with ⟨cur, hcur, h⟩
      unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.NO_VAL at h
      split at h; · simp at h
      rename_i hneNv
      rcases ok_bind_elim h with ⟨⟨_, back⟩, him, h⟩
      rcases ok_bind_elim h with ⟨pi1, hpi1, hrec⟩
      have ⟨_, hgp⟩ := slice_index_ok hp
      have ⟨_, hgc⟩ := vec_index_ok hcur; rw [u32_cast_usize_val'] at hgc
      have ⟨_, _, hBack⟩ := vec_index_mut_ok him
      have hSet := hBack p; rw [u32_cast_usize_val'] at hSet
      have hpi1v : pi1.val = pi.val + 1 := uscalar_add_ok hpi1
      have hih := init_block_holding_at_refines fp params n pi1 (back p) res (by omega) hrec
      rw [hpi1v, hSet] at hih
      have hneNv' : (u32ToUInt32 cur != noVal) = false := by
        have hEq : cur.val = 4294967295 := uscalar_bne_false hneNv
        rw [show u32ToUInt32 cur = noVal from UInt32.toNat_inj.mp (by simpa [u32ToUInt32_toNat, noVal] using hEq)]
        exact bne_self_eq_false _
      rw [initBlockHoldingAt_unfold]
      rw [show (u32sToNatList params.val)[pi.val]? = some p.val by simp [u32sToNatList, hgp]]; dsimp only
      simp only [val_loc_refines fp p loc ho, u32sToUInt32List, List.getElem?_map, u32ToUInt32_toNat, hgc, Option.map_some,
        hneNv', Bool.false_eq_true, ↓reduceIte, u32ToUInt32_ofNat_val p]
      simpa [u32sToUInt32List, List.map_set] using hih

private theorem check_block_refines (opt : magnetite_ir_v2.ModuleV2)
    (f : magnetite_ir_v2.FunctionV2) (fp : RWFuncPlan) (body : Slice RWInstr)
    (pos np blkIdx numBlocks : Std.Usize) (blk : magnetite_ir_v2.BlockV2)
    (hNumB : numBlocks.val < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_block
      opt f fp body pos blkIdx blk numBlocks = ok (some np)) :
    checkBlock (liftModuleV2 opt) (liftFunctionV2 f) (liftWasmV2FuncPlan fp)
      (body.val.map liftWasmV2Instr) pos.val blkIdx.val (liftBlockV2 blk) numBlocks.val = some np.val := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_block at h
  split at h; · simp at h
  rename_i hblkLt
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨vRep, hvRep, h⟩
  rcases ok_bind_elim h with ⟨o0, ho0, h⟩; cases o0 with | none => simp at h | some hold0 =>
  rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some pr1 =>
  rcases pr1 with ⟨p1, hold1⟩
  have hRepV : vRep.val = List.replicate (UScalar.cast .Usize fp.pc_local).val magnetite_ir_v2.magnetite_v2_validator.wasm_val.NO_VAL :=
    vec_from_elem_ok (cl := core.clone.CloneU32) rfl hvRep
  have hRepEq : u32sToUInt32List vRep.val = List.replicate (u32ToUInt32 fp.pc_local).toNat noVal := by
    rw [hRepV, u32_cast_usize_val']
    simp [u32sToUInt32List, u32ToUInt32_toNat, List.map_replicate]
    by_cases hpc0 : fp.pc_local.val = 0
    · exact Or.inl hpc0
    · refine Or.inr (UInt32.toNat_inj.mp ?_)
      simp only [magnetite_ir_v2.magnetite_v2_validator.wasm_val.NO_VAL, core.num.U32.MAX, noVal, u32ToUInt32_toNat]
      rfl
  have hInit := init_block_holding_at_refines fp blk.params.deref blk.params.val.length 0#usize vRep hold0 (by simp [alloc.vec.Vec.deref]) ho0
  have hInitD : initBlockHoldingAt (liftWasmV2FuncPlan fp) (u32sToNatList blk.params.val) 0
      (List.replicate (u32ToUInt32 fp.pc_local).toNat noVal) = some (u32sToUInt32List hold0.val) := by
    simpa [hRepEq, alloc.vec.Vec.deref] using hInit
  have hInstrs := check_block_instrs_at_refines opt f fp blk.instrs.deref body blk.instrs.val.length 0#usize pos p1 hold0 hold1 (by simp [alloc.vec.Vec.deref]) ho1
  have hInstrsD : checkBlockInstrsAt (liftModuleV2 opt) (liftFunctionV2 f) (liftWasmV2FuncPlan fp)
      (blk.instrs.val.map liftInstrV2) 0 (u32sToUInt32List hold0.val)
      (body.val.map liftWasmV2Instr) pos.val = some (p1.val, u32sToUInt32List hold1.val) := by
    simpa [alloc.vec.Vec.deref] using hInstrs
  unfold checkBlock
  simp only [show ¬(blkIdx.val ≥ numBlocks.val) from hblkLt, ↓reduceIte, liftBlockV2]
  change (match initBlockHoldingAt (liftWasmV2FuncPlan fp) (u32sToNatList blk.params.val) 0
    (List.replicate (u32ToUInt32 fp.pc_local).toNat noVal) with | none => none | some h0 => _) = _
  rw [hInitD]; dsimp only
  rw [hInstrsD]; dsimp only
  cases ht : blk.term <;> simp only [ht, liftTermV2] at h ⊢
  · -- Jump
    rename_i target args
    rcases ok_bind_elim h with ⟨d1, hd1, h⟩
    rcases ok_bind_elim h with ⟨d2, hd2, h⟩
    have hd1v : d1.val = numBlocks.val - 1 := (uscalar_sub_ok hd1).2
    have hd2v : d2.val = numBlocks.val - 1 - blkIdx.val := by have := (uscalar_sub_ok hd2).2; omega
    have hdepth : u32ToUInt32 (UScalar.cast .U32 d2) = UInt32.ofNat (numBlocks.val - 1 - blkIdx.val) :=
      u32ToUInt32_usize_cast_eq (by omega) |>.trans (by rw [hd2v])
    rw [← hdepth]
    simpa [alloc.vec.Vec.deref] using check_edge_transfer_refines f fp hold1.deref body p1 np target args.deref (UScalar.cast .U32 d2) h
  · -- BrIf
    rename_i cond tt ta et ea
    simp only [uncurry_apply_pair] at h
    split at h; · simp at h
    rcases ok_bind_elim h with ⟨oC, hoC, h⟩; cases oC with | none => simp at h | some cLoc =>
    rcases ok_bind_elim h with ⟨d1, hd1, h⟩
    rcases ok_bind_elim h with ⟨cTy, hcTy, h⟩
    rcases ok_bind_elim h with ⟨c64, hc64, h⟩
    rw [int_ty_is_64_refines] at hc64; simp only [ok.injEq] at hc64; subst hc64
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
    rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p3 =>
    rcases ok_bind_elim h with ⟨o4, ho4, h⟩; cases o4 with | none => simp at h | some p4 =>
    rcases ok_bind_elim h with ⟨o5, ho5, h⟩; cases o5 with | none => simp at h | some p5 =>
    rcases ok_bind_elim h with ⟨o6, ho6, h⟩; cases o6 with | none => simp at h | some p6 =>
    have ⟨_, hgcTy⟩ := vec_index_ok hcTy; rw [u32_cast_usize_val'] at hgcTy
    have hd1v : d1.val = numBlocks.val - blkIdx.val := (uscalar_sub_ok hd1).2
    have hdepth : u32ToUInt32 (UScalar.cast .U32 d1) = UInt32.ofNat (numBlocks.val - blkIdx.val) :=
      u32ToUInt32_usize_cast_eq (by omega) |>.trans (by rw [hd1v])
    rw [vec_deref_eq] at hoC
    have hcH := check_holding_refines hold1.slice fp cond cLoc hoC
    rw [vec_slice_val_eq] at hcH
    rw [vec_deref_eq (v := hold1), vec_deref_eq (v := ta)] at ho4
    rw [vec_deref_eq (v := hold1), vec_deref_eq (v := ea)] at ho6
    have hET1 := check_edge_transfer_refines f fp hold1.slice body p3 p4 tt ta.slice _ ho4
    have hET2 := check_edge_transfer_refines f fp hold1.slice body p5 p6 et ea.slice _ ho6
    simp only [vec_slice_val_eq, liftFunctionV2] at hET1 hET2
    have hCond := expect_br_if_cond_refines body p1 p2 (liftIntTy cTy).is64 cLoc ho2
    rw [hcH]
    simp only [liftFunctionV2, List.getElem?_map, hgcTy, Option.map_some]
    cases h64 : (liftIntTy cTy).is64 with
    | true =>
        simp only [h64, ↓reduceIte] at hCond ⊢
        cases hlg : expectLocalGet (body.val.map liftWasmV2Instr) p1.val (u32ToUInt32 cLoc) with
        | none => simp [hlg] at hCond
        | some p2a =>
            simp only [hlg] at hCond
            cases hlc : expectI64Const (body.val.map liftWasmV2Instr) p2a 0 with
            | none => simp [hlc] at hCond
            | some pc0 =>
                simp only [hlc] at hCond
                cases hln : expectInstr (body.val.map liftWasmV2Instr) pc0 with
                | none => simp [hln] at hCond
                | some pr =>
                    rcases pr with ⟨ins, p2'⟩
                    simp only [hln] at hCond
                    cases ins <;> simp at hCond
                    subst hCond
                    simp only [hlc, hln, expect_if_empty_refines body p2 p3 ho3, ← hdepth,
                      hET1, expect_else_refines body p4 p5 ho5, hET2,
                      expect_end_refines body p6 np h]
    | false =>
        simp only [h64, Bool.false_eq_true, ↓reduceIte] at hCond ⊢
        cases hlg : expectLocalGet (body.val.map liftWasmV2Instr) p1.val (u32ToUInt32 cLoc) with
        | none => simp [hlg] at hCond
        | some p2a =>
            simp only [hlg, Option.some.injEq] at hCond; subst hCond
            simp only [expect_if_empty_refines body p2 p3 ho3, ← hdepth,
              hET1, expect_else_refines body p4 p5 ho5, hET2,
              expect_end_refines body p6 np h]
  · -- Return
    rename_i val
    rcases ok_bind_elim h with ⟨oV, hoV, h⟩; cases oV with | none => simp at h | some vLoc =>
    rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
    rw [vec_deref_eq] at hoV
    have hvH := check_holding_refines hold1.slice fp val vLoc hoV
    rw [vec_slice_val_eq] at hvH
    simp only [hvH,
      expect_local_get_refines body p1 p2 vLoc ho2,
      expect_return_refines body p2 np h]
  · -- Trap
    rw [expect_unreachable_refines body p1 np h]

private theorem check_blocks_at_refines (opt : magnetite_ir_v2.ModuleV2)
    (f : magnetite_ir_v2.FunctionV2) (fp : RWFuncPlan) (body : Slice RWInstr) :
    ∀ (n : Nat) (pos np bk numBlocks : Std.Usize),
      numBlocks.val = f.blocks.val.length →
      numBlocks.val < 4294967296 →
      numBlocks.val - bk.val = n →
      magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_blocks_at
        opt f fp body pos bk numBlocks = ok (some np) →
      checkBlocksAt (liftModuleV2 opt) (liftFunctionV2 f) (liftWasmV2FuncPlan fp)
        (body.val.map liftWasmV2Instr) pos.val bk.val numBlocks.val = some np.val
  | 0, pos, np, bk, numBlocks, hBLen, hNumB, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_blocks_at] at h
      have hge : bk ≥ numBlocks := by show numBlocks.val ≤ bk.val; omega
      simp only [hge, ↓reduceIte, ok.injEq, Option.some.injEq] at h; cases h
      rw [checkBlocksAt_unfold]; simp [show bk.val ≥ numBlocks.val by omega]
  | n + 1, pos, np, bk, numBlocks, hBLen, hNumB, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_blocks_at] at h
      have hlt : ¬(bk ≥ numBlocks) := by show ¬(numBlocks.val ≤ bk.val); omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
      rcases ok_bind_elim h with ⟨blk, hblk, h⟩
      rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
      rcases ok_bind_elim h with ⟨bk1, hbk1, hrec⟩
      have ⟨_, hg⟩ := vec_index_ok hblk
      have hbk1v : bk1.val = bk.val + 1 := uscalar_add_ok hbk1
      have hih := check_blocks_at_refines opt f fp body n p2 np bk1 numBlocks hBLen hNumB (by omega) hrec
      rw [hbk1v] at hih
      rw [checkBlocksAt_unfold]
      have hbi : (liftFunctionV2 f).blocks[bk.val]? = some (liftBlockV2 blk) := by simp [liftFunctionV2, hg]
      simp only [show ¬(bk.val ≥ numBlocks.val) by omega, ↓reduceIte,
        expect_end_refines body pos p1 ho1, hbi,
        check_block_refines opt f fp body p1 p2 bk numBlocks blk hNumB ho2]
      exact hih

private theorem func_local_type_refines (f : magnetite_ir_v2.FunctionV2) (extra : Slice RWValType)
    (loc : Std.U32) (vt : RWValType)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.func_local_type f extra loc = ok (some vt)) :
    funcLocalType (liftFunctionV2 f) (extra.val.map liftWasmV2ValType) (u32ToUInt32 loc) =
      some (liftWasmV2ValType vt) := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.func_local_type at h
  simp only [lift, bind_ok] at h
  unfold funcLocalType
  simp only [u32ToUInt32_toNat, liftFunctionV2]
  by_cases hlt : (UScalar.cast .Usize loc) < (UScalar.cast .Usize f.param_count)
  · have hlt' : loc.val < f.param_count.val := by
      have : (UScalar.cast .Usize loc).val < (UScalar.cast .Usize f.param_count).val := hlt
      rw [u32_cast_usize_val', u32_cast_usize_val'] at this; exact this
    simp only [hlt, ↓reduceIte, hlt'] at h ⊢
    rcases ok_bind_elim h with ⟨bE, hbE, h⟩
    rw [vec_is_empty_ok] at hbE; simp only [ok.injEq] at hbE; subst hbE
    cases hbe : f.blocks.val.isEmpty with
    | true => simp [hbe] at h
    | false =>
        simp only [hbe, Bool.false_eq_true, ↓reduceIte] at h
        rcases ok_bind_elim h with ⟨b0, hb0, h⟩
        have ⟨_, hgb0⟩ := vec_index_ok hb0
        have h0u : (0#usize).val = 0 := rfl
        rw [h0u] at hgb0
        simp only [List.getElem?_map, hgb0, Option.map_some, liftBlockV2]
        split at h; · simp at h
        rcases ok_bind_elim h with ⟨pid, hpid, h⟩
        split at h; · simp at h
        rcases ok_bind_elim h with ⟨ty, hty, h⟩
        have ⟨_, hgpid⟩ := vec_index_ok hpid; rw [u32_cast_usize_val'] at hgpid
        have ⟨_, hgty⟩ := vec_index_ok hty; rw [u32_cast_usize_val'] at hgty
        simp only [u32sToNatList, List.getElem?_map, hgpid, Option.map_some, hgty]
        rw [wasm_val_type_refines] at h; simp only [bind_ok, ok.injEq, Option.some.injEq] at h; subst h; cases ty <;> rfl
  · have hge' : ¬(loc.val < f.param_count.val) := by
      intro hc; apply hlt
      show (UScalar.cast .Usize loc).val < (UScalar.cast .Usize f.param_count).val
      rw [u32_cast_usize_val', u32_cast_usize_val']; exact hc
    simp only [hlt, ↓reduceIte, hge'] at h ⊢
    rcases ok_bind_elim h with ⟨ei, hei, h⟩
    have heiv : ei.val = loc.val - f.param_count.val := by
      have := (uscalar_sub_ok hei).2; rw [u32_cast_usize_val', u32_cast_usize_val'] at this; exact this
    split at h; · simp at h
    rcases ok_bind_elim h with ⟨v1, hv1, h⟩
    simp only [ok.injEq, Option.some.injEq] at h; subst h
    have ⟨_, hg⟩ := slice_index_ok hv1; rw [heiv] at hg
    simp [List.getElem?_map, hg]

private theorem local_has_type_refines (f : magnetite_ir_v2.FunctionV2) (extra : Slice RWValType)
    (loc : Std.U32) (expected : RWValType)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.local_has_type f extra loc expected = ok true) :
    localHasType (liftFunctionV2 f) (extra.val.map liftWasmV2ValType) (u32ToUInt32 loc)
      (liftWasmV2ValType expected) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.local_has_type at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some vt =>
  dsimp only at h; rw [rwvt_eq_spec] at h; simp only [ok.injEq, rwvtEqBool_eq_true_iff] at h; subst h
  unfold localHasType
  rw [func_local_type_refines f extra loc vt ho]; simp

private theorem check_val_locals_at_refines (f : magnetite_ir_v2.FunctionV2) (fp : RWFuncPlan)
    (extra : Slice RWValType) :
    ∀ (n : Nat) (v : Std.Usize),
      f.value_types.val.length - v.val = n →
      magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_val_locals_at f fp extra v = ok true →
      checkValLocalsAt (liftFunctionV2 f) (liftWasmV2FuncPlan fp) (extra.val.map liftWasmV2ValType) v.val = true
  | 0, v, hn, _ => by
      rw [checkValLocalsAt_unfold]; simp [liftFunctionV2, show v.val ≥ f.value_types.val.length by omega]
  | n + 1, v, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_val_locals_at] at h
      have hlt : ¬(v ≥ alloc.vec.Vec.len f.value_types) := by
        show ¬((alloc.vec.Vec.len f.value_types).val ≤ v.val); rw [vec_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨loc, hloc, h⟩
      split at h; · simp at h
      rename_i hlocLt
      rcases ok_bind_elim h with ⟨ty, hty, h⟩
      rcases ok_bind_elim h with ⟨wt, hwt, h⟩
      rcases ok_bind_elim h with ⟨bTy, hbTy, h⟩
      cases bTy with | false => simp at h | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨v1, hv1, hrec⟩
      have ⟨_, hgloc⟩ := vec_index_ok hloc
      have ⟨_, hgty⟩ := vec_index_ok hty
      have hv1v : v1.val = v.val + 1 := uscalar_add_ok hv1
      have hih := check_val_locals_at_refines f fp extra n v1 (by omega) hrec
      rw [hv1v] at hih
      have hlht := local_has_type_refines f extra loc wt hbTy
      rw [wasm_val_type_lift ty wt hwt] at hlht
      have hlocLt' : ¬(u32ToUInt32 loc ≥ (liftWasmV2FuncPlan fp).pcLocal) := by
        intro hc; apply hlocLt
        show fp.pc_local.val ≤ loc.val
        exact hc
      rw [checkValLocalsAt_unfold]
      simp only [show ¬(v.val ≥ (liftFunctionV2 f).valueTypes.length) by simp [liftFunctionV2]; omega, ↓reduceIte]
      have hgL : (liftWasmV2FuncPlan fp).valLocals[v.val]? = some (u32ToUInt32 loc) := by
        simp [liftWasmV2FuncPlan, u32sToUInt32List, hgloc]
      have hgT : (liftFunctionV2 f).valueTypes[v.val]? = some (liftIntTy ty) := by
        simp [liftFunctionV2, hgty]
      simp only [hgL, hgT, hlocLt', hlht, ↓reduceIte]
      exact hih

private theorem check_entry_param_locs_at_refines (f : magnetite_ir_v2.FunctionV2) (fp : RWFuncPlan) :
    ∀ (n : Nat) (pi pc : Std.Usize),
      pc.val < 4294967296 →
      pc.val - pi.val = n →
      magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_entry_param_locs_at f fp pi pc = ok true →
      checkEntryParamLocsAt (liftFunctionV2 f) (liftWasmV2FuncPlan fp) pi.val pc.val = true
  | 0, pi, pc, _, hn, _ => by
      rw [checkEntryParamLocsAt_unfold]; simp [show pi.val ≥ pc.val by omega]
  | n + 1, pi, pc, hpcB, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_entry_param_locs_at] at h
      have hlt : ¬(pi ≥ pc) := by show ¬(pc.val ≤ pi.val); omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨b0, hb0, h⟩
      rcases ok_bind_elim h with ⟨pid, hpid, h⟩
      simp only [lift, bind_ok] at h
      split at h; · simp at h
      rcases ok_bind_elim h with ⟨loc, hloc, h⟩
      split at h; · simp at h
      rename_i hlocEq
      rcases ok_bind_elim h with ⟨pi1, hpi1, hrec⟩
      have ⟨_, hgb0⟩ := vec_index_ok hb0
      have h0u : (0#usize).val = 0 := rfl; rw [h0u] at hgb0
      have ⟨_, hgpid⟩ := vec_index_ok hpid
      have ⟨_, hgloc⟩ := vec_index_ok hloc; rw [u32_cast_usize_val'] at hgloc
      have hpi1v : pi1.val = pi.val + 1 := uscalar_add_ok hpi1
      have hlocEqv : loc.val = pi.val := by
        have := uscalar_bne_false hlocEq
        rw [uscalar_usize_cast_u32_val (by omega)] at this; exact this
      have hih := check_entry_param_locs_at_refines f fp n pi1 pc hpcB (by omega) hrec
      rw [hpi1v] at hih
      rw [checkEntryParamLocsAt_unfold]
      simp only [liftFunctionV2, liftBlockV2, liftWasmV2FuncPlan,
        show ¬(pi.val ≥ pc.val) by omega, ↓reduceIte,
        List.getElem?_map, hgb0, Option.map_some, u32sToNatList, hgpid,
        u32sToUInt32List, hgloc, u32ToUInt32_toNat, hlocEqv, bne_self_eq_false, Bool.false_eq_true]
      exact hih

private theorem check_entry_param_masks_at_refines (f : magnetite_ir_v2.FunctionV2) (body : Slice RWInstr) :
    ∀ (n : Nat) (pos np k pc : Std.Usize),
      pc.val < 4294967296 →
      pc.val - k.val = n →
      magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_entry_param_masks_at f body pos k pc = ok (some np) →
      checkEntryParamMasksAt (liftFunctionV2 f) (body.val.map liftWasmV2Instr) pos.val k.val pc.val = some np.val
  | 0, pos, np, k, pc, hpcB, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_entry_param_masks_at] at h
      have hge : k ≥ pc := by show pc.val ≤ k.val; omega
      simp only [hge, ↓reduceIte, ok.injEq, Option.some.injEq] at h; cases h
      rw [checkEntryParamMasksAt_unfold]; simp [show k.val ≥ pc.val by omega]
  | n + 1, pos, np, k, pc, hpcB, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_entry_param_masks_at] at h
      have hlt : ¬(k ≥ pc) := by show ¬(pc.val ≤ k.val); omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨b0, hb0, h⟩
      rcases ok_bind_elim h with ⟨pid, hpid, h⟩
      simp only [lift, bind_ok] at h
      split at h; · simp at h
      rcases ok_bind_elim h with ⟨pTy, hpTy, h⟩
      rcases ok_bind_elim h with ⟨b64, hb64, h⟩
      rw [int_ty_is_64_refines] at hb64; simp only [ok.injEq] at hb64; subst hb64
      have ⟨_, hgb0⟩ := vec_index_ok hb0; have h0u : (0#usize).val = 0 := rfl; rw [h0u] at hgb0
      have ⟨_, hgpid⟩ := vec_index_ok hpid
      have ⟨_, hgpTy⟩ := vec_index_ok hpTy; rw [u32_cast_usize_val'] at hgpTy
      rw [checkEntryParamMasksAt_unfold]
      simp only [liftFunctionV2, liftBlockV2, show ¬(k.val ≥ pc.val) by omega, ↓reduceIte,
        List.getElem?_map, hgb0, Option.map_some, u32sToNatList, hgpid, hgpTy]
      have hRec : ∀ (nextPos : Std.Usize),
          (do
            let k1 ← k + 1#usize
            magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_entry_param_masks_at f body nextPos k1 pc) =
            ok (some np) →
          checkEntryParamMasksAt (liftFunctionV2 f) (body.val.map liftWasmV2Instr) nextPos.val (k.val + 1) pc.val =
            some np.val := by
        intro nextPos hR
        rcases ok_bind_elim hR with ⟨k1, hk1, hrec⟩
        have hk1v : k1.val = k.val + 1 := uscalar_add_ok hk1
        have hih := check_entry_param_masks_at_refines f body n nextPos np k1 pc hpcB (by omega) hrec
        rw [hk1v] at hih; exact hih
      cases h64 : (liftIntTy pTy).is64 with
      | true =>
          simp only [h64, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.false_and] at h ⊢
          exact hRec pos h
      | false =>
          simp only [h64, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at h ⊢
          rcases ok_bind_elim h with ⟨wb, hwb, h⟩
          have hwbEq := int_ty_bit_width_refines pTy wb hwb
          by_cases hlt32 : wb < 32#u32
          · simp only [hlt32, ↓reduceIte] at h
            rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
            rcases ok_bind_elim h with ⟨m64, hm64, h⟩
            rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
            rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some nextPos =>
            have hlocEq : u32ToUInt32 (UScalar.cast .U32 k) = UInt32.ofNat k.val :=
              u32ToUInt32_usize_cast_eq (by omega)
            have hmEq : u32ToUInt32 (UScalar.cast .U32 m64) = (liftIntTy pTy).mask.toUInt32 := by
              rw [← u64ToUInt64_toUInt32_eq, int_ty_mask_refines pTy m64 hm64]
            simp only [← hwbEq, show wb.val < 32 from hlt32, ← hlocEq, ← hmEq,
              expect_local_get_refines body pos p1 _ ho1,
              expect_i32_mask_refines body p1 p2 _ ho2,
              expect_local_set_refines body p2 nextPos _ ho3]
            exact hRec nextPos h
          · simp only [hlt32, ↓reduceIte] at h
            simp only [← hwbEq, show ¬(wb.val < 32) from hlt32]
            exact hRec pos h

private theorem check_open_blocks_at_refines (body : Slice RWInstr) :
    ∀ (rem : Nat) (pos np rrem : Std.Usize),
      rrem.val = rem →
      magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_open_blocks_at body pos rrem = ok (some np) →
      checkOpenBlocksAt (body.val.map liftWasmV2Instr) pos.val rem = some np.val
  | 0, pos, np, rrem, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_open_blocks_at] at h
      have hz : rrem = 0#usize := UScalar.eq_of_val_eq (by change rrem.val = 0; omega)
      simp only [hz, ↓reduceIte, ok.injEq, Option.some.injEq] at h; subst h; rfl
  | rem + 1, pos, np, rrem, hrem, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_open_blocks_at] at h
      have hnz : rrem ≠ 0#usize := fun hz => by
        have := congrArg UScalar.val hz; change rrem.val = 0 at this; omega
      simp only [hnz, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some pr =>
      rcases pr with ⟨ins, p1⟩; simp only [uncurry_apply_pair] at h
      cases ins <;> simp at h
      rename_i bt; cases bt <;> simp at h
      rcases ok_bind_elim h with ⟨r1, hr1, hrec⟩
      have hr1v : r1.val = rem := by have := (uscalar_sub_ok hr1).2; change r1.val = rrem.val - 1 at this; omega
      rw [checkOpenBlocksAt, expect_instr_refines body pos p1 _ ho]
      exact check_open_blocks_at_refines body rem p1 np r1 hr1v hrec

private theorem check_br_table_labels_at_refines (labels : Slice Std.U32) :
    ∀ (n : Nat) (li : Std.Usize),
      labels.val.length < 4294967296 →
      labels.val.length - li.val = n →
      magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_br_table_labels_at labels li = ok true →
      checkBrTableLabelsAt (u32sToUInt32List labels.val) li.val = true
  | 0, li, hB, hn, _ => by
      rw [checkBrTableLabelsAt_unfold]; rw [show (u32sToUInt32List labels.val)[li.val]? = none by simp [u32sToUInt32List]; omega]
  | n + 1, li, hB, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_br_table_labels_at] at h
      have hlt : ¬(li ≥ Slice.len labels) := by show ¬((Slice.len labels).val ≤ li.val); rw [slice_len_val]; omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨lbl, hlbl, h⟩
      simp only [lift, bind_ok] at h
      split at h; · simp at h
      rename_i hEq
      rcases ok_bind_elim h with ⟨li1, hli1, hrec⟩
      have ⟨_, hg⟩ := slice_index_ok hlbl
      have hli1v : li1.val = li.val + 1 := uscalar_add_ok hli1
      have hlblEqv : lbl.val = li.val := by
        have := uscalar_bne_false hEq
        rw [uscalar_usize_cast_u32_val (by omega)] at this; exact this
      have hih := check_br_table_labels_at_refines labels n li1 hB (by omega) hrec
      rw [hli1v] at hih
      rw [checkBrTableLabelsAt_unfold]
      rw [show (u32sToUInt32List labels.val)[li.val]? = some (u32ToUInt32 lbl) by simp [u32sToUInt32List, hg]]
      simp only [u32ToUInt32_toNat, hlblEqv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact hih

private theorem expect_br_table_dispatch_refines (body : Slice RWInstr) (pos np numBlocks : Std.Usize)
    (hNumB : numBlocks.val < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_br_table_dispatch body pos numBlocks = ok (some np)) :
    ∃ (labels : List UInt32) (dfl : UInt32),
      expectInstr (body.val.map liftWasmV2Instr) pos.val = some (.brTable labels dfl, np.val) ∧
      labels.length = numBlocks.val ∧
      dfl.toNat = numBlocks.val - 1 ∧
      checkBrTableLabelsAt labels 0 = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.expect_br_table_dispatch at h
  by_cases h0 : numBlocks = 0#usize
  · simp [h0] at h
  simp only [h0, ↓reduceIte] at h
  rcases ok_bind_elim h with ⟨o, ho, h⟩; cases o with | none => simp at h | some pr =>
  rcases pr with ⟨ins, p1⟩; simp only [uncurry_apply_pair] at h
  cases ins <;> simp at h
  rename_i labels dfl
  have hLabelsLen : alloc.vec.Vec.len labels = numBlocks := by
    by_contra hne; simp [hne] at h
  simp only [hLabelsLen, ↓reduceIte] at h
  rcases ok_bind_elim h with ⟨nb1, hnb1, h⟩
  simp only [lift, bind_ok] at h
  have hDflEq : dfl = UScalar.cast .U32 nb1 := by
    by_contra hne; simp [hne] at h
  simp only [hDflEq, ↓reduceIte] at h
  rcases ok_bind_elim h with ⟨bBT, hbBT, h⟩
  cases bBT with | false => simp at h | true =>
  have hnp := ok_some_eq h; subst hnp
  have hLabelsLenv : labels.val.length = numBlocks.val := by
    have := congrArg UScalar.val hLabelsLen; simpa [vec_len_val] using this
  have hnb1v : nb1.val = numBlocks.val - 1 := (uscalar_sub_ok hnb1).2
  have hDflEqv : dfl.val = numBlocks.val - 1 := by
    have := congrArg UScalar.val hDflEq
    rw [uscalar_usize_cast_u32_val (by omega), hnb1v] at this; exact this
  rw [vec_deref_eq] at hbBT
  have hBT := check_br_table_labels_at_refines labels.slice labels.val.length 0#usize
    (by simp only [vec_slice_val_eq, hLabelsLenv]; exact hNumB) (by simp) hbBT
  have h0u : (0#usize).val = 0 := rfl
  simp only [vec_slice_val_eq, h0u] at hBT
  exact ⟨u32sToUInt32List labels.val, u32ToUInt32 dfl,
    expect_instr_refines body pos p1 (.BrTable labels dfl) ho,
    by simpa [u32sToUInt32List] using hLabelsLenv,
    by simpa [u32ToUInt32_toNat] using hDflEqv,
    hBT⟩

private theorem check_function_bool_refines (opt : magnetite_ir_v2.ModuleV2)
    (f : magnetite_ir_v2.FunctionV2) (fp : RWFuncPlan) (cb : RWCodeBody)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_function_bool opt f fp cb = ok true) :
    checkFunctionBool (liftModuleV2 opt) (liftFunctionV2 f) (liftWasmV2FuncPlan fp) (liftWasmV2CodeBody cb) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_function_bool at h
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.NO_VAL at h
  by_cases hNB0 : alloc.vec.Vec.len f.blocks = 0#usize
  · simp [hNB0] at h
  simp only [hNB0, ↓reduceIte, lift, bind_ok] at h
  by_cases hNBB : alloc.vec.Vec.len f.blocks ≥ UScalar.cast .Usize core.num.U32.MAX
  · simp [hNBB] at h
  simp only [hNBB, ↓reduceIte] at h
  by_cases hVTB : alloc.vec.Vec.len f.value_types ≥ UScalar.cast .Usize core.num.U32.MAX
  · simp [hVTB] at h
  simp only [hVTB, ↓reduceIte] at h
  rcases ok_bind_elim h with ⟨oEx, hoEx, h⟩; cases oEx with | none => simp at h | some extra =>
  rcases ok_bind_elim h with ⟨bEmp, hbEmp, h⟩
  rw [vec_is_empty_ok] at hbEmp; simp only [ok.injEq] at hbEmp; subst hbEmp
  cases hEmp : extra.val.isEmpty with
  | true => simp [hEmp] at h
  | false =>
      simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at h
      cases oTot : Usize.checked_add (UScalar.cast .Usize f.param_count) (alloc.vec.Vec.len extra) with
      | none => simp [oTot] at h
      | some tot =>
      have hoTot : Usize.checked_add (UScalar.cast .Usize f.param_count) (alloc.vec.Vec.len extra) = some tot := oTot
      simp only [oTot] at h
      by_cases hTotB : tot > UScalar.cast .Usize core.num.U32.MAX
      · simp [hTotB] at h
      simp only [hTotB, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨t1, ht1, h⟩
      split at h; · simp at h
      rename_i hPcEq
      rcases ok_bind_elim h with ⟨bPcTy, hbPcTy, h⟩
      cases bPcTy with | false => simp at h | true =>
      simp only [↓reduceIte] at h
      split at h; · simp at h
      rename_i hVLLen
      rcases ok_bind_elim h with ⟨bVL, hbVL, h⟩
      cases bVL with | false => simp at h | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨bEP, hbEP, h⟩
      cases bEP with | false => simp at h | true =>
      simp only [↓reduceIte, vec_deref_ok] at h
      rcases ok_bind_elim h with ⟨o1, ho1, h⟩; cases o1 with | none => simp at h | some p1 =>
      rcases ok_bind_elim h with ⟨o2, ho2, h⟩; cases o2 with | none => simp at h | some p2 =>
      rcases ok_bind_elim h with ⟨o3, ho3, h⟩; cases o3 with | none => simp at h | some p3 =>
      rcases ok_bind_elim h with ⟨o4, ho4, h⟩; cases o4 with | none => simp at h | some p4 =>
      rcases ok_bind_elim h with ⟨o5, ho5, h⟩; cases o5 with | none => simp at h | some p5 =>
      rcases ok_bind_elim h with ⟨o6, ho6, h⟩; cases o6 with | none => simp at h | some p6 =>
      rcases ok_bind_elim h with ⟨o7, ho7, h⟩; cases o7 with | none => simp at h | some p7 =>
      rcases ok_bind_elim h with ⟨o8, ho8, h⟩; cases o8 with | none => simp at h | some p8 =>
      rcases ok_bind_elim h with ⟨o9, ho9, h⟩; cases o9 with | none => simp at h | some p9 =>
      rcases ok_bind_elim h with ⟨o10, ho10, h⟩; cases o10 with | none => simp at h | some p10 =>
      have hEndLen : p10.val = cb.body.val.length := by
        have := congrArg UScalar.val (of_decide_eq_true (by simpa [ok.injEq] using h))
        simpa [vec_len_val] using this
      have hNB0v : f.blocks.val.length ≠ 0 := fun hz => hNB0 (UScalar.eq_of_val_eq hz)
      have hVTBv : ¬(f.value_types.val.length ≥ noVal.toNat) := by
        intro hc; apply hVTB; show (UScalar.cast .Usize core.num.U32.MAX).val ≤ f.value_types.val.length
        rw [u32_cast_usize_val']; exact hc
      have hTotEq : tot.val = f.param_count.val + extra.val.length := by
        have hsp := core.num.checked_add_UScalar_bv_spec (UScalar.cast .Usize f.param_count) (alloc.vec.Vec.len extra)
        have hce : core.num.checked_add_UScalar (UScalar.cast .Usize f.param_count) (alloc.vec.Vec.len extra) = some tot := hoTot
        rw [hce] at hsp
        simpa [u32_cast_usize_val', vec_len_val] using hsp.2.1
      have hTotBv : ¬(f.param_count.val + extra.val.length > 0xFFFFFFFF) := by
        intro hc; apply hTotB; show (UScalar.cast .Usize core.num.U32.MAX).val < tot.val
        rw [u32_cast_usize_val', hTotEq]; exact hc
      have hNBBv : ¬(f.blocks.val.length ≥ noVal.toNat) := by
        intro hc; apply hNBB; show (UScalar.cast .Usize core.num.U32.MAX).val ≤ f.blocks.val.length
        rw [u32_cast_usize_val']; exact hc
      have hNumB : f.blocks.val.length < 4294967296 := by
        change ¬(f.blocks.val.length ≥ 4294967295) at hNBBv; omega
      have ht1v : t1.val = f.param_count.val + extra.val.length - 1 := by
        have := (uscalar_sub_ok ht1).2; rw [hTotEq] at this; exact this
      have hPcEqv : fp.pc_local.val = f.param_count.val + extra.val.length - 1 := by
        have := uscalar_bne_false hPcEq
        rw [uscalar_usize_cast_u32_val (by omega), ht1v] at this; exact this
      have hVLLenv : fp.val_locals.val.length = f.value_types.val.length := by
        cases hc : (alloc.vec.Vec.len fp.val_locals == alloc.vec.Vec.len f.value_types)
        · exfalso; apply hVLLen; simp [bne, hc]
        · have := congrArg UScalar.val (beq_iff_eq.mp hc); simpa [vec_len_val] using this
      have hpcB : f.param_count.val < 4294967296 := f.param_count.hBounds
      have hNB0b : (f.blocks.val.length == 0) = false := beq_false_of_ne hNB0v
      unfold checkFunctionBool
      simp only [liftFunctionV2, liftWasmV2FuncPlan, liftWasmV2CodeBody,
        List.length_map, hNB0b, hNBBv, hVTBv, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [vec_deref_eq] at hoEx
      have hExp := expand_local_groups_refines cb.local_groups.slice extra hoEx
      rw [vec_slice_val_eq] at hExp
      rw [hExp]
      simp only [List.isEmpty_map, hEmp, Bool.false_eq_true, ↓reduceIte, List.length_map,
        hTotBv, u32ToUInt32_toNat, hPcEqv, bne_self_eq_false, decide_false, Bool.false_or]
      rw [vec_deref_eq] at hbPcTy hbVL
      have hPcTyL := local_has_type_refines f extra.slice fp.pc_local .I32 hbPcTy
      have hVLL := check_val_locals_at_refines f fp extra.slice f.value_types.val.length 0#usize (by simp) hbVL
      have hEPL := check_entry_param_locs_at_refines f fp f.param_count.val 0#usize (UScalar.cast .Usize f.param_count)
        (by rw [u32_cast_usize_val']; exact f.param_count.hBounds) (by simp) hbEP
      have hEPM := check_entry_param_masks_at_refines f cb.body.slice f.param_count.val 0#usize p1 0#usize
        (UScalar.cast .Usize f.param_count) (by rw [u32_cast_usize_val']; exact hpcB)
        (by simp) ho1
      have hOB := check_open_blocks_at_refines cb.body.slice f.blocks.val.length p2 p3 (alloc.vec.Vec.len f.blocks) rfl ho3
      have hI5 := expect_br_table_dispatch_refines cb.body.slice p4 p5 (alloc.vec.Vec.len f.blocks) hNumB ho5
      rcases hI5 with ⟨btLabels, btDfl, hI5Eq, hLabelsLenv, hDflEqv, hBT⟩
      have hBlks := check_blocks_at_refines opt f fp cb.body.slice f.blocks.val.length p5 p6 0#usize
        (alloc.vec.Vec.len f.blocks) rfl hNumB (by simp) ho6
      have h0u : (0#usize).val = 0 := rfl
      simp only [vec_slice_val_eq, u32_cast_usize_val', h0u, liftWasmV2ValType,
        liftFunctionV2, liftWasmV2FuncPlan] at hPcTyL hVLL hEPL hEPM hOB hBlks
      have hVLLen' : (u32sToUInt32List fp.val_locals.val).length = f.value_types.val.length := by
        simpa [u32sToUInt32List] using hVLLenv
      simp only [hPcTyL, hVLLen', hVLL, hEPL, hEPM, Bool.not_true, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte]
      have hI2 := expect_loop_empty_refines cb.body.slice p1 p2 ho2
      have hI4 := expect_local_get_refines cb.body.slice p3 p4 fp.pc_local ho4
      have hI7 := expect_unreachable_refines cb.body.slice p6 p7 ho7
      have hI8 := expect_end_refines cb.body.slice p7 p8 ho8
      have hI9 := expect_unreachable_refines cb.body.slice p8 p9 ho9
      have hI10 := expect_end_refines cb.body.slice p9 p10 ho10
      simp only [vec_slice_val_eq] at hI2 hI4 hI5Eq hI7 hI8 hI9 hI10
      simp only [vec_len_val] at hLabelsLenv hDflEqv hBlks
      simp only [hI2, hOB, hI4, hI5Eq, hLabelsLenv, hDflEqv,
        bne_self_eq_false, Bool.false_or, hBT, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hBlks, hI7, hI8, hI9, hI10,
        hEndLen, beq_self_eq_true]

private theorem check_func_type_params_at_refines (f : magnetite_ir_v2.FunctionV2) (ft : RWFuncType) :
    ∀ (n : Nat) (i pc : Std.Usize),
      pc.val - i.val = n →
      magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_func_type_params_at f ft i pc = ok true →
      checkFuncTypeParamsAt (liftFunctionV2 f) (liftWasmV2FuncType ft) i.val pc.val = true
  | 0, i, pc, hn, _ => by
      rw [checkFuncTypeParamsAt_unfold]; simp [show i.val ≥ pc.val by omega]
  | n + 1, i, pc, hn, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_func_type_params_at] at h
      have hlt : ¬(i ≥ pc) := by show ¬(pc.val ≤ i.val); omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨b0, hb0, h⟩
      rcases ok_bind_elim h with ⟨pid, hpid, h⟩
      simp only [lift, bind_ok] at h
      split at h; · simp at h
      rcases ok_bind_elim h with ⟨fpt, hfpt, h⟩
      rcases ok_bind_elim h with ⟨ty, hty, h⟩
      rcases ok_bind_elim h with ⟨wt, hwt, h⟩
      have hNe : core.cmp.PartialEq.ne.trait_default
          magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ValType.Insts.CoreCmpPartialEqWasmV2ValType fpt wt =
          ok (!rwvtEqBool fpt wt) := by
        unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
        simp only [rwvt_eq_spec fpt wt]
        cases fpt <;> cases wt <;> simp [rwvtEqBool]
      rw [hNe, bind_ok] at h
      have hEq : fpt = wt := by
        cases fpt <;> cases wt <;> simp [rwvtEqBool] at h ⊢
      subst hEq
      have hSelf : (!rwvtEqBool fpt fpt) = false := by cases fpt <;> rfl
      rw [hSelf] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i1, hi1, hrec⟩
      have ⟨_, hgb0⟩ := vec_index_ok hb0; have h0u : (0#usize).val = 0 := rfl; rw [h0u] at hgb0
      have ⟨_, hgpid⟩ := vec_index_ok hpid
      have ⟨_, hgfpt⟩ := vec_index_ok hfpt
      have ⟨_, hgty⟩ := vec_index_ok hty; rw [u32_cast_usize_val'] at hgty
      have hi1v : i1.val = i.val + 1 := uscalar_add_ok hi1
      have hih := check_func_type_params_at_refines f ft n i1 pc (by omega) hrec
      rw [hi1v] at hih
      rw [checkFuncTypeParamsAt_unfold]
      simp only [liftFunctionV2, liftBlockV2, liftWasmV2FuncType,
        show ¬(i.val ≥ pc.val) by omega, ↓reduceIte,
        List.getElem?_map, hgb0, Option.map_some, u32sToNatList, hgpid, hgfpt, hgty]
      rw [wasm_val_type_lift ty fpt hwt]; simp only [beq_self_eq_true, Bool.true_and]
      exact hih

private theorem check_func_type_refines (f : magnetite_ir_v2.FunctionV2) (ft : RWFuncType)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_func_type f ft = ok true) :
    checkFuncType (liftFunctionV2 f) (liftWasmV2FuncType ft) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_func_type at h
  simp only [lift, bind_ok] at h
  rcases ok_bind_elim h with ⟨bEmp, hbEmp, h⟩
  rw [vec_is_empty_ok] at hbEmp; simp only [ok.injEq] at hbEmp; subst hbEmp
  cases hEmp : f.blocks.val.isEmpty with
  | true => simp [hEmp] at h
  | false =>
      simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨b0, hb0, h⟩
      split at h; · simp at h
      rename_i hpLen1
      split at h; · simp at h
      rename_i hpLen2
      rcases ok_bind_elim h with ⟨bP, hbP, h⟩
      cases bP with | false => simp at h | true =>
      simp only [↓reduceIte] at h
      split at h
      · rename_i hrLen
        rcases ok_bind_elim h with ⟨r0, hr0, h⟩
        rcases ok_bind_elim h with ⟨wr, hwr, h⟩
        rw [rwvt_eq_spec] at h; simp only [ok.injEq, rwvtEqBool_eq_true_iff] at h; subst h
        have ⟨_, hgb0⟩ := vec_index_ok hb0; have h0u : (0#usize).val = 0 := rfl; rw [h0u] at hgb0
        have ⟨_, hgr0⟩ := vec_index_ok hr0; rw [h0u] at hgr0
        have hpLen1v : b0.params.val.length = f.param_count.val := by
          cases hc : (alloc.vec.Vec.len b0.params == UScalar.cast .Usize f.param_count)
          · exfalso; apply hpLen1; simp [bne, hc]
          · have := congrArg UScalar.val (beq_iff_eq.mp hc); simpa [vec_len_val, u32_cast_usize_val'] using this
        have hpLen2v : ft.params.val.length = f.param_count.val := by
          cases hc : (alloc.vec.Vec.len ft.params == UScalar.cast .Usize f.param_count)
          · exfalso; apply hpLen2; simp [bne, hc]
          · have := congrArg UScalar.val (beq_iff_eq.mp hc); simpa [vec_len_val, u32_cast_usize_val'] using this
        have hrLenv : ft.results.val.length = 1 := by
          have := congrArg UScalar.val hrLen; simpa [vec_len_val] using this
        have hResList : ft.results.val = [r0] := by
          cases hL : ft.results.val with
          | nil => rw [hL] at hrLenv; simp at hrLenv
          | cons x xs =>
              rw [hL] at hrLenv hgr0; simp at hrLenv hgr0
              subst hgr0; rw [hrLenv]
        have hP := check_func_type_params_at_refines f ft f.param_count.val 0#usize (UScalar.cast .Usize f.param_count)
          (by simp) hbP
        have h0u2 : (0#usize).val = 0 := rfl
        rw [u32_cast_usize_val', h0u2] at hP
        unfold checkFuncType
        have hP' : checkFuncTypeParamsAt (liftFunctionV2 f) (liftWasmV2FuncType ft) 0 f.param_count.val = true := hP
        simp only [liftFunctionV2, liftWasmV2FuncType, List.getElem?_map, hgb0, Option.map_some, liftBlockV2,
          u32sToNatList, List.length_map, hpLen1v, hpLen2v, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        simp only [liftFunctionV2, liftWasmV2FuncType] at hP'
        rw [hP']
        simp only [Bool.true_and, hResList, List.map_cons, List.map_nil, beq_iff_eq, wasm_val_type_lift f.ret_ty r0 hwr]
      · simp at h

private theorem check_func_sigs_at_refines (opt : magnetite_ir_v2.ModuleV2) (wm : RWModule) :
    ∀ (k : Nat) (i n : Std.Usize),
      n.val = opt.functions.val.length →
      n.val = wm.funcs.val.length →
      n.val = wm.types.val.length →
      n.val < 4294967296 →
      n.val - i.val = k →
      magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_func_sigs_at opt wm i n = ok true →
      checkFuncSigsAt (liftModuleV2 opt) (liftWasmV2Module wm) i.val n.val = true
  | 0, i, n, hF, hWF, hWT, hFlen, hk, _ => by
      rw [checkFuncSigsAt_unfold]; simp [show i.val ≥ n.val by omega]
  | k + 1, i, n, hF, hWF, hWT, hFlen, hk, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_func_sigs_at] at h
      have hlt : ¬(i ≥ n) := by show ¬(n.val ≤ i.val); omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨fidx, hfidx, h⟩
      simp only [lift, bind_ok] at h
      split at h; · simp at h
      rename_i hfEq
      rcases ok_bind_elim h with ⟨f, hf, h⟩
      rcases ok_bind_elim h with ⟨ft, hft, h⟩
      rcases ok_bind_elim h with ⟨bT, hbT, h⟩
      cases bT with | false => simp at h | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨i1, hi1, hrec⟩
      have ⟨_, hgfidx⟩ := vec_index_ok hfidx
      have ⟨_, hgf⟩ := vec_index_ok hf
      have ⟨_, hgft⟩ := vec_index_ok hft
      have hi1v : i1.val = i.val + 1 := uscalar_add_ok hi1
      have hih := check_func_sigs_at_refines opt wm k i1 n hF hWF hWT hFlen (by omega) hrec
      rw [hi1v] at hih
      have hfEqv : fidx.val = i.val := by
        have := uscalar_bne_false hfEq
        rw [uscalar_usize_cast_u32_val (by omega)] at this; exact this
      rw [checkFuncSigsAt_unfold]
      simp only [liftModuleV2, liftWasmV2Module, show ¬(i.val ≥ n.val) by omega, ↓reduceIte,
        u32sToUInt32List, List.getElem?_map, hgfidx, hgf, hgft, Option.map_some,
        u32ToUInt32_toNat, hfEqv, bne_self_eq_false, Bool.false_or,
        check_func_type_refines f ft hbT, Bool.not_true]
      exact hih

private theorem is_main_name_refines (nm : Slice Std.U8)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.is_main_name nm = ok true) :
    bytesToList nm.val = mainExportName := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.is_main_name at h
  dsimp only at h
  split at h
  · rename_i hlen
    have hlenv : nm.val.length = 4 := by
      have := congrArg UScalar.val hlen; simpa [slice_len_val] using this
    rcases ok_bind_elim h with ⟨b0, hb0, h⟩
    split at h
    · rename_i h0
      rcases ok_bind_elim h with ⟨b1, hb1, h⟩
      split at h
      · rename_i h1
        rcases ok_bind_elim h with ⟨b2, hb2, h⟩
        split at h
        · rename_i h2
          rcases ok_bind_elim h with ⟨b3, hb3, h⟩
          have h3 : b3 = 110#u8 := by simpa [ok.injEq] using h
          have ⟨_, g0⟩ := slice_index_ok hb0
          have ⟨_, g1⟩ := slice_index_ok hb1
          have ⟨_, g2⟩ := slice_index_ok hb2
          have ⟨_, g3⟩ := slice_index_ok hb3
          subst h0; subst h1; subst h2; subst h3
          cases hL : nm.val with
          | nil => simp [hL] at hlenv
          | cons a0 r1 => cases r1 with
            | nil => simp [hL] at hlenv
            | cons a1 r2 => cases r2 with
              | nil => simp [hL] at hlenv
              | cons a2 r3 => cases r3 with
                | nil => simp [hL] at hlenv
                | cons a3 r4 => cases r4 with
                  | cons _ _ => simp [hL] at hlenv
                  | nil =>
                      simp [hL] at g0 g1 g2 g3
                      subst g0; subst g1; subst g2; subst g3; rfl
        · simp at h
      · simp at h
    · simp at h
  · simp at h

private theorem is_memory_name_refines (nm : Slice Std.U8)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.is_memory_name nm = ok true) :
    bytesToList nm.val = memoryExportName := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.is_memory_name at h
  dsimp only at h
  split at h
  · rename_i hlen
    have hlenv : nm.val.length = 6 := by
      have := congrArg UScalar.val hlen; simpa [slice_len_val] using this
    rcases ok_bind_elim h with ⟨b0, hb0, h⟩
    split at h
    · rename_i h0
      rcases ok_bind_elim h with ⟨b1, hb1, h⟩
      split at h
      · rename_i h1
        rcases ok_bind_elim h with ⟨b2, hb2, h⟩
        split at h
        · rename_i h2
          rcases ok_bind_elim h with ⟨b3, hb3, h⟩
          split at h
          · rename_i h3
            rcases ok_bind_elim h with ⟨b4, hb4, h⟩
            split at h
            · rename_i h4
              rcases ok_bind_elim h with ⟨b5, hb5, h⟩
              have h5 : b5 = 121#u8 := by simpa [ok.injEq] using h
              have ⟨_, g0⟩ := slice_index_ok hb0
              have ⟨_, g1⟩ := slice_index_ok hb1
              have ⟨_, g2⟩ := slice_index_ok hb2
              have ⟨_, g3⟩ := slice_index_ok hb3
              have ⟨_, g4⟩ := slice_index_ok hb4
              have ⟨_, g5⟩ := slice_index_ok hb5
              subst h0; subst h1; subst h2; subst h3; subst h4; subst h5
              cases hL : nm.val with
              | nil => simp [hL] at hlenv
              | cons a0 r1 => cases r1 with
                | nil => simp [hL] at hlenv
                | cons a1 r2 => cases r2 with
                  | nil => simp [hL] at hlenv
                  | cons a2 r3 => cases r3 with
                    | nil => simp [hL] at hlenv
                    | cons a3 r4 => cases r4 with
                      | nil => simp [hL] at hlenv
                      | cons a4 r5 => cases r5 with
                        | nil => simp [hL] at hlenv
                        | cons a5 r6 => cases r6 with
                          | cons _ _ => simp [hL] at hlenv
                          | nil =>
                              simp [hL] at g0 g1 g2 g3 g4 g5
                              subst g0; subst g1; subst g2; subst g3; subst g4; subst g5; rfl
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

private theorem mem_limits_eq_refines (a : RWMemLimits) (mn mx : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.mem_limits_eq a mn mx = ok true) :
    memLimitsEq (liftWasmV2MemLimits a) mn.val mx.val = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.mem_limits_eq at h
  split at h
  · rename_i hmn
    cases hmx : a.max with
    | none => simp [hmx] at h
    | some m =>
        simp only [hmx, ok.injEq] at h
        have hmeq : m = mx := by simpa using h
        subst hmn; subst hmeq
        simp [memLimitsEq, liftWasmV2MemLimits, hmx, u32ToUInt32_toNat]
  · simp at h

private def expDescTag : RWExportDesc → Int | .Func _ => 0 | .Mem _ => 1

private theorem exp_desc_disc_val (x : RWExportDesc) :
    (x.read_discriminant).val = expDescTag x := by
  cases x <;> simp [magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ExportDesc.read_discriminant, expDescTag]

private theorem export_desc_eq_func_spec (d : RWExportDesc) (fi : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ExportDesc.Insts.CoreCmpPartialEqWasmV2ExportDesc.eq
      d (.Func fi) = ok true) :
    d = .Func fi := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ExportDesc.Insts.CoreCmpPartialEqWasmV2ExportDesc.eq at h
  have hdisc : (d.read_discriminant = (magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ExportDesc.Func fi).read_discriminant) ↔ (expDescTag d = 0) := by
    constructor
    · intro he; have := congrArg IScalar.val he; rwa [exp_desc_disc_val, exp_desc_disc_val] at this
    · intro he; apply IScalar.eq_of_val_eq; rwa [exp_desc_disc_val, exp_desc_disc_val]
  cases d with
  | Mem m =>
      simp only [hdisc, expDescTag, show ¬((1 : Int) = 0) by omega, ↓reduceIte] at h
      simp only [ok.injEq] at h; cases h
  | Func f =>
      have hT : (magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ExportDesc.Func f).read_discriminant = (magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ExportDesc.Func fi).read_discriminant :=
        (hdisc.mpr rfl)
      simp only [hT, ↓reduceIte, lift, ok.injEq, decide_eq_true_eq] at h
      subst h; rfl

private theorem export_desc_eq_mem_spec (d : RWExportDesc) (mi : Std.U32)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ExportDesc.Insts.CoreCmpPartialEqWasmV2ExportDesc.eq
      d (.Mem mi) = ok true) :
    d = .Mem mi := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ExportDesc.Insts.CoreCmpPartialEqWasmV2ExportDesc.eq at h
  have hdisc : (d.read_discriminant = (magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ExportDesc.Mem mi).read_discriminant) ↔ (expDescTag d = 1) := by
    constructor
    · intro he; have := congrArg IScalar.val he; rwa [exp_desc_disc_val, exp_desc_disc_val] at this
    · intro he; apply IScalar.eq_of_val_eq; rwa [exp_desc_disc_val, exp_desc_disc_val]
  cases d with
  | Func f =>
      simp only [hdisc, expDescTag, show ¬((0 : Int) = 1) by omega, ↓reduceIte] at h
      simp only [ok.injEq] at h; cases h
  | Mem m =>
      have hT : (magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ExportDesc.Mem m).read_discriminant = (magnetite_ir_v2.magnetite_v2_validator.wasm_bin.WasmV2ExportDesc.Mem mi).read_discriminant :=
        (hdisc.mpr rfl)
      simp only [hT, ↓reduceIte, lift, ok.injEq, decide_eq_true_eq] at h
      subst h; rfl

private theorem check_module_structure_refines (opt : magnetite_ir_v2.ModuleV2) (wm : RWModule)
    (hFuncsB : wm.funcs.val.length < 4294967296)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_module_structure opt wm = ok true) :
    checkModuleStructure (liftModuleV2 opt) (liftWasmV2Module wm) = true ∧
    wm.codes.val.length = opt.functions.val.length ∧
    opt.functions.val.length = wm.funcs.val.length := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_module_structure at h
  by_cases hn0 : alloc.vec.Vec.len opt.functions = 0#usize
  · simp [hn0] at h
  simp only [hn0, ↓reduceIte, lift, bind_ok] at h
  by_cases hEF : UScalar.cast .Usize opt.entry_func ≥ alloc.vec.Vec.len opt.functions
  · simp [hEF] at h
  simp only [hEF, ↓reduceIte] at h
  by_cases hTL : (alloc.vec.Vec.len wm.types != alloc.vec.Vec.len opt.functions) = true
  · simp [hTL] at h
  simp only [hTL, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hFL : (alloc.vec.Vec.len wm.funcs != alloc.vec.Vec.len opt.functions) = true
  · simp [hFL] at h
  simp only [hFL, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hCL : (alloc.vec.Vec.len wm.codes != alloc.vec.Vec.len opt.functions) = true
  · simp [hCL] at h
  simp only [hCL, Bool.false_eq_true, ↓reduceIte] at h
  rcases ok_bind_elim h with ⟨bSigs, hbSigs, h⟩
  cases bSigs with | false => simp at h | true =>
  simp only [↓reduceIte] at h
  have hn0v : opt.functions.val.length ≠ 0 := fun hz => hn0 (UScalar.eq_of_val_eq hz)
  have hEFv : ¬(opt.entry_func.val ≥ opt.functions.val.length) := by
    intro hc; apply hEF; show opt.functions.val.length ≤ (UScalar.cast .Usize opt.entry_func).val
    rw [u32_cast_usize_val']; exact hc
  have hTLv : wm.types.val.length = opt.functions.val.length := by
    cases hc : (alloc.vec.Vec.len wm.types == alloc.vec.Vec.len opt.functions)
    · exfalso; apply hTL; simp [bne, hc]
    · have := congrArg UScalar.val (beq_iff_eq.mp hc); simpa [vec_len_val] using this
  have hFLv : wm.funcs.val.length = opt.functions.val.length := by
    cases hc : (alloc.vec.Vec.len wm.funcs == alloc.vec.Vec.len opt.functions)
    · exfalso; apply hFL; simp [bne, hc]
    · have := congrArg UScalar.val (beq_iff_eq.mp hc); simpa [vec_len_val] using this
  have hCLv : wm.codes.val.length = opt.functions.val.length := by
    cases hc : (alloc.vec.Vec.len wm.codes == alloc.vec.Vec.len opt.functions)
    · exfalso; apply hCL; simp [bne, hc]
    · have := congrArg UScalar.val (beq_iff_eq.mp hc); simpa [vec_len_val] using this
  have hSigs := check_func_sigs_at_refines opt wm opt.functions.val.length 0#usize
    (alloc.vec.Vec.len opt.functions) rfl hFLv.symm hTLv.symm (by rw [vec_len_val, ← hFLv]; exact hFuncsB) (by simp) hbSigs
  refine ⟨?_, hCLv, hFLv.symm⟩
  have hSigs' : checkFuncSigsAt (liftModuleV2 opt) (liftWasmV2Module wm) 0 (liftModuleV2 opt).functions.length = true := by
    simpa [vec_len_val, liftModuleV2] using hSigs
  have hMod : (liftModuleV2 opt).functions.length ≠ 0 := by simpa [liftModuleV2] using hn0v
  have hnb0b : ((liftModuleV2 opt).functions.length == 0) = false := beq_false_of_ne hMod
  have hEF' : ¬((liftModuleV2 opt).entryFunc ≥ (liftModuleV2 opt).functions.length) := by simpa [liftModuleV2] using hEFv
  have hTL' : (liftWasmV2Module wm).types.length = (liftModuleV2 opt).functions.length := by simpa [liftModuleV2, liftWasmV2Module, u32sToUInt32List] using hTLv
  have hFL' : (liftWasmV2Module wm).funcs.length = (liftModuleV2 opt).functions.length := by simpa [liftModuleV2, liftWasmV2Module, u32sToUInt32List] using hFLv
  have hCL' : (liftWasmV2Module wm).codes.length = (liftModuleV2 opt).functions.length := by simpa [liftModuleV2, liftWasmV2Module, u32sToUInt32List] using hCLv
  unfold checkModuleStructure
  simp only [hnb0b, hEF', hTL', hFL', hCL', hSigs', decide_false, bne_self_eq_false,
    Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hmz : opt.mem_size = 0#u32
  · rw [hmz] at h; simp only [↓reduceIte] at h
    simp only [liftModuleV2, liftWasmV2Module, hmz]
    rcases ok_bind_elim h with ⟨bME, hbME, h⟩
    rw [vec_is_empty_ok] at hbME; simp only [ok.injEq] at hbME; subst hbME
    cases hM : wm.memories.val with
    | cons _ _ => simp [hM] at h
    | nil =>
        simp only [hM, List.isEmpty_nil, ↓reduceIte] at h
        split at h; · simp at h
        rename_i hELen
        have hELenv : wm.exports.val.length = 1 := by
          cases hc : (alloc.vec.Vec.len wm.exports == 1#usize)
          · exfalso; apply hELen; simp [bne, hc]
          · have := congrArg UScalar.val (beq_iff_eq.mp hc); simpa [vec_len_val] using this
        rcases ok_bind_elim h with ⟨ex0, hex0, h⟩
        rcases ok_bind_elim h with ⟨bMain, hbMain, h⟩
        cases bMain with | false => simp at h | true =>
        simp only [↓reduceIte] at h
        have ⟨_, gex0⟩ := vec_index_ok hex0; have h0u : (0#usize).val = 0 := rfl; rw [h0u] at gex0
        have hExList : wm.exports.val = [ex0] := by
          cases hE : wm.exports.val with
          | nil => rw [hE] at hELenv; simp at hELenv
          | cons e xs => rw [hE] at hELenv gex0; simp at hELenv gex0; subst gex0; rw [hELenv]
        have hDesc : liftWasmV2ExportDesc ex0.desc = .func (UInt32.ofNat opt.entry_func.val) := by
          rw [export_desc_eq_func_spec ex0.desc opt.entry_func h]
          simp [liftWasmV2ExportDesc, u32ToUInt32_ofNat_val]
        rw [vec_deref_eq] at hbMain
        have hMain := is_main_name_refines ex0.name.slice hbMain
        rw [vec_slice_val_eq] at hMain
        simp only [hExList, List.map_nil, List.map_cons, liftWasmV2Export,
          hMain, hDesc, show (0#u32).val = 0 from rfl, beq_self_eq_true, ↓reduceIte, Bool.and_self]
  · have hmzv : ¬(opt.mem_size.val = 0) := fun hz => hmz (UScalar.eq_of_val_eq hz)
    simp only [hmz, ↓reduceIte] at h
    simp only [liftModuleV2, liftWasmV2Module, beq_iff_eq, hmzv, ↓reduceIte]
    rcases ok_bind_elim h with ⟨pages, hpages, h⟩
    split at h; · simp at h
    rename_i hMLen
    have hMLenv : wm.memories.val.length = 1 := by
      cases hc : (alloc.vec.Vec.len wm.memories == 1#usize)
      · exfalso; apply hMLen; simp [bne, hc]
      · have := congrArg UScalar.val (beq_iff_eq.mp hc); simpa [vec_len_val] using this
    rcases ok_bind_elim h with ⟨mem0, hmem0, h⟩
    rcases ok_bind_elim h with ⟨bLim, hbLim, h⟩
    cases bLim with | false => simp at h | true =>
    simp only [↓reduceIte] at h
    split at h; · simp at h
    rename_i hELen
    have hELenv : wm.exports.val.length = 2 := by
      cases hc : (alloc.vec.Vec.len wm.exports == 2#usize)
      · exfalso; apply hELen; simp [bne, hc]
      · have := congrArg UScalar.val (beq_iff_eq.mp hc); simpa [vec_len_val] using this
    rcases ok_bind_elim h with ⟨ex0, hex0, h⟩
    rcases ok_bind_elim h with ⟨bMain, hbMain, h⟩
    cases bMain with | false => simp at h | true =>
    simp only [↓reduceIte, vec_deref_ok] at h
    rcases ok_bind_elim h with ⟨ex0d, hex0d, h⟩
    cases ex0d with
    | false => simp at h
    | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨ex1, hex1, h⟩
      rcases ok_bind_elim h with ⟨bMem, hbMem, h⟩
      cases bMem with | false => simp at h | true =>
      simp only [↓reduceIte] at h
      have ⟨_, gmem0⟩ := vec_index_ok hmem0; have h0u : (0#usize).val = 0 := rfl; rw [h0u] at gmem0
      have ⟨_, gex0⟩ := vec_index_ok hex0; rw [h0u] at gex0
      have ⟨_, gex1⟩ := vec_index_ok hex1; have h1u : (1#usize).val = 1 := rfl; rw [h1u] at gex1
      have hMemList : wm.memories.val = [mem0] := by
        cases hM : wm.memories.val with
        | nil => rw [hM] at hMLenv; simp at hMLenv
        | cons m xs => rw [hM] at hMLenv gmem0; simp at hMLenv gmem0; subst gmem0; rw [hMLenv]
      have hExList : wm.exports.val = [ex0, ex1] := by
        cases hE : wm.exports.val with
        | nil => rw [hE] at hELenv; simp at hELenv
        | cons e0 r1 => cases r1 with
          | nil => rw [hE] at hELenv; simp at hELenv
          | cons e1 r2 =>
              rw [hE] at hELenv gex0 gex1; simp at hELenv gex0 gex1
              subst gex0; subst gex1; rw [hELenv]
      have hDesc0 : liftWasmV2ExportDesc ex0.desc = .func (UInt32.ofNat opt.entry_func.val) := by
        rw [export_desc_eq_func_spec ex0.desc opt.entry_func hex0d]
        simp [liftWasmV2ExportDesc, u32ToUInt32_ofNat_val]
      have hDesc1 : liftWasmV2ExportDesc ex1.desc = .mem 0 := by
        rw [export_desc_eq_mem_spec ex1.desc 0#u32 h]; rfl
      have hLim := mem_limits_eq_refines mem0 pages pages hbLim
      rw [wasm_mem_pages_refines opt.mem_size pages hpages] at hLim
      rw [vec_deref_eq] at hbMain
      have hMain := is_main_name_refines ex0.name.slice hbMain
      have hMem := is_memory_name_refines ex1.name.slice hbMem
      simp only [vec_slice_val_eq] at hMain hMem
      simp only [hMemList, hExList, List.map_cons, List.map_nil, liftWasmV2Export,
        hLim, hMain, hMem, hDesc0, hDesc1,
        beq_self_eq_true, Bool.and_self]

private theorem check_functions_at_refines (opt : magnetite_ir_v2.ModuleV2) (plan : RWPlan) (wm : RWModule) :
    ∀ (k : Nat) (fi n : Std.Usize),
      n.val = opt.functions.val.length →
      n.val = plan.funcs.val.length →
      n.val = wm.codes.val.length →
      n.val - fi.val = k →
      magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_functions_at opt plan wm fi n = ok true →
      checkFunctionsAt (liftModuleV2 opt) (liftWasmV2Plan plan) (liftWasmV2Module wm) fi.val n.val = true
  | 0, fi, n, hO, hP, hC, hk, _ => by
      rw [checkFunctionsAt_unfold]; simp [show fi.val ≥ n.val by omega]
  | k + 1, fi, n, hO, hP, hC, hk, h => by
      rw [magnetite_ir_v2.magnetite_v2_validator.wasm_val.check_functions_at] at h
      have hlt : ¬(fi ≥ n) := by show ¬(n.val ≤ fi.val); omega
      simp only [hlt, ↓reduceIte] at h
      rcases ok_bind_elim h with ⟨f, hf, h⟩
      rcases ok_bind_elim h with ⟨fp, hfp, h⟩
      rcases ok_bind_elim h with ⟨cb, hcb, h⟩
      rcases ok_bind_elim h with ⟨bF, hbF, h⟩
      cases bF with | false => simp at h | true =>
      simp only [↓reduceIte] at h
      rcases ok_bind_elim h with ⟨fi1, hfi1, hrec⟩
      have ⟨_, hgf⟩ := vec_index_ok hf
      have ⟨_, hgfp⟩ := vec_index_ok hfp
      have ⟨_, hgcb⟩ := vec_index_ok hcb
      have hfi1v : fi1.val = fi.val + 1 := uscalar_add_ok hfi1
      have hih := check_functions_at_refines opt plan wm k fi1 n hO hP hC (by omega) hrec
      rw [hfi1v] at hih
      rw [checkFunctionsAt_unfold]
      simp only [show ¬(fi.val ≥ n.val) by omega, ↓reduceIte]
      have hfg : (liftModuleV2 opt).functions[fi.val]? = some (liftFunctionV2 f) := by
        simp [liftModuleV2, List.getElem?_map, hgf]
      have hfpg : (liftWasmV2Plan plan).funcs[fi.val]? = some (liftWasmV2FuncPlan fp) := by
        simp [liftWasmV2Plan, List.getElem?_map, hgfp]
      have hcbg : (liftWasmV2Module wm).codes[fi.val]? = some (liftWasmV2CodeBody cb) := by
        simp [liftWasmV2Module, List.getElem?_map, hgcb]
      rw [hfg, hfpg, hcbg]
      simp only [check_function_bool_refines opt f fp cb hbF, ↓reduceIte]
      exact hih

/-! ## 5. Top-Level Unconditional Refinement Theorems -/

/-- Unconditional Aeneas refinement of Gate 2 (`magnetite_v2_validator::wasm_val::validate_wasm_v2`).
    Whenever the extracted Rust WebAssembly Core 1.0 v2 validator accepts `(opt, plan, wasmBytes)`,
    the pure Lean 4 specification `validateWasmV2` accepts the lifted module, plan, and raw bytes. -/
theorem validate_wasm_v2_refines
    (opt : magnetite_ir_v2.ModuleV2) (plan : RWPlan) (wasmBytes : Slice Std.U8)
    (h : magnetite_ir_v2.magnetite_v2_validator.wasm_val.validate_wasm_v2 opt plan wasmBytes = ok true) :
    validateWasmV2 (liftModuleV2 opt) (liftWasmV2Plan plan) (bytesToList wasmBytes.val) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.wasm_val.validate_wasm_v2 at h
  rcases ok_bind_elim h with ⟨bMod, hbMod, h⟩
  cases bMod with | false => simp at h | true =>
  simp only [↓reduceIte] at h
  rcases ok_bind_elim h with ⟨oW, hoW, h⟩
  cases oW with | none => simp at h | some wm =>
  rcases ok_bind_elim h with ⟨bStr, hbStr, h⟩
  cases bStr with | false => simp at h | true =>
  simp only [↓reduceIte] at h
  split at h; · simp at h
  rename_i hPLen
  have hPLenv : plan.funcs.val.length = opt.functions.val.length := by
    cases hc : (alloc.vec.Vec.len plan.funcs == alloc.vec.Vec.len opt.functions)
    · exfalso; apply hPLen; simp [bne, hc]
    · have := congrArg UScalar.val (beq_iff_eq.mp hc); simpa [vec_len_val] using this
  have hModOk : validateModuleV2 (liftModuleV2 opt) = true :=
    (validate_v2_module_spec opt true hbMod).symm
  have hDec := decode_wasm_v2_module_refines wasmBytes wm hoW
  have hFBound := decode_wasm_v2_module_funcs_bound wasmBytes wm hoW
  have ⟨hStr, hCLen, _⟩ := check_module_structure_refines opt wm hFBound hbStr
  have hFns := check_functions_at_refines opt plan wm opt.functions.val.length 0#usize
    (alloc.vec.Vec.len opt.functions) rfl hPLenv.symm hCLen.symm (by simp) h
  unfold validateWasmV2
  have hPLen' : ((liftWasmV2Plan plan).funcs.length != (liftModuleV2 opt).functions.length) = false := by
    simp [liftWasmV2Plan, liftModuleV2, hPLenv]
  simp only [hModOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDec, hStr, hPLen']
  have h0u : (0#usize).val = 0 := rfl
  rw [h0u, vec_len_val] at hFns
  simpa only [liftModuleV2, List.length_map] using hFns

/-- Unconditional Aeneas refinement of the composed two-gate WebAssembly Core 1.0 v2 validator
    pipeline (`magnetite_v2_validator::validate_v2_wasm_pipeline`). -/
theorem validate_v2_wasm_pipeline_refines
    (orig opt : magnetite_ir_v2.ModuleV2)
    (cert : magnetite_ir_v2.magnetite_v2_validator.ir_opt.OptCert)
    (plan : RWPlan) (wasmBytes : Slice Std.U8)
    (h : magnetite_ir_v2.magnetite_v2_validator.validate_v2_wasm_pipeline
      orig opt cert plan wasmBytes = ok true) :
    validateIrOpt (liftModuleV2 orig) (liftModuleV2 opt) (liftOptCert cert) = true ∧
    validateWasmV2 (liftModuleV2 opt) (liftWasmV2Plan plan) (bytesToList wasmBytes.val) = true := by
  unfold magnetite_ir_v2.magnetite_v2_validator.validate_v2_wasm_pipeline at h
  rcases ok_bind_elim h with ⟨b1, hb1, h⟩
  cases b1 with
  | false => simp at h
  | true =>
      simp only [↓reduceIte] at h
      exact ⟨validate_ir_opt_refines orig opt cert hb1, validate_wasm_v2_refines opt plan wasmBytes h⟩

end Magnetite.Proofs.WasmV2Refinement
