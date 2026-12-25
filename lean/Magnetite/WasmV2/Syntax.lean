/-!
# WebAssembly Core 1.0 v2 Profile AST (`Magnetite.WasmV2.Syntax`)

Flat, non-recursive WebAssembly Core 1.0 AST matching
`crates/magnetite-v2-validator/src/wasm_bin.rs` 1-to-1.

Supports the `MiniIR v2` WebAssembly Core 1.0 MVP profile:
- value types `i32` and `i64`;
- structured control flow (`block`, `loop`, `if`/`else`/`end`, `br`, `br_table`,
  `return`, `unreachable`);
- multi-function direct calls (`call`);
- byte-addressed little-endian linear memory loads and stores (`memory 0`);
- locals (`local.get`, `local.set`);
- integer constants, arithmetic, bitwise, shift, comparison, wrap/extend ops.
-/

namespace Magnetite.WasmV2

/-- WebAssembly Core 1.0 integer value types used by the `MiniIR v2` backend. -/
inductive ValType where
  | i32
  | i64
  deriving DecidableEq, Repr

/-- WebAssembly Core 1.0 block types used by the `MiniIR v2` backend. -/
inductive BlockType where
  | empty
  | val (ty : ValType)
  deriving DecidableEq, Repr

/-- WebAssembly Core 1.0 memory immediate (`align` is `log2` alignment hint, `offset` in bytes). -/
structure MemArg where
  align : UInt32
  offset : UInt32
  deriving DecidableEq, Repr

/-- Flat decoded WebAssembly Core 1.0 instruction stream (non-recursive). -/
inductive Instr where
  | unreachable
  | block (bt : BlockType)
  | loop (bt : BlockType)
  | if_ (bt : BlockType)
  | else_
  | end
  | br (label : UInt32)
  | brTable (labels : List UInt32) (defaultLabel : UInt32)
  | ret
  | call (funcIdx : UInt32)
  | localGet (idx : UInt32)
  | localSet (idx : UInt32)
  | i32Load (memarg : MemArg)
  | i64Load (memarg : MemArg)
  | i32Load8S (memarg : MemArg)
  | i32Load8U (memarg : MemArg)
  | i32Load16S (memarg : MemArg)
  | i32Load16U (memarg : MemArg)
  | i64Load8S (memarg : MemArg)
  | i64Load8U (memarg : MemArg)
  | i64Load16S (memarg : MemArg)
  | i64Load16U (memarg : MemArg)
  | i64Load32S (memarg : MemArg)
  | i64Load32U (memarg : MemArg)
  | i32Store (memarg : MemArg)
  | i64Store (memarg : MemArg)
  | i32Store8 (memarg : MemArg)
  | i32Store16 (memarg : MemArg)
  | i64Store8 (memarg : MemArg)
  | i64Store16 (memarg : MemArg)
  | i64Store32 (memarg : MemArg)
  | i32Const (val : UInt32)
  | i64Const (val : UInt64)
  | i32Eq
  | i32Ne
  | i32LtS
  | i32LtU
  | i32GtS
  | i32GtU
  | i32LeS
  | i32LeU
  | i32GeS
  | i32GeU
  | i64Eq
  | i64Ne
  | i64LtS
  | i64LtU
  | i64GtS
  | i64GtU
  | i64LeS
  | i64LeU
  | i64GeS
  | i64GeU
  | i32Add
  | i32Sub
  | i32And
  | i32Or
  | i32Xor
  | i32Shl
  | i32ShrS
  | i32ShrU
  | i64Add
  | i64Sub
  | i64And
  | i64Or
  | i64Xor
  | i64Shl
  | i64ShrS
  | i64ShrU
  | i32WrapI64
  | i64ExtendI32S
  | i64ExtendI32U
  deriving DecidableEq, Repr

/-- WebAssembly Core 1.0 function signature. -/
structure FuncType where
  params : List ValType
  results : List ValType
  deriving DecidableEq, Repr

/-- WebAssembly Core 1.0 linear memory limits (`max` optional). -/
structure MemLimits where
  min : UInt32
  max : Option UInt32
  deriving DecidableEq, Repr

/-- WebAssembly Core 1.0 export descriptor (restricted to functions and memories). -/
inductive ExportDesc where
  | func (idx : UInt32)
  | mem (idx : UInt32)
  deriving DecidableEq, Repr

/-- WebAssembly Core 1.0 module export entry. -/
structure Export where
  name : List UInt8
  desc : ExportDesc
  deriving DecidableEq, Repr

/-- Run-length local declaration group inside a Code section function body. -/
structure LocalGroup where
  count : UInt32
  ty : ValType
  deriving DecidableEq, Repr

/-- Decoded WebAssembly Core 1.0 function body (flat instruction stream ending at function `end`). -/
structure CodeBody where
  localGroups : List LocalGroup
  body : List Instr
  deriving DecidableEq, Repr

/--
Decoded WebAssembly Core 1.0 MVP module (no imports, tables, globals, start, elements, or data).
Matches `magnetite_v2_validator::wasm_bin::WasmV2Module` field-for-field.
-/
structure Module where
  types : List FuncType
  funcs : List UInt32
  memories : List MemLimits
  exports : List Export
  codes : List CodeBody
  deriving DecidableEq, Repr

/-- Maximum expanded extra locals permitted per decoded function body. -/
def maxWasmV2Locals : Nat := 65536

/-- Fuel-recursive helper for `expandLocalGroupsAt` (structurally recursive for kernel `rfl`). -/
def expandLocalGroupsAtGo (groups : List LocalGroup) : Nat → Nat → List ValType →
    Option (List ValType)
  | 0, _, out => some out
  | fuel + 1, gi, out =>
      if hlt : gi < groups.length then
        let g := groups[gi]
        let count := g.count.toNat
        if out.length > maxWasmV2Locals || count > maxWasmV2Locals - out.length then
          none
        else
          expandLocalGroupsAtGo groups fuel (gi + 1) (out ++ List.replicate count g.ty)
      else
        some out

/-- Expand run-length local declaration groups into a flat list of value types,
    mirroring `magnetite_v2_validator::wasm_bin::expand_local_groups`. -/
def expandLocalGroupsAt (groups : List LocalGroup) (gi : Nat) (out : List ValType) :
    Option (List ValType) :=
  expandLocalGroupsAtGo groups (groups.length - gi) gi out

theorem expandLocalGroupsAt_unfold (groups : List LocalGroup) (gi : Nat) (out : List ValType) :
    expandLocalGroupsAt groups gi out =
      if hlt : gi < groups.length then
        let g := groups[gi]
        let count := g.count.toNat
        if out.length > maxWasmV2Locals || count > maxWasmV2Locals - out.length then
          none
        else
          expandLocalGroupsAt groups (gi + 1) (out ++ List.replicate count g.ty)
      else
        some out := by
  unfold expandLocalGroupsAt
  by_cases hlt : gi < groups.length
  · have hf : groups.length - gi = (groups.length - (gi + 1)) + 1 := by omega
    rw [hf]
    simp only [expandLocalGroupsAtGo, hlt, dite_true]
  · have hz : groups.length - gi = 0 := by omega
    rw [hz]
    simp only [expandLocalGroupsAtGo, hlt, dite_false]

/-- Expand run-length local declaration groups into a flat list of value types. -/
def expandLocalGroups (groups : List LocalGroup) : Option (List ValType) :=
  expandLocalGroupsAt groups 0 []

theorem expandLocalGroupsAt_len_le (groups : List LocalGroup) (gi : Nat) (out rest : List ValType)
    (hout : out.length ≤ maxWasmV2Locals)
    (h : expandLocalGroupsAt groups gi out = some rest) :
    rest.length ≤ maxWasmV2Locals := by
  rw [expandLocalGroupsAt_unfold] at h
  by_cases hlt : gi < groups.length
  · simp only [hlt, dite_true] at h
    split at h
    · cases h
    · rename_i hcond
      have hbounds : ¬ (out.length > maxWasmV2Locals) ∧
          ¬ ((groups[gi]).count.toNat > maxWasmV2Locals - out.length) := by
        simpa [Bool.or_eq_true, decide_eq_true_eq] using hcond
      have hout' : (out ++ List.replicate (groups[gi]).count.toNat (groups[gi]).ty).length ≤
          maxWasmV2Locals := by
        simp only [List.length_append, List.length_replicate]
        omega
      exact expandLocalGroupsAt_len_le groups (gi + 1) _ rest hout' h
  · simp only [hlt, dite_false] at h
    cases h; exact hout
termination_by groups.length - gi

theorem expandLocalGroups_len_le (groups : List LocalGroup) (rest : List ValType)
    (h : expandLocalGroups groups = some rest) :
    rest.length ≤ maxWasmV2Locals :=
  expandLocalGroupsAt_len_le groups 0 [] rest (by simp [maxWasmV2Locals]) h

/-- Maximum WebAssembly Core 1.0 linear memory size in 64 KiB pages (`2^16`). -/
def maxWasmPages : Nat := 65536

/-- WebAssembly Core 1.0 linear memory page size in bytes (64 KiB). -/
def wasmPageSize : Nat := 65536

end Magnetite.WasmV2
