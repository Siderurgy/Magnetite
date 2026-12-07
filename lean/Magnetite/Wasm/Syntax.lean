/-
  Magnetite Milestone 1 — Pinned WebAssembly Core 1.0 Restricted Profile AST.

  Specification reference:
  WebAssembly Core Specification, Release 1.0 (W3C Recommendation, 5 December 2019).
  Restricted profile: single module, single exported pure function `(i32^k) -> (i32)`
  with `k ≤ 4`, no imports/WASI/memories/tables/globals/start/calls/loops/floats/SIMD/
  threads/exceptions/GC.
-/

namespace Magnetite.Wasm

/-- WebAssembly Core 1.0 value types (§2.3.1). Only `i32` is admitted by Milestone 1. -/
inductive ValType where
  | i32
  | i64
  | f32
  | f64
  deriving DecidableEq, Repr

/-- WebAssembly Core 1.0 block types (§5.4.1). -/
inductive BlockType where
  | empty
  | val (t : ValType)
  deriving DecidableEq, Repr

/-- Pure, non-trapping Core 1.0 `i32` binary/relational instructions in Milestone 1. -/
inductive BinOp where
  | i32Add
  | i32Sub
  | i32And
  | i32Or
  | i32Xor
  | i32Shl
  | i32ShrU
  | i32Eq
  | i32Ne
  | i32LtU
  | i32LeU
  | i32GtU
  | i32GeU
  deriving DecidableEq, Repr

/-- Restricted WebAssembly Core 1.0 instructions (§2.4). -/
inductive Instr where
  | i32Const (v : UInt32)
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | binop (op : BinOp)
  | ifElse (bt : BlockType) (thenInstrs : List Instr) (elseInstrs : List Instr)
  deriving Repr

/-- WebAssembly Core 1.0 function type (§2.3.3). -/
structure FuncType where
  params : List ValType
  results : List ValType
  deriving DecidableEq, Repr

/-- Export descriptor (§2.5.10). -/
inductive ExportDesc where
  | func (idx : Nat)
  deriving DecidableEq, Repr

/-- Module export (§2.5.10). -/
structure Export where
  name : List UInt8
  desc : ExportDesc
  deriving DecidableEq, Repr

/-- Code section function body (§5.5.13): local declaration groups + instruction sequence. -/
structure CodeBody where
  locals : List (Nat × ValType)
  body : List Instr
  deriving Repr

/--
  WebAssembly Core 1.0 module (§2.5), explicitly representing forbidden sections
  (`imports`, `tables`, `memories`, `globals`, `start`, `elements`, `datas`) so the
  profile validator and correctness theorem explicitly assert their absence.
-/
structure Module where
  types : List FuncType
  imports : List Unit := []
  funcs : List Nat
  tables : List Unit := []
  memories : List Unit := []
  globals : List Unit := []
  exports : List Export
  start : Option Nat := none
  elements : List Unit := []
  codes : List CodeBody
  datas : List Unit := []
  deriving Repr

/-- Total count of extra locals declared in a `CodeBody`. -/
def CodeBody.extraLocalCount (cb : CodeBody) : Nat :=
  cb.locals.foldl (fun acc p => acc + p.1) 0

/-- Flattened list of extra local value types in a `CodeBody`. -/
def CodeBody.extraLocalTypes (cb : CodeBody) : List ValType :=
  cb.locals.flatMap (fun p => List.replicate p.1 p.2)

end Magnetite.Wasm
