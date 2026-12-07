import Magnetite.Wasm.Syntax
import Magnetite.MiniIR.Spec

/-
  Magnetite Milestone 1 — WebAssembly Core 1.0 Validation & Profile Enforcement (§3).

  Establishes:
  - Instruction-level operand-stack typing, local bounds, peak stack depth, and peak control nesting;
  - Module-level Core 1.0 validity plus Milestone 1 profile whitelist checks
    (1 pure exported function, ≤ 4 `i32` params, 1 `i32` result, ≤ 16 extra `i32` locals,
     no imports/memories/tables/globals/start/elements/datas, bounded stack & control nesting).
-/

namespace Magnetite.Wasm.Validate

open Magnetite.Wasm

/-- Static validation summary for an instruction sequence. -/
structure ValidState where
  stack : List ValType
  maxStack : Nat
  maxCtrl : Nat
  deriving DecidableEq, Repr

mutual
  /-- Validate a single instruction against `locals`, updating stack types and peak bounds. -/
  def validateInstr (locals : List ValType) (ctrlLevel : Nat) (st : ValidState) :
      Instr → Option ValidState
    | .i32Const _ =>
        let stack' := ValType.i32 :: st.stack
        some { stack := stack', maxStack := max st.maxStack stack'.length, maxCtrl := st.maxCtrl }
    | .localGet idx =>
        match locals[idx]? with
        | some t =>
            let stack' := t :: st.stack
            some { stack := stack', maxStack := max st.maxStack stack'.length, maxCtrl := st.maxCtrl }
        | none => none
    | .localSet idx =>
        match st.stack, locals[idx]? with
        | top :: rest, some t =>
            if top == t then
              some { stack := rest, maxStack := st.maxStack, maxCtrl := st.maxCtrl }
            else
              none
        | _, _ => none
    | .binop _ =>
        match st.stack with
        | .i32 :: .i32 :: rest =>
            some { stack := .i32 :: rest, maxStack := st.maxStack, maxCtrl := st.maxCtrl }
        | _ => none
    | .ifElse bt thenInstrs elseInstrs =>
        match bt, st.stack with
        | .val .i32, .i32 :: rest => do
            let branchInit : ValidState := { stack := [], maxStack := 0, maxCtrl := 0 }
            let stThen ← validateInstrs locals (ctrlLevel + 1) branchInit thenInstrs
            let stElse ← validateInstrs locals (ctrlLevel + 1) branchInit elseInstrs
            if stThen.stack == [.i32] && stElse.stack == [.i32] then
              let peakBranchStack := rest.length + max stThen.maxStack stElse.maxStack
              let peakBranchCtrl := 1 + max stThen.maxCtrl stElse.maxCtrl
              some {
                stack := .i32 :: rest
                maxStack := max st.maxStack (max peakBranchStack (rest.length + 1))
                maxCtrl := max st.maxCtrl peakBranchCtrl
              }
            else
              none
        | _, _ => none

  /-- Validate an instruction sequence left-to-right. -/
  def validateInstrs (locals : List ValType) (ctrlLevel : Nat) (st : ValidState) :
      List Instr → Option ValidState
    | [] => some st
    | i :: is => do
        let st' ← validateInstr locals ctrlLevel st i
        validateInstrs locals ctrlLevel st' is
end

/-- Validate a module under the pinned WebAssembly Core 1.0 Milestone 1 profile. -/
def validateModuleProfile (m : Module) : Bool :=
  -- Forbidden sections must all be empty (no imports, WASI, memories, tables, globals, start, elems, datas)
  if !m.imports.isEmpty || !m.tables.isEmpty || !m.memories.isEmpty ||
     !m.globals.isEmpty || m.start.isSome || !m.elements.isEmpty || !m.datas.isEmpty then
    false
  else
    match m.types, m.funcs, m.exports, m.codes with
    | [ft], [typeIdx], [ex], [cb] =>
        if typeIdx != 0 then false
        else if ex.desc != .func 0 then false
        else if !Magnetite.MiniIR.isValidExportName ex.name then false
        else if ft.params.length > Magnetite.MiniIR.maxParams then false
        else if !ft.params.all (· == .i32) then false
        else if ft.results != [.i32] then false
        else if cb.extraLocalCount > Magnetite.MiniIR.maxExtraLocals then false
        else if !cb.locals.all (fun p => p.2 == .i32 && p.1 > 0) then false
        else
          let allLocals := ft.params ++ cb.extraLocalTypes
          match validateInstrs allLocals 0 { stack := [], maxStack := 0, maxCtrl := 0 } cb.body with
          | some finalSt =>
              finalSt.stack == [.i32] &&
              finalSt.maxStack ≤ Magnetite.MiniIR.maxStackDepth &&
              finalSt.maxCtrl ≤ Magnetite.MiniIR.maxControlDepth
          | none => false
    | _, _, _, _ => false

/-- Prop wrapper for profile validation. -/
def ValidProfileModule (m : Module) : Prop :=
  validateModuleProfile m = true

end Magnetite.Wasm.Validate
