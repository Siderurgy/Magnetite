import Magnetite.Wasm.Syntax
import Magnetite.Wasm.Validate

/-
  Magnetite Milestone 1 — Pinned WebAssembly Core 1.0 Instantiation & Operational Semantics (§4).

  Models:
  - Declared pure environment (empty imports, no host services, no external effects);
  - Deterministic module instantiation (§4.5.3);
  - Bounded small-step/fuel operational semantics (§4.4) explicitly recording:
    * termination step count,
    * trap absence (distinct `ok` vs `trap` vs `outOfFuel`),
    * zero external effects (`effects = []`),
    * exact local count,
    * peak operand-stack depth across every single instruction step,
    * peak control-frame nesting depth across every single instruction step.
-/

namespace Magnetite.Wasm.Semantics

open Magnetite.Wasm

/-- External host effects (empty by construction for Milestone 1 pure profile). -/
inductive ExternalEffect where
  | hostCall (id : Nat)
  deriving DecidableEq, Repr

/-- Explicit WebAssembly runtime trap categories. -/
inductive TrapReason where
  | stackUnderflow
  | invalidLocalIndex
  | invalidBlockType
  | arityMismatch
  | exportNotFound
  | unexpectedReturnStack
  deriving DecidableEq, Repr

/-- Runtime execution statistics collected across every execution step. -/
structure ExecStats where
  steps : Nat
  localsCount : Nat
  peakStack : Nat
  peakCtrl : Nat
  effects : List ExternalEffect
  deriving DecidableEq, Repr

/-- Result of invoking an exported function. -/
inductive InvokeOutcome where
  | ok (result : UInt32) (stats : ExecStats)
  | trap (reason : TrapReason)
  | outOfFuel
  deriving DecidableEq, Repr

/-- Internal machine state during instruction execution. -/
structure ExecState where
  stack : List UInt32
  locals : List UInt32
  ctrlDepth : Nat
  peakStack : Nat
  peakCtrl : Nat
  steps : Nat
  effects : List ExternalEffect
  deriving DecidableEq, Repr

/-- Internal outcome of executing an instruction sequence. -/
inductive StepOutcome where
  | ok (st : ExecState)
  | trap (reason : TrapReason)
  | outOfFuel
  deriving DecidableEq, Repr

/-- Declared pure runtime environment (zero imports, zero host functions). -/
structure Environment where
  imports : List Unit := []
  deriving DecidableEq, Repr

def emptyEnv : Environment := { imports := [] }

/-- Instantiated WebAssembly function instance (§4.2.6). -/
structure FuncInstance where
  funcType : FuncType
  extraLocals : Nat
  body : List Instr
  deriving Repr

/-- Instantiated WebAssembly module instance (§4.2.5) in the declared pure environment. -/
structure ModuleInstance where
  funcs : List FuncInstance
  exports : List Export
  initEffects : List ExternalEffect
  deriving Repr

/--
  Instantiate a WebAssembly module in the declared environment (§4.5.3).
  Succeeds without traps or external effects whenever imports/tables/memories/globals/start
  are absent and the declared function/code/type indices are consistent.
-/
def instantiate (env : Environment) (m : Module) : Option ModuleInstance :=
  if !env.imports.isEmpty then none
  else if !m.imports.isEmpty || !m.tables.isEmpty || !m.memories.isEmpty ||
          !m.globals.isEmpty || m.start.isSome || !m.elements.isEmpty || !m.datas.isEmpty then
    none
  else if m.funcs.length != m.codes.length then
    none
  else
    match m.types, m.funcs, m.codes with
    | [ft], [0], [cb] =>
        some {
          funcs := [{ funcType := ft, extraLocals := cb.extraLocalCount, body := cb.body }]
          exports := m.exports
          initEffects := []
        }
    | _, _, _ => none

/-- Pure WebAssembly Core 1.0 `i32` binary/relational operation semantics (§4.3.2). -/
def evalWasmBinOp (op : BinOp) (lhs rhs : UInt32) : UInt32 :=
  match op with
  | .i32Add => lhs + rhs
  | .i32Sub => lhs - rhs
  | .i32And => lhs &&& rhs
  | .i32Or => lhs ||| rhs
  | .i32Xor => lhs ^^^ rhs
  | .i32Shl => lhs <<< (rhs &&& 31)
  | .i32ShrU => lhs >>> (rhs &&& 31)
  | .i32Eq => if lhs == rhs then 1 else 0
  | .i32Ne => if lhs != rhs then 1 else 0
  | .i32LtU => if lhs < rhs then 1 else 0
  | .i32LeU => if lhs ≤ rhs then 1 else 0
  | .i32GtU => if lhs > rhs then 1 else 0
  | .i32GeU => if lhs ≥ rhs then 1 else 0

/--
  Fuel-bounded WebAssembly Core 1.0 instruction evaluator tracking exact step count,
  peak operand-stack depth, peak control nesting depth, and external effects.
-/
def execInstrs : Nat → ExecState → List Instr → StepOutcome
  | 0, _, _ => .outOfFuel
  | _ + 1, st, [] => .ok st
  | fuel + 1, st, instr :: rest =>
      match instr with
      | .i32Const v =>
          let stack' := v :: st.stack
          let st' : ExecState := {
            stack := stack'
            locals := st.locals
            ctrlDepth := st.ctrlDepth
            peakStack := max st.peakStack stack'.length
            peakCtrl := st.peakCtrl
            steps := st.steps + 1
            effects := st.effects
          }
          execInstrs fuel st' rest
      | .localGet idx =>
          match st.locals[idx]? with
          | some v =>
              let stack' := v :: st.stack
              let st' : ExecState := {
                stack := stack'
                locals := st.locals
                ctrlDepth := st.ctrlDepth
                peakStack := max st.peakStack stack'.length
                peakCtrl := st.peakCtrl
                steps := st.steps + 1
                effects := st.effects
              }
              execInstrs fuel st' rest
          | none => .trap .invalidLocalIndex
      | .localSet idx =>
          match st.stack with
          | v :: srest =>
              if idx < st.locals.length then
                let st' : ExecState := {
                  stack := srest
                  locals := st.locals.set idx v
                  ctrlDepth := st.ctrlDepth
                  peakStack := st.peakStack
                  peakCtrl := st.peakCtrl
                  steps := st.steps + 1
                  effects := st.effects
                }
                execInstrs fuel st' rest
              else
                .trap .invalidLocalIndex
          | [] => .trap .stackUnderflow
      | .binop op =>
          match st.stack with
          | rhs :: lhs :: srest =>
              let res := evalWasmBinOp op lhs rhs
              let st' : ExecState := {
                stack := res :: srest
                locals := st.locals
                ctrlDepth := st.ctrlDepth
                peakStack := st.peakStack
                peakCtrl := st.peakCtrl
                steps := st.steps + 1
                effects := st.effects
              }
              execInstrs fuel st' rest
          | _ => .trap .stackUnderflow
      | .ifElse bt thenInstrs elseInstrs =>
          match bt, st.stack with
          | .val .i32, cond :: srest =>
              let ctrl' := st.ctrlDepth + 1
              let entered : ExecState := {
                stack := srest
                locals := st.locals
                ctrlDepth := ctrl'
                peakStack := st.peakStack
                peakCtrl := max st.peakCtrl ctrl'
                steps := st.steps + 1
                effects := st.effects
              }
              let branch := if cond ≠ 0 then thenInstrs else elseInstrs
              match execInstrs fuel entered branch with
              | .ok afterBranch =>
                  let exited : ExecState := {
                    stack := afterBranch.stack
                    locals := afterBranch.locals
                    ctrlDepth := st.ctrlDepth
                    peakStack := afterBranch.peakStack
                    peakCtrl := afterBranch.peakCtrl
                    steps := afterBranch.steps + 1
                    effects := afterBranch.effects
                  }
                  execInstrs fuel exited rest
              | .trap r => .trap r
              | .outOfFuel => .outOfFuel
          | .val .i32, [] => .trap .stackUnderflow
          | _, _ => .trap .invalidBlockType

/-- Invoke an exported function by name on 32-bit arguments with a finite step budget `fuel`. -/
def invoke (inst : ModuleInstance) (exportName : List UInt8)
    (args : List UInt32) (fuel : Nat) : InvokeOutcome :=
  match inst.exports.find? (fun ex => ex.name == exportName) with
  | none => .trap .exportNotFound
  | some ex =>
      match ex.desc with
      | .func fidx =>
          match inst.funcs[fidx]? with
          | none => .trap .exportNotFound
          | some fn =>
              if args.length != fn.funcType.params.length then
                .trap .arityMismatch
              else
                let initLocals := args ++ List.replicate fn.extraLocals 0
                let initState : ExecState := {
                  stack := []
                  locals := initLocals
                  ctrlDepth := 1
                  peakStack := 0
                  peakCtrl := 1
                  steps := 0
                  effects := inst.initEffects
                }
                match execInstrs fuel initState fn.body with
                | .ok finalSt =>
                    match finalSt.stack with
                    | [res] =>
                        .ok res {
                          steps := finalSt.steps
                          localsCount := finalSt.locals.length
                          peakStack := finalSt.peakStack
                          peakCtrl := finalSt.peakCtrl
                          effects := finalSt.effects
                        }
                    | _ => .trap .unexpectedReturnStack
                | .trap r => .trap r
                | .outOfFuel => .outOfFuel

end Magnetite.Wasm.Semantics
