import Magnetite.WasmV2.Syntax
import Magnetite.WasmV2.Validate

/-!
# WebAssembly Core 1.0 v2 Operational Semantics (`Magnetite.WasmV2.Semantics`)

Models:
- Pure runtime environment (empty imports, zero host functions, zero external effects);
- Deterministic module instantiation (`instantiate`);
- Fuel-bounded operational semantics (`execSInstr`, `execSInstrs`, `invoke`) supporting:
  - `i32` and `i64` values with Core 1.0 arithmetic, bitwise, shift, comparison, wrap/extend ops;
  - `memory 0` byte-addressed little-endian linear memory with exact Core 1.0 bounds checks
    (`ea = i + offset`, `ea + width ≤ mem.length`);
  - multi-function direct `call` with isolated callee locals;
  - structured `block`, `loop`, `if`/`else`, `br`, `br_table`, `return`, `unreachable`;
  - distinct outcomes `.ok`, `.trap`, `.outOfFuel` with `effects = []`.
-/

namespace Magnetite.WasmV2.Semantics

open Magnetite.WasmV2
open Magnetite.WasmV2.Validate

/-- External host effects (empty by construction for the pure v2 profile). -/
inductive ExternalEffect where
  | hostCall (id : Nat)
  deriving DecidableEq, Repr

/-- Explicit WebAssembly runtime trap categories. -/
inductive TrapReason where
  | unreachable
  | memoryOutOfBounds
  | stackUnderflow
  | typeMismatch
  | invalidLocalIndex
  | invalidFuncIndex
  | invalidLabel
  | arityMismatch
  | exportNotFound
  | unexpectedReturnStack
  | invalidModule
  deriving DecidableEq, Repr

/-- WebAssembly Core 1.0 integer runtime value. -/
inductive WasmVal where
  | i32 (v : UInt32)
  | i64 (v : UInt64)
  deriving DecidableEq, Repr

def WasmVal.ty : WasmVal → ValType
  | .i32 _ => .i32
  | .i64 _ => .i64

def WasmVal.zero : ValType → WasmVal
  | .i32 => .i32 0
  | .i64 => .i64 0

/-- Runtime execution statistics collected across execution steps. -/
structure ExecStats where
  steps : Nat
  peakStack : Nat
  peakCtrl : Nat
  effects : List ExternalEffect
  deriving DecidableEq, Repr

/-- Declared pure runtime environment (zero imports, zero host functions). -/
structure Environment where
  imports : List Unit := []
  deriving DecidableEq, Repr

def emptyEnv : Environment := { imports := [] }

/-- Instantiated WebAssembly function instance. -/
structure FuncInstance where
  funcType : FuncType
  extraLocalTypes : List ValType
  body : List SInstr
  deriving Repr

/-- Instantiated WebAssembly module instance in the pure environment. -/
structure ModuleInstance where
  funcs : List FuncInstance
  mem : Option (List UInt8)
  exports : List Export
  initEffects : List ExternalEffect
  deriving Repr

/-- Instantiate a validated WebAssembly Core 1.0 v2 module with initial linear memory bytes.
    If the module has no memory, `initMem` must be `[]`.
    If the module has memory 0 with limits `lim`, `initMem.length` must equal `lim.min * 65536`. -/
def instantiate (env : Environment) (m : Module) (initMem : List UInt8) :
    Option ModuleInstance :=
  if !env.imports.isEmpty || !validateModule m then none
  else
    let memOpt : Option (Option (List UInt8)) :=
      match m.memories with
      | [] => if initMem.isEmpty then some none else none
      | [lim] =>
          if initMem.length == lim.min.toNat * wasmPageSize then some (some initMem) else none
      | _ => none
    match memOpt with
    | none => none
    | some mem =>
        let rec buildFuncs : List UInt32 → List CodeBody → Option (List FuncInstance)
          | [], [] => some []
          | tidx :: tidxs, cb :: cbs =>
              match m.types[tidx.toNat]?, expandLocalGroups cb.localGroups, structureBody cb.body with
              | some ft, some extra, some sbody =>
                  match buildFuncs tidxs cbs with
                  | some rest => some ({ funcType := ft, extraLocalTypes := extra, body := sbody } :: rest)
                  | none => none
              | _, _, _ => none
          | _, _ => none
        match buildFuncs m.funcs m.codes with
        | none => none
        | some fis =>
            some {
              funcs := fis
              mem := mem
              exports := m.exports
              initEffects := []
            }

/-- Little-endian byte read (returns `none` on out-of-bounds). -/
def readBytesLE (mem : List UInt8) (addr width : Nat) : Option UInt64 :=
  if width > mem.length || addr > mem.length - width then none
  else
    let rec go (i : Nat) (acc : UInt64) : UInt64 :=
      if i < width then
        let b := (mem.getD (addr + i) 0).toUInt64
        go (i + 1) (acc ||| (b <<< UInt64.ofNat (i * 8)))
      else acc
    termination_by width - i
    some (go 0 0)

/-- Little-endian byte write (returns `none` on out-of-bounds). -/
def writeBytesLE (mem : List UInt8) (addr width : Nat) (val : UInt64) : Option (List UInt8) :=
  if width > mem.length || addr > mem.length - width then none
  else
    let rec go (i : Nat) (cur : List UInt8) : List UInt8 :=
      if i < width then
        let b : UInt8 := ((val >>> UInt64.ofNat (i * 8)) &&& 0xFF).toUInt8
        go (i + 1) (cur.set (addr + i) b)
      else cur
    termination_by width - i
    some (go 0 mem)

/-- Sign-extend low 8 bits to `UInt32`. -/
def sext32From8 (x : UInt64) : UInt32 :=
  let m := x &&& 0xFF
  (if (m &&& 0x80) != 0 then m ||| 0xFFFFFF00 else m).toUInt32

/-- Sign-extend low 16 bits to `UInt32`. -/
def sext32From16 (x : UInt64) : UInt32 :=
  let m := x &&& 0xFFFF
  (if (m &&& 0x8000) != 0 then m ||| 0xFFFF0000 else m).toUInt32

/-- Sign-extend low 8 bits to `UInt64`. -/
def sext64From8 (x : UInt64) : UInt64 :=
  let m := x &&& 0xFF
  if (m &&& 0x80) != 0 then m ||| 0xFFFFFFFFFFFFFF00 else m

/-- Sign-extend low 16 bits to `UInt64`. -/
def sext64From16 (x : UInt64) : UInt64 :=
  let m := x &&& 0xFFFF
  if (m &&& 0x8000) != 0 then m ||| 0xFFFFFFFFFFFF0000 else m

/-- Sign-extend low 32 bits to `UInt64`. -/
def sext64From32 (x : UInt64) : UInt64 :=
  let m := x &&& 0xFFFFFFFF
  if (m &&& 0x80000000) != 0 then m ||| 0xFFFFFFFF00000000 else m

/-- WebAssembly Core 1.0 `i32.shr_s`. -/
def i32ShrSVal (a b : UInt32) : UInt32 :=
  let sh : UInt32 := b &&& 31
  if sh == 0 then a
  else if (a &&& 0x80000000) != 0 then
    (a >>> sh) ||| ((0xFFFFFFFF : UInt32) <<< (32 - sh))
  else
    a >>> sh

/-- WebAssembly Core 1.0 `i64.shr_s`. -/
def i64ShrSVal (a b : UInt64) : UInt64 :=
  let sh : UInt64 := b &&& 63
  if sh == 0 then a
  else if (a &&& 0x8000000000000000) != 0 then
    (a >>> sh) ||| ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - sh))
  else
    a >>> sh

/-- Two's-complement signed less-than for `i32`. -/
def i32LtSVal (a b : UInt32) : Bool :=
  (a ^^^ 0x80000000) < (b ^^^ 0x80000000)

/-- Two's-complement signed less-than for `i64`. -/
def i64LtSVal (a b : UInt64) : Bool :=
  (a ^^^ 0x8000000000000000) < (b ^^^ 0x8000000000000000)

/-- Internal machine state during execution of a function activation. -/
structure ExecState where
  stack : List WasmVal
  locals : List WasmVal
  mem : Option (List UInt8)
  ctrlDepth : Nat
  peakStack : Nat
  peakCtrl : Nat
  steps : Nat
  effects : List ExternalEffect
  deriving DecidableEq, Repr

/-- Control-transfer outcome of executing a structured instruction or sequence. -/
inductive CtrlResult where
  | next (st : ExecState)
  | br (depth : Nat) (st : ExecState)
  | ret (val : WasmVal) (st : ExecState)
  | trap (reason : TrapReason)
  | outOfFuel
  deriving DecidableEq, Repr

/-- Top-level result of invoking an exported function. -/
inductive InvokeOutcome where
  | ok (result : WasmVal) (mem : Option (List UInt8)) (stats : ExecStats)
  | trap (reason : TrapReason)
  | outOfFuel
  deriving DecidableEq, Repr

/-- Pop `n` values from the stack in push order (left-to-right; last arg was on top). -/
def popArgs (n : Nat) (stack : List WasmVal) (acc : List WasmVal) :
    Option (List WasmVal × List WasmVal) :=
  match n with
  | 0 => some (acc, stack)
  | n' + 1 =>
      match stack with
      | [] => none
      | v :: rest => popArgs n' rest (v :: acc)

/-- Check that argument values match expected types pairwise. -/
def argsMatchTypes : List WasmVal → List ValType → Bool
  | [], [] => true
  | v :: vs, t :: ts => v.ty == t && argsMatchTypes vs ts
  | _, _ => false

/-- Push a single value onto `st`, updating `peakStack` and `steps`. -/
def pushVal (st : ExecState) (v : WasmVal) : ExecState :=
  let s' := v :: st.stack
  { st with stack := s', peakStack := max st.peakStack s'.length, steps := st.steps + 1 }

/-- Execute a single non-control, non-call instruction. -/
def execPlainOp (st : ExecState) (instr : Instr) : CtrlResult :=
  match instr with
  | .unreachable => .trap .unreachable
  | .br lbl => .br lbl.toNat { st with steps := st.steps + 1 }
  | .brTable tbl defLbl =>
      match st.stack with
      | .i32 idx :: rest =>
          let target := tbl.getD idx.toNat defLbl
          .br target.toNat { st with stack := rest, steps := st.steps + 1 }
      | _ :: _ => .trap .typeMismatch
      | [] => .trap .stackUnderflow
  | .ret =>
      match st.stack with
      | v :: rest => .ret v { st with stack := rest, steps := st.steps + 1 }
      | [] => .trap .stackUnderflow
  | .localGet idx =>
      match st.locals[idx.toNat]? with
      | some v => .next (pushVal st v)
      | none => .trap .invalidLocalIndex
  | .localSet idx =>
      match st.stack with
      | v :: rest =>
          match st.locals[idx.toNat]? with
          | some cur =>
              if v.ty == cur.ty then
                .next { st with stack := rest, locals := st.locals.set idx.toNat v, steps := st.steps + 1 }
              else .trap .typeMismatch
          | none => .trap .invalidLocalIndex
      | [] => .trap .stackUnderflow
  | .i32Const v => .next (pushVal st (.i32 v))
  | .i64Const v => .next (pushVal st (.i64 v))
  | .i32Load ma => execLoad st ma 4 (fun raw => .i32 raw.toUInt32)
  | .i32Load8S ma => execLoad st ma 1 (fun raw => .i32 (sext32From8 raw))
  | .i32Load8U ma => execLoad st ma 1 (fun raw => .i32 (raw &&& 0xFF).toUInt32)
  | .i32Load16S ma => execLoad st ma 2 (fun raw => .i32 (sext32From16 raw))
  | .i32Load16U ma => execLoad st ma 2 (fun raw => .i32 (raw &&& 0xFFFF).toUInt32)
  | .i64Load ma => execLoad st ma 8 (fun raw => .i64 raw)
  | .i64Load8S ma => execLoad st ma 1 (fun raw => .i64 (sext64From8 raw))
  | .i64Load8U ma => execLoad st ma 1 (fun raw => .i64 (raw &&& 0xFF))
  | .i64Load16S ma => execLoad st ma 2 (fun raw => .i64 (sext64From16 raw))
  | .i64Load16U ma => execLoad st ma 2 (fun raw => .i64 (raw &&& 0xFFFF))
  | .i64Load32S ma => execLoad st ma 4 (fun raw => .i64 (sext64From32 raw))
  | .i64Load32U ma => execLoad st ma 4 (fun raw => .i64 (raw &&& 0xFFFFFFFF))
  | .i32Store ma => execStoreI32 st ma 4
  | .i32Store8 ma => execStoreI32 st ma 1
  | .i32Store16 ma => execStoreI32 st ma 2
  | .i64Store ma => execStoreI64 st ma 8
  | .i64Store8 ma => execStoreI64 st ma 1
  | .i64Store16 ma => execStoreI64 st ma 2
  | .i64Store32 ma => execStoreI64 st ma 4
  | .i32Add => execI32Bin st (fun a b => .i32 (a + b))
  | .i32Sub => execI32Bin st (fun a b => .i32 (a - b))
  | .i32And => execI32Bin st (fun a b => .i32 (a &&& b))
  | .i32Or  => execI32Bin st (fun a b => .i32 (a ||| b))
  | .i32Xor => execI32Bin st (fun a b => .i32 (a ^^^ b))
  | .i32Shl => execI32Bin st (fun a b => .i32 (a <<< (b &&& 31)))
  | .i32ShrS => execI32Bin st (fun a b => .i32 (i32ShrSVal a b))
  | .i32ShrU => execI32Bin st (fun a b => .i32 (a >>> (b &&& 31)))
  | .i32Eq  => execI32Bin st (fun a b => .i32 (if a == b then 1 else 0))
  | .i32Ne  => execI32Bin st (fun a b => .i32 (if a != b then 1 else 0))
  | .i32LtS => execI32Bin st (fun a b => .i32 (if i32LtSVal a b then 1 else 0))
  | .i32LtU => execI32Bin st (fun a b => .i32 (if a < b then 1 else 0))
  | .i32GtS => execI32Bin st (fun a b => .i32 (if i32LtSVal b a then 1 else 0))
  | .i32GtU => execI32Bin st (fun a b => .i32 (if b < a then 1 else 0))
  | .i32LeS => execI32Bin st (fun a b => .i32 (if !i32LtSVal b a then 1 else 0))
  | .i32LeU => execI32Bin st (fun a b => .i32 (if a ≤ b then 1 else 0))
  | .i32GeS => execI32Bin st (fun a b => .i32 (if !i32LtSVal a b then 1 else 0))
  | .i32GeU => execI32Bin st (fun a b => .i32 (if b ≤ a then 1 else 0))
  | .i64Add => execI64Bin st (fun a b => .i64 (a + b))
  | .i64Sub => execI64Bin st (fun a b => .i64 (a - b))
  | .i64And => execI64Bin st (fun a b => .i64 (a &&& b))
  | .i64Or  => execI64Bin st (fun a b => .i64 (a ||| b))
  | .i64Xor => execI64Bin st (fun a b => .i64 (a ^^^ b))
  | .i64Shl => execI64Bin st (fun a b => .i64 (a <<< (b &&& 63)))
  | .i64ShrS => execI64Bin st (fun a b => .i64 (i64ShrSVal a b))
  | .i64ShrU => execI64Bin st (fun a b => .i64 (a >>> (b &&& 63)))
  | .i64Eq  => execI64Bin st (fun a b => .i32 (if a == b then 1 else 0))
  | .i64Ne  => execI64Bin st (fun a b => .i32 (if a != b then 1 else 0))
  | .i64LtS => execI64Bin st (fun a b => .i32 (if i64LtSVal a b then 1 else 0))
  | .i64LtU => execI64Bin st (fun a b => .i32 (if a < b then 1 else 0))
  | .i64GtS => execI64Bin st (fun a b => .i32 (if i64LtSVal b a then 1 else 0))
  | .i64GtU => execI64Bin st (fun a b => .i32 (if b < a then 1 else 0))
  | .i64LeS => execI64Bin st (fun a b => .i32 (if !i64LtSVal b a then 1 else 0))
  | .i64LeU => execI64Bin st (fun a b => .i32 (if a ≤ b then 1 else 0))
  | .i64GeS => execI64Bin st (fun a b => .i32 (if !i64LtSVal a b then 1 else 0))
  | .i64GeU => execI64Bin st (fun a b => .i32 (if b ≤ a then 1 else 0))
  | .i32WrapI64 =>
      match st.stack with
      | .i64 v :: rest => .next { st with stack := .i32 v.toUInt32 :: rest, steps := st.steps + 1 }
      | _ :: _ => .trap .typeMismatch
      | [] => .trap .stackUnderflow
  | .i64ExtendI32U =>
      match st.stack with
      | .i32 v :: rest => .next { st with stack := .i64 v.toUInt64 :: rest, steps := st.steps + 1 }
      | _ :: _ => .trap .typeMismatch
      | [] => .trap .stackUnderflow
  | .i64ExtendI32S =>
      match st.stack with
      | .i32 v :: rest => .next { st with stack := .i64 (sext64From32 v.toUInt64) :: rest, steps := st.steps + 1 }
      | _ :: _ => .trap .typeMismatch
      | [] => .trap .stackUnderflow
  | _ => .trap .invalidModule
where
  execLoad (st : ExecState) (ma : MemArg) (width : Nat) (conv : UInt64 → WasmVal) : CtrlResult :=
    match st.mem, st.stack with
    | some mem, .i32 addr :: rest =>
        match readBytesLE mem (addr.toNat + ma.offset.toNat) width with
        | some raw =>
            .next { st with stack := conv raw :: rest, steps := st.steps + 1 }
        | none => .trap .memoryOutOfBounds
    | none, _ => .trap .memoryOutOfBounds
    | some _, _ :: _ => .trap .typeMismatch
    | some _, [] => .trap .stackUnderflow
  execStoreI32 (st : ExecState) (ma : MemArg) (width : Nat) : CtrlResult :=
    match st.mem, st.stack with
    | some mem, .i32 val :: .i32 addr :: rest =>
        match writeBytesLE mem (addr.toNat + ma.offset.toNat) width val.toUInt64 with
        | some mem' =>
            .next { st with stack := rest, mem := some mem', steps := st.steps + 1 }
        | none => .trap .memoryOutOfBounds
    | none, _ => .trap .memoryOutOfBounds
    | some _, [_] | some _, [] => .trap .stackUnderflow
    | some _, _ => .trap .typeMismatch
  execStoreI64 (st : ExecState) (ma : MemArg) (width : Nat) : CtrlResult :=
    match st.mem, st.stack with
    | some mem, .i64 val :: .i32 addr :: rest =>
        match writeBytesLE mem (addr.toNat + ma.offset.toNat) width val with
        | some mem' =>
            .next { st with stack := rest, mem := some mem', steps := st.steps + 1 }
        | none => .trap .memoryOutOfBounds
    | none, _ => .trap .memoryOutOfBounds
    | some _, [_] | some _, [] => .trap .stackUnderflow
    | some _, _ => .trap .typeMismatch
  execI32Bin (st : ExecState) (f : UInt32 → UInt32 → WasmVal) : CtrlResult :=
    match st.stack with
    | .i32 rhs :: .i32 lhs :: rest =>
        .next { st with stack := f lhs rhs :: rest, steps := st.steps + 1 }
    | [_] | [] => .trap .stackUnderflow
    | _ => .trap .typeMismatch
  execI64Bin (st : ExecState) (f : UInt64 → UInt64 → WasmVal) : CtrlResult :=
    match st.stack with
    | .i64 rhs :: .i64 lhs :: rest =>
        .next { st with stack := f lhs rhs :: rest, steps := st.steps + 1 }
    | [_] | [] => .trap .stackUnderflow
    | _ => .trap .typeMismatch

/--
Fuel-bounded structured WebAssembly Core 1.0 operational semantics.
`fuel` strictly decreases on every recursive call, loop re-entry, and function invocation,
so termination is immediate with zero partiality axioms.
-/
def execSInstrs (funcs : List FuncInstance) : Nat → ExecState → List SInstr → CtrlResult
  | 0, _, _ => .outOfFuel
  | _ + 1, st, [] => .next st
  | fuel + 1, st, sinstr :: rest =>
      match sinstr with
      | .plain (.call fidx) =>
          match funcs[fidx.toNat]? with
          | none => .trap .invalidFuncIndex
          | some fn =>
              match popArgs fn.funcType.params.length st.stack [] with
              | none => .trap .stackUnderflow
              | some (args, srest) =>
                  if !argsMatchTypes args fn.funcType.params then
                    .trap .typeMismatch
                  else
                    let calleeLocals := args ++ fn.extraLocalTypes.map WasmVal.zero
                    let calleeSt : ExecState := {
                      stack := []
                      locals := calleeLocals
                      mem := st.mem
                      ctrlDepth := st.ctrlDepth + 1
                      peakStack := st.peakStack
                      peakCtrl := max st.peakCtrl (st.ctrlDepth + 1)
                      steps := st.steps + 1
                      effects := st.effects
                    }
                    match execSInstrs funcs fuel calleeSt fn.body with
                    | .ret rv retSt =>
                        match fn.funcType.results with
                        | [rt] =>
                            if rv.ty == rt then
                              let stack' := rv :: srest
                              let st' : ExecState := {
                                stack := stack'
                                locals := st.locals
                                mem := retSt.mem
                                ctrlDepth := st.ctrlDepth
                                peakStack := max retSt.peakStack stack'.length
                                peakCtrl := retSt.peakCtrl
                                steps := retSt.steps
                                effects := retSt.effects
                              }
                              execSInstrs funcs fuel st' rest
                            else .trap .typeMismatch
                        | _ => .trap .unexpectedReturnStack
                    | .next retSt =>
                        let resOpt : Option (List WasmVal) :=
                          match fn.funcType.results, retSt.stack with
                          | [], [] => some srest
                          | [rt], [rv] => if rv.ty == rt then some (rv :: srest) else none
                          | _, _ => none
                        match resOpt with
                        | none => .trap .unexpectedReturnStack
                        | some stack' =>
                            let st' : ExecState := {
                              stack := stack'
                              locals := st.locals
                              mem := retSt.mem
                              ctrlDepth := st.ctrlDepth
                              peakStack := max retSt.peakStack stack'.length
                              peakCtrl := retSt.peakCtrl
                              steps := retSt.steps
                              effects := retSt.effects
                            }
                            execSInstrs funcs fuel st' rest
                    | .br _ _ => .trap .invalidLabel
                    | .trap r => .trap r
                    | .outOfFuel => .outOfFuel
      | .plain i =>
          match execPlainOp st i with
          | .next st' => execSInstrs funcs fuel st' rest
          | .br d st' => .br d st'
          | .ret v st' => .ret v st'
          | .trap r => .trap r
          | .outOfFuel => .outOfFuel
      | .block _ body =>
          let entered : ExecState := {
            st with
            ctrlDepth := st.ctrlDepth + 1
            peakCtrl := max st.peakCtrl (st.ctrlDepth + 1)
            steps := st.steps + 1
          }
          match execSInstrs funcs fuel entered body with
          | .next after | .br 0 after =>
              execSInstrs funcs fuel { after with ctrlDepth := st.ctrlDepth } rest
          | .br (d + 1) after => .br d { after with ctrlDepth := st.ctrlDepth }
          | .ret v after => .ret v after
          | .trap r => .trap r
          | .outOfFuel => .outOfFuel
      | .loop bt body =>
          let entered : ExecState := {
            st with
            ctrlDepth := st.ctrlDepth + 1
            peakCtrl := max st.peakCtrl (st.ctrlDepth + 1)
            steps := st.steps + 1
          }
          match execSInstrs funcs fuel entered body with
          | .next after =>
              execSInstrs funcs fuel { after with ctrlDepth := st.ctrlDepth } rest
          | .br 0 after =>
              execSInstrs funcs fuel { after with ctrlDepth := st.ctrlDepth } (.loop bt body :: rest)
          | .br (d + 1) after => .br d { after with ctrlDepth := st.ctrlDepth }
          | .ret v after => .ret v after
          | .trap r => .trap r
          | .outOfFuel => .outOfFuel
      | .ifElse _ thenBody elseBody =>
          match st.stack with
          | .i32 cond :: srest =>
              let entered : ExecState := {
                st with
                stack := srest
                ctrlDepth := st.ctrlDepth + 1
                peakCtrl := max st.peakCtrl (st.ctrlDepth + 1)
                steps := st.steps + 1
              }
              let branch := if cond != 0 then thenBody else elseBody
              match execSInstrs funcs fuel entered branch with
              | .next after | .br 0 after =>
                  execSInstrs funcs fuel { after with ctrlDepth := st.ctrlDepth } rest
              | .br (d + 1) after => .br d { after with ctrlDepth := st.ctrlDepth }
              | .ret v after => .ret v after
              | .trap r => .trap r
              | .outOfFuel => .outOfFuel
          | _ :: _ => .trap .typeMismatch
          | [] => .trap .stackUnderflow

/-- Invoke an exported function by name on typed arguments with a finite step budget `fuel`. -/
def invoke (inst : ModuleInstance) (exportName : List UInt8)
    (args : List WasmVal) (fuel : Nat) : InvokeOutcome :=
  match inst.exports.find? (fun ex => ex.name == exportName) with
  | none => .trap .exportNotFound
  | some ex =>
      match ex.desc with
      | .mem _ => .trap .exportNotFound
      | .func fidx =>
          match inst.funcs[fidx.toNat]? with
          | none => .trap .invalidFuncIndex
          | some fn =>
              if args.length != fn.funcType.params.length then
                .trap .arityMismatch
              else if !argsMatchTypes args fn.funcType.params then
                .trap .typeMismatch
              else
                let initLocals := args ++ fn.extraLocalTypes.map WasmVal.zero
                let initState : ExecState := {
                  stack := []
                  locals := initLocals
                  mem := inst.mem
                  ctrlDepth := 1
                  peakStack := 0
                  peakCtrl := 1
                  steps := 0
                  effects := inst.initEffects
                }
                match execSInstrs inst.funcs fuel initState fn.body with
                | .ret rv finalSt =>
                    match fn.funcType.results with
                    | [rt] =>
                        if rv.ty == rt then
                          .ok rv finalSt.mem {
                            steps := finalSt.steps
                            peakStack := finalSt.peakStack
                            peakCtrl := finalSt.peakCtrl
                            effects := finalSt.effects
                          }
                        else .trap .typeMismatch
                    | _ => .trap .unexpectedReturnStack
                | .next finalSt =>
                    match fn.funcType.results, finalSt.stack with
                    | [rt], [rv] =>
                        if rv.ty == rt then
                          .ok rv finalSt.mem {
                            steps := finalSt.steps
                            peakStack := finalSt.peakStack
                            peakCtrl := finalSt.peakCtrl
                            effects := finalSt.effects
                          }
                        else .trap .typeMismatch
                    | _, _ => .trap .unexpectedReturnStack
                | .br _ _ => .trap .invalidLabel
                | .trap r => .trap r
                | .outOfFuel => .outOfFuel

end Magnetite.WasmV2.Semantics
