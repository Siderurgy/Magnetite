import Magnetite.MiniIRv2.Spec
import Magnetite.WasmV2.Syntax
import Magnetite.WasmV2.Binary

/-!
# WebAssembly Core 1.0 v2 Gate 2 Translation-Validator Specification (`Magnetite.WasmV2.ValidatorSpec`)

Exact Lean 4 mirror of `crates/magnetite-v2-validator/src/wasm_val.rs`.

Strictly decodes raw `.wasm` bytes with `Binary.decodeWasmV2Module` and validates that they
implement an optimized `MiniIR v2` module under an untrusted `WasmV2Plan` using the canonical
structured CFG dispatcher encoding.
-/

namespace Magnetite.WasmV2.ValidatorSpec

open Magnetite.MiniIRv2
open Magnetite.WasmV2
open Magnetite.WasmV2.Binary

def noVal : UInt32 := 0xFFFFFFFF

/-- Untrusted per-function local allocation plan checked by Gate 2 (`validateWasmV2`). -/
structure WasmV2FuncPlan where
  /-- Local index assigned to each SSA value ID (`0..f.valueTypes.length`). -/
  valLocals : List UInt32
  /-- Local index of the block-dispatcher program counter (`i32`, must be the last local). -/
  pcLocal : UInt32
  deriving DecidableEq, Repr

/-- Complete untrusted WebAssembly Core 1.0 codegen plan checked by Gate 2. -/
structure WasmV2Plan where
  funcs : List WasmV2FuncPlan
  deriving DecidableEq, Repr

/-- Map a `MiniIR v2` scalar integer type to its WebAssembly Core 1.0 carrier type. -/
def wasmValType (ty : IntTy) : ValType :=
  if ty.is64 then .i64 else .i32

/-- Exact 64 KiB page count for a `memSize` (returns `0` when `memSize = 0`). -/
def wasmMemPages (memSize : Nat) : Nat :=
  if memSize == 0 then 0 else ((memSize - 1) / wasmPageSize) + 1

/-- Natural `log2(alignment)` for a `MemWidth`. -/
def memWidthAlignLog2 : MemWidth → UInt32
  | .byte  => 0
  | .half  => 1
  | .word  => 2
  | .dword => 3

def memargMatches (m : MemArg) (width : MemWidth) : Bool :=
  m.align == memWidthAlignLog2 width && m.offset == 0

def expectInstr (body : List Instr) (pos : Nat) : Option (Instr × Nat) :=
  match body[pos]? with
  | none => none
  | some ins => some (ins, pos + 1)

def expectLocalGet (body : List Instr) (pos : Nat) (expected : UInt32) : Option Nat :=
  match expectInstr body pos with
  | some (.localGet idx, np) => if idx == expected then some np else none
  | _ => none

def expectLocalSet (body : List Instr) (pos : Nat) (expected : UInt32) : Option Nat :=
  match expectInstr body pos with
  | some (.localSet idx, np) => if idx == expected then some np else none
  | _ => none

def expectI32Const (body : List Instr) (pos : Nat) (expected : UInt32) : Option Nat :=
  match expectInstr body pos with
  | some (.i32Const v, np) => if v == expected then some np else none
  | _ => none

def expectI64Const (body : List Instr) (pos : Nat) (expected : UInt64) : Option Nat :=
  match expectInstr body pos with
  | some (.i64Const v, np) => if v == expected then some np else none
  | _ => none

def expectI32Mask (body : List Instr) (pos : Nat) (mask : UInt32) : Option Nat :=
  match expectI32Const body pos mask with
  | none => none
  | some p1 =>
      match expectInstr body p1 with
      | some (.i32And, p2) => some p2
      | _ => none

def expectI32SextFromBits (body : List Instr) (pos : Nat) (widthBits : Nat) : Option Nat :=
  if widthBits == 32 then some pos
  else if widthBits == 16 || widthBits == 8 then
    let sh : UInt32 := if widthBits == 16 then 16 else 24
    match expectI32Const body pos sh with
    | none => none
    | some p1 =>
        match expectInstr body p1 with
        | some (.i32Shl, p2) =>
            match expectI32Const body p2 sh with
            | none => none
            | some p3 =>
                match expectInstr body p3 with
                | some (.i32ShrS, p4) => some p4
                | _ => none
        | _ => none
  else none

def matchesI32BinOp (instr : Instr) (op : BinOpV2) : Bool :=
  match op, instr with
  | .add,  .i32Add  => true
  | .sub,  .i32Sub  => true
  | .and,  .i32And  => true
  | .or,   .i32Or   => true
  | .xor,  .i32Xor  => true
  | .shl,  .i32Shl  => true
  | .shrU, .i32ShrU => true
  | .shrS, .i32ShrS => true
  | .eq,   .i32Eq   => true
  | .ne,   .i32Ne   => true
  | .ltU,  .i32LtU  => true
  | .leU,  .i32LeU  => true
  | .gtU,  .i32GtU  => true
  | .geU,  .i32GeU  => true
  | .ltS,  .i32LtS  => true
  | .leS,  .i32LeS  => true
  | .gtS,  .i32GtS  => true
  | .geS,  .i32GeS  => true
  | _, _ => false

def matchesI64BinOp (instr : Instr) (op : BinOpV2) : Bool :=
  match op, instr with
  | .add,  .i64Add  => true
  | .sub,  .i64Sub  => true
  | .and,  .i64And  => true
  | .or,   .i64Or   => true
  | .xor,  .i64Xor  => true
  | .shl,  .i64Shl  => true
  | .shrU, .i64ShrU => true
  | .shrS, .i64ShrS => true
  | .eq,   .i64Eq   => true
  | .ne,   .i64Ne   => true
  | .ltU,  .i64LtU  => true
  | .leU,  .i64LeU  => true
  | .gtU,  .i64GtU  => true
  | .geU,  .i64GeU  => true
  | .ltS,  .i64LtS  => true
  | .leS,  .i64LeS  => true
  | .gtS,  .i64GtS  => true
  | .geS,  .i64GeS  => true
  | _, _ => false

def matchesLoadInstr (instr : Instr) (width : MemWidth) (signed : Bool) (dstIs64 : Bool) : Bool :=
  if dstIs64 then
    match width, signed, instr with
    | .byte,  false, .i64Load8U m  => memargMatches m width
    | .byte,  true,  .i64Load8S m  => memargMatches m width
    | .half,  false, .i64Load16U m => memargMatches m width
    | .half,  true,  .i64Load16S m => memargMatches m width
    | .word,  false, .i64Load32U m => memargMatches m width
    | .word,  true,  .i64Load32S m => memargMatches m width
    | .dword, _,     .i64Load m    => memargMatches m width
    | _, _, _ => false
  else
    match width, signed, instr with
    | .byte, false, .i32Load8U m  => memargMatches m width
    | .byte, true,  .i32Load8S m  => memargMatches m width
    | .half, false, .i32Load16U m => memargMatches m width
    | .half, true,  .i32Load16S m => memargMatches m width
    | .word, _,     .i32Load m    => memargMatches m width
    | _, _, _ => false

def matchesStoreInstr (instr : Instr) (width : MemWidth) (valIs64 : Bool) : Bool :=
  if valIs64 then
    match width, instr with
    | .byte,  .i64Store8 m  => memargMatches m width
    | .half,  .i64Store16 m => memargMatches m width
    | .word,  .i64Store32 m => memargMatches m width
    | .dword, .i64Store m   => memargMatches m width
    | _, _ => false
  else
    match width, instr with
    | .byte, .i32Store8 m  => memargMatches m width
    | .half, .i32Store16 m => memargMatches m width
    | .word, .i32Store m   => memargMatches m width
    | _, _ => false

def valLoc (fp : WasmV2FuncPlan) (ssaId : Nat) : Option UInt32 :=
  fp.valLocals[ssaId]?

def checkHolding (localHolding : List UInt32) (fp : WasmV2FuncPlan) (ssaId : Nat) : Option UInt32 :=
  match valLoc fp ssaId with
  | none => none
  | some loc =>
      match localHolding[loc.toNat]? with
      | some h => if h.toNat == ssaId then some loc else none
      | none => none

def setHolding (localHolding : List UInt32) (loc : UInt32) (ssaId : UInt32) :
    Option (List UInt32) :=
  if loc.toNat ≥ localHolding.length then none
  else some (localHolding.set loc.toNat ssaId)

def checkNarrowBinaryOps (body : List Instr) (pos : Nat) (lLoc rLoc : UInt32)
    (op : BinOpV2) (opTy : IntTy) : Option Nat :=
  let widthBits := opTy.bitWidth
  let mask : UInt32 := opTy.mask.toUInt32
  let shiftMask : UInt32 := opTy.shiftMask
  match op with
  | .add | .sub =>
      match expectLocalGet body pos lLoc with
      | none => none
      | some p1 =>
          match expectLocalGet body p1 rLoc with
          | none => none
          | some p2 =>
              match expectInstr body p2 with
              | some (ins, p3) =>
                  if matchesI32BinOp ins op then expectI32Mask body p3 mask else none
              | none => none
  | .and | .or | .xor | .eq | .ne | .ltU | .leU | .gtU | .geU =>
      match expectLocalGet body pos lLoc with
      | none => none
      | some p1 =>
          match expectLocalGet body p1 rLoc with
          | none => none
          | some p2 =>
              match expectInstr body p2 with
              | some (ins, p3) => if matchesI32BinOp ins op then some p3 else none
              | none => none
  | .shl =>
      match expectLocalGet body pos lLoc with
      | none => none
      | some p1 =>
          match expectLocalGet body p1 rLoc with
          | none => none
          | some p2 =>
              match expectI32Mask body p2 shiftMask with
              | none => none
              | some p3 =>
                  match expectInstr body p3 with
                  | some (.i32Shl, p4) => expectI32Mask body p4 mask
                  | _ => none
  | .shrU =>
      match expectLocalGet body pos lLoc with
      | none => none
      | some p1 =>
          match expectLocalGet body p1 rLoc with
          | none => none
          | some p2 =>
              match expectI32Mask body p2 shiftMask with
              | none => none
              | some p3 =>
                  match expectInstr body p3 with
                  | some (.i32ShrU, p4) => some p4
                  | _ => none
  | .shrS =>
      match expectLocalGet body pos lLoc with
      | none => none
      | some p1 =>
          match expectI32SextFromBits body p1 widthBits with
          | none => none
          | some p2 =>
              match expectLocalGet body p2 rLoc with
              | none => none
              | some p3 =>
                  match expectI32Mask body p3 shiftMask with
                  | none => none
                  | some p4 =>
                      match expectInstr body p4 with
                      | some (.i32ShrS, p5) => expectI32Mask body p5 mask
                      | _ => none
  | .ltS | .leS | .gtS | .geS =>
      match expectLocalGet body pos lLoc with
      | none => none
      | some p1 =>
          match expectI32SextFromBits body p1 widthBits with
          | none => none
          | some p2 =>
              match expectLocalGet body p2 rLoc with
              | none => none
              | some p3 =>
                  match expectI32SextFromBits body p3 widthBits with
                  | none => none
                  | some p4 =>
                      match expectInstr body p4 with
                      | some (ins, p5) => if matchesI32BinOp ins op then some p5 else none
                      | none => none

def checkBinaryOps (body : List Instr) (pos : Nat) (lLoc rLoc : UInt32)
    (op : BinOpV2) (opTy : IntTy) : Option Nat :=
  if opTy.is64 then
    match expectLocalGet body pos lLoc with
    | none => none
    | some p1 =>
        match expectLocalGet body p1 rLoc with
        | none => none
        | some p2 =>
            match expectInstr body p2 with
            | some (ins, p3) => if matchesI64BinOp ins op then some p3 else none
            | none => none
  else if opTy.bitWidth == 32 then
    match expectLocalGet body pos lLoc with
    | none => none
    | some p1 =>
        match expectLocalGet body p1 rLoc with
        | none => none
        | some p2 =>
            match expectInstr body p2 with
            | some (ins, p3) => if matchesI32BinOp ins op then some p3 else none
            | none => none
  else
    checkNarrowBinaryOps body pos lLoc rLoc op opTy

def checkCastOps (body : List Instr) (pos : Nat) (sLoc : UInt32)
    (op : CastOp) (srcTy dstTy : IntTy) : Option Nat :=
  match expectLocalGet body pos sLoc with
  | none => none
  | some p1 =>
      let sw := srcTy.bitWidth
      let dw := dstTy.bitWidth
      match op with
      | .bitcast => if sw != dw then none else some p1
      | .trunc =>
          if sw ≤ dw then none
          else
            let p2Opt :=
              if sw == 64 then
                match expectInstr body p1 with
                | some (.i32WrapI64, np) => some np
                | _ => none
              else some p1
            match p2Opt with
            | none => none
            | some p2 => if dw < 32 then expectI32Mask body p2 dstTy.mask.toUInt32 else some p2
      | .zext =>
          if sw ≥ dw then none
          else if dw == 64 then
            match expectInstr body p1 with
            | some (.i64ExtendI32U, np) => some np
            | _ => none
          else some p1
      | .sext =>
          if sw ≥ dw then none
          else
            let p2Opt := if sw < 32 then expectI32SextFromBits body p1 sw else some p1
            match p2Opt with
            | none => none
            | some p2 =>
                if dw == 64 then
                  match expectInstr body p2 with
                  | some (.i64ExtendI32S, np) => some np
                  | _ => none
                else if dw < 32 then expectI32Mask body p2 dstTy.mask.toUInt32
                else some p2

def checkCallArgsGetGo (body : List Instr) (fp : WasmV2FuncPlan)
    (localHolding : List UInt32) (args : List Nat) : Nat → Nat → Nat → Option Nat
  | 0, pos, _ => some pos
  | fuel + 1, pos, ai =>
      match args[ai]? with
      | none => some pos
      | some a =>
          match checkHolding localHolding fp a with
          | none => none
          | some aLoc =>
              match expectLocalGet body pos aLoc with
              | none => none
              | some nextPos => checkCallArgsGetGo body fp localHolding args fuel nextPos (ai + 1)

def checkCallArgsGet (body : List Instr) (pos : Nat) (fp : WasmV2FuncPlan)
    (localHolding : List UInt32) (args : List Nat) (ai : Nat) : Option Nat :=
  checkCallArgsGetGo body fp localHolding args (args.length - ai) pos ai

theorem checkCallArgsGet_unfold (body : List Instr) (pos : Nat) (fp : WasmV2FuncPlan)
    (localHolding : List UInt32) (args : List Nat) (ai : Nat) :
    checkCallArgsGet body pos fp localHolding args ai =
      match args[ai]? with
      | none => some pos
      | some a =>
          match checkHolding localHolding fp a with
          | none => none
          | some aLoc =>
              match expectLocalGet body pos aLoc with
              | none => none
              | some nextPos => checkCallArgsGet body nextPos fp localHolding args (ai + 1) := by
  unfold checkCallArgsGet
  cases h : args[ai]? with
  | none =>
      have hz : args.length - ai = 0 := by
        have := List.getElem?_eq_none_iff.mp h; omega
      rw [hz]; rfl
  | some a =>
      have hlt := (List.getElem?_eq_some_iff.mp h).1
      have hf : args.length - ai = (args.length - (ai + 1)) + 1 := by omega
      rw [hf]
      simp only [checkCallArgsGetGo, h]

def checkOneIrInstr (opt : ModuleV2) (f : FunctionV2) (fp : WasmV2FuncPlan)
    (localHolding : List UInt32) (body : List Instr) (pos : Nat) (ins : InstrV2) :
    Option (Nat × List UInt32) :=
  match ins with
  | .const dst ty val =>
      match valLoc fp dst with
      | none => none
      | some dLoc =>
          let masked := maskVal ty val
          let p1Opt :=
            if ty.is64 then expectI64Const body pos masked
            else expectI32Const body pos masked.toUInt32
          match p1Opt with
          | none => none
          | some p1 =>
              match expectLocalSet body p1 dLoc with
              | none => none
              | some p2 =>
                  match setHolding localHolding dLoc (UInt32.ofNat dst) with
                  | none => none
                  | some h => some (p2, h)
  | .copy dst src =>
      match checkHolding localHolding fp src, valLoc fp dst with
      | some sLoc, some dLoc =>
          match expectLocalGet body pos sLoc with
          | none => none
          | some p1 =>
              match expectLocalSet body p1 dLoc with
              | none => none
              | some p2 =>
                  match setHolding localHolding dLoc (UInt32.ofNat dst) with
                  | none => none
                  | some h => some (p2, h)
      | _, _ => none
  | .binary dst op opTy lhs rhs =>
      match checkHolding localHolding fp lhs, checkHolding localHolding fp rhs, valLoc fp dst with
      | some lLoc, some rLoc, some dLoc =>
          match checkBinaryOps body pos lLoc rLoc op opTy with
          | none => none
          | some p1 =>
              match expectLocalSet body p1 dLoc with
              | none => none
              | some p2 =>
                  match setHolding localHolding dLoc (UInt32.ofNat dst) with
                  | none => none
                  | some h => some (p2, h)
      | _, _, _ => none
  | .cast dst op srcTy dstTy src =>
      match checkHolding localHolding fp src, valLoc fp dst with
      | some sLoc, some dLoc =>
          match checkCastOps body pos sLoc op srcTy dstTy with
          | none => none
          | some p1 =>
              match expectLocalSet body p1 dLoc with
              | none => none
              | some p2 =>
                  match setHolding localHolding dLoc (UInt32.ofNat dst) with
                  | none => none
                  | some h => some (p2, h)
      | _, _ => none
  | .load dst width signed dstTy addr =>
      if opt.memSize == 0 then none
      else
        match checkHolding localHolding fp addr, valLoc fp dst with
        | some aLoc, some dLoc =>
            match expectLocalGet body pos aLoc with
            | none => none
            | some p1 =>
                match expectInstr body p1 with
                | some (wIns, p2) =>
                    if !matchesLoadInstr wIns width signed dstTy.is64 then none
                    else
                      let p3Opt :=
                        if signed && !dstTy.is64 && dstTy.bitWidth < 32 then
                          expectI32Mask body p2 dstTy.mask.toUInt32
                        else some p2
                      match p3Opt with
                      | none => none
                      | some p3 =>
                          match expectLocalSet body p3 dLoc with
                          | none => none
                          | some p4 =>
                              match setHolding localHolding dLoc (UInt32.ofNat dst) with
                              | none => none
                              | some h => some (p4, h)
                | none => none
        | _, _ => none
  | .store width addr val =>
      if opt.memSize == 0 then none
      else
        match checkHolding localHolding fp addr, checkHolding localHolding fp val, f.valueTypes[val]? with
        | some aLoc, some vLoc, some vTy =>
            match expectLocalGet body pos aLoc with
            | none => none
            | some p1 =>
                match expectLocalGet body p1 vLoc with
                | none => none
                | some p2 =>
                    match expectInstr body p2 with
                    | some (wIns, p3) =>
                        if matchesStoreInstr wIns width vTy.is64 then some (p3, localHolding) else none
                    | none => none
        | _, _, _ => none
  | .call dst callee args =>
      match valLoc fp dst with
      | none => none
      | some dLoc =>
          match checkCallArgsGet body pos fp localHolding args 0 with
          | none => none
          | some p1 =>
              match expectInstr body p1 with
              | some (.call c, p2) =>
                  if c.toNat != callee then none
                  else
                    match expectLocalSet body p2 dLoc with
                    | none => none
                    | some p3 =>
                        match setHolding localHolding dLoc (UInt32.ofNat dst) with
                        | none => none
                        | some h => some (p3, h)
              | _ => none

def checkBlockInstrsAtGo (opt : ModuleV2) (f : FunctionV2) (fp : WasmV2FuncPlan)
    (instrs : List InstrV2) (body : List Instr) :
    Nat → Nat → List UInt32 → Nat → Option (Nat × List UInt32)
  | 0, _, localHolding, pos => some (pos, localHolding)
  | fuel + 1, ii, localHolding, pos =>
      match instrs[ii]? with
      | none => some (pos, localHolding)
      | some ins =>
          match checkOneIrInstr opt f fp localHolding body pos ins with
          | none => none
          | some (nextPos, nextHold) =>
              checkBlockInstrsAtGo opt f fp instrs body fuel (ii + 1) nextHold nextPos

def checkBlockInstrsAt (opt : ModuleV2) (f : FunctionV2) (fp : WasmV2FuncPlan)
    (instrs : List InstrV2) (ii : Nat) (localHolding : List UInt32)
    (body : List Instr) (pos : Nat) : Option (Nat × List UInt32) :=
  checkBlockInstrsAtGo opt f fp instrs body (instrs.length - ii) ii localHolding pos

theorem checkBlockInstrsAt_unfold (opt : ModuleV2) (f : FunctionV2) (fp : WasmV2FuncPlan)
    (instrs : List InstrV2) (ii : Nat) (localHolding : List UInt32)
    (body : List Instr) (pos : Nat) :
    checkBlockInstrsAt opt f fp instrs ii localHolding body pos =
      match instrs[ii]? with
      | none => some (pos, localHolding)
      | some ins =>
          match checkOneIrInstr opt f fp localHolding body pos ins with
          | none => none
          | some (nextPos, nextHold) =>
              checkBlockInstrsAt opt f fp instrs (ii + 1) nextHold body nextPos := by
  unfold checkBlockInstrsAt
  cases h : instrs[ii]? with
  | none =>
      have hz : instrs.length - ii = 0 := by
        have := List.getElem?_eq_none_iff.mp h; omega
      rw [hz]; rfl
  | some ins =>
      have hlt := (List.getElem?_eq_some_iff.mp h).1
      have hf : instrs.length - ii = (instrs.length - (ii + 1)) + 1 := by omega
      rw [hf]
      simp only [checkBlockInstrsAtGo, h]

def locNotInRestGo (fp : WasmV2FuncPlan) (params : List Nat) (li : UInt32) :
    Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, j =>
      match params[j]? with
      | none => true
      | some p =>
          match valLoc fp p with
          | some lj => if li != lj then locNotInRestGo fp params li fuel (j + 1) else false
          | none => false

def locNotInRest (fp : WasmV2FuncPlan) (params : List Nat) (li : UInt32) (j : Nat) : Bool :=
  locNotInRestGo fp params li (params.length - j) j

theorem locNotInRest_unfold (fp : WasmV2FuncPlan) (params : List Nat) (li : UInt32) (j : Nat) :
    locNotInRest fp params li j =
      match params[j]? with
      | none => true
      | some p =>
          match valLoc fp p with
          | some lj => if li != lj then locNotInRest fp params li (j + 1) else false
          | none => false := by
  unfold locNotInRest
  cases h : params[j]? with
  | none =>
      have hz : params.length - j = 0 := by
        have := List.getElem?_eq_none_iff.mp h; omega
      rw [hz]; rfl
  | some p =>
      have hlt := (List.getElem?_eq_some_iff.mp h).1
      have hf : params.length - j = (params.length - (j + 1)) + 1 := by omega
      rw [hf]
      simp only [locNotInRestGo, h]

def blockParamsDistinctLocalsAtGo (fp : WasmV2FuncPlan) (params : List Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
      match params[i]? with
      | none => true
      | some p =>
          match valLoc fp p with
          | some li =>
              locNotInRest fp params li (i + 1) && blockParamsDistinctLocalsAtGo fp params fuel (i + 1)
          | none => false

def blockParamsDistinctLocalsAt (fp : WasmV2FuncPlan) (params : List Nat) (i : Nat) : Bool :=
  blockParamsDistinctLocalsAtGo fp params (params.length - i) i

theorem blockParamsDistinctLocalsAt_unfold (fp : WasmV2FuncPlan) (params : List Nat) (i : Nat) :
    blockParamsDistinctLocalsAt fp params i =
      match params[i]? with
      | none => true
      | some p =>
          match valLoc fp p with
          | some li =>
              locNotInRest fp params li (i + 1) && blockParamsDistinctLocalsAt fp params (i + 1)
          | none => false := by
  unfold blockParamsDistinctLocalsAt
  cases h : params[i]? with
  | none =>
      have hz : params.length - i = 0 := by
        have := List.getElem?_eq_none_iff.mp h; omega
      rw [hz]; rfl
  | some p =>
      have hlt := (List.getElem?_eq_some_iff.mp h).1
      have hf : params.length - i = (params.length - (i + 1)) + 1 := by omega
      rw [hf]
      simp only [blockParamsDistinctLocalsAtGo, h]

def checkEdgeSetsRev (body : List Instr) (pos : Nat) (fp : WasmV2FuncPlan)
    (params : List Nat) (rem : Nat) : Option Nat :=
  match rem with
  | 0 => some pos
  | idx + 1 =>
      match params[idx]? with
      | none => none
      | some p =>
          match valLoc fp p with
          | none => none
          | some pLoc =>
              match expectLocalSet body pos pLoc with
              | none => none
              | some nextPos => checkEdgeSetsRev body nextPos fp params idx

def checkEdgeTransfer (f : FunctionV2) (fp : WasmV2FuncPlan) (localHolding : List UInt32)
    (body : List Instr) (pos : Nat) (target : Nat) (args : List Nat)
    (expectedBrDepth : UInt32) : Option Nat :=
  match f.blocks[target]? with
  | none => none
  | some tb =>
      let tParams := tb.params
      if args.length != tParams.length then none
      else if !blockParamsDistinctLocalsAt fp tParams 0 then none
      else
        match checkCallArgsGet body pos fp localHolding args 0 with
        | none => none
        | some p1 =>
            match checkEdgeSetsRev body p1 fp tParams tParams.length with
            | none => none
            | some p2 =>
                match expectI32Const body p2 (UInt32.ofNat target) with
                | none => none
                | some p3 =>
                    match expectLocalSet body p3 fp.pcLocal with
                    | none => none
                    | some p4 =>
                        match expectInstr body p4 with
                        | some (.br d, p5) => if d == expectedBrDepth then some p5 else none
                        | _ => none

def initBlockHoldingAtGo (fp : WasmV2FuncPlan) (params : List Nat) :
    Nat → Nat → List UInt32 → Option (List UInt32)
  | 0, _, holding => some holding
  | fuel + 1, pi, holding =>
      match params[pi]? with
      | none => some holding
      | some p =>
          match valLoc fp p with
          | none => none
          | some loc =>
              match holding[loc.toNat]? with
              | some cur =>
                  if cur != noVal then none
                  else initBlockHoldingAtGo fp params fuel (pi + 1) (holding.set loc.toNat (UInt32.ofNat p))
              | none => none

def initBlockHoldingAt (fp : WasmV2FuncPlan) (params : List Nat) (pi : Nat)
    (holding : List UInt32) : Option (List UInt32) :=
  initBlockHoldingAtGo fp params (params.length - pi) pi holding

theorem initBlockHoldingAt_unfold (fp : WasmV2FuncPlan) (params : List Nat) (pi : Nat)
    (holding : List UInt32) :
    initBlockHoldingAt fp params pi holding =
      match params[pi]? with
      | none => some holding
      | some p =>
          match valLoc fp p with
          | none => none
          | some loc =>
              match holding[loc.toNat]? with
              | some cur =>
                  if cur != noVal then none
                  else initBlockHoldingAt fp params (pi + 1) (holding.set loc.toNat (UInt32.ofNat p))
              | none => none := by
  unfold initBlockHoldingAt
  cases h : params[pi]? with
  | none =>
      have hz : params.length - pi = 0 := by
        have := List.getElem?_eq_none_iff.mp h; omega
      rw [hz]; rfl
  | some p =>
      have hlt := (List.getElem?_eq_some_iff.mp h).1
      have hf : params.length - pi = (params.length - (pi + 1)) + 1 := by omega
      rw [hf]
      simp only [initBlockHoldingAtGo, h]

def checkBlock (opt : ModuleV2) (f : FunctionV2) (fp : WasmV2FuncPlan)
    (body : List Instr) (pos : Nat) (blkIdx : Nat) (blk : BlockV2) (numBlocks : Nat) :
    Option Nat :=
  if blkIdx ≥ numBlocks then none
  else
    match initBlockHoldingAt fp blk.params 0 (List.replicate fp.pcLocal.toNat noVal) with
    | none => none
    | some holding0 =>
        match checkBlockInstrsAt opt f fp blk.instrs 0 holding0 body pos with
        | none => none
        | some (p1, holding1) =>
            match blk.term with
            | .jump target args =>
                let depth := UInt32.ofNat (numBlocks - 1 - blkIdx)
                checkEdgeTransfer f fp holding1 body p1 target args depth
            | .brIf cond tt ta et ea =>
                match checkHolding holding1 fp cond, f.valueTypes[cond]? with
                | some cLoc, some cTy =>
                    let depth := UInt32.ofNat (numBlocks - blkIdx)
                    match expectLocalGet body p1 cLoc with
                    | none => none
                    | some p2 =>
                        let p2bOpt :=
                          if cTy.is64 then
                            match expectI64Const body p2 0 with
                            | none => none
                            | some p2a =>
                                match expectInstr body p2a with
                                | some (.i64Ne, np) => some np
                                | _ => none
                          else some p2
                        match p2bOpt with
                        | none => none
                        | some p2b =>
                            match expectInstr body p2b with
                            | some (.if_ .empty, p3) =>
                                match checkEdgeTransfer f fp holding1 body p3 tt ta depth with
                                | none => none
                                | some p4 =>
                                    match expectInstr body p4 with
                                    | some (.else_, p5) =>
                                        match checkEdgeTransfer f fp holding1 body p5 et ea depth with
                                        | none => none
                                        | some p6 =>
                                            match expectInstr body p6 with
                                            | some (.end, p7) => some p7
                                            | _ => none
                                    | _ => none
                            | _ => none
                | _, _ => none
            | .ret val =>
                match checkHolding holding1 fp val with
                | none => none
                | some vLoc =>
                    match expectLocalGet body p1 vLoc with
                    | none => none
                    | some p2 =>
                        match expectInstr body p2 with
                        | some (.ret, p3) => some p3
                        | _ => none
            | .trap =>
                match expectInstr body p1 with
                | some (.unreachable, p2) => some p2
                | _ => none

def checkBlocksAtGo (opt : ModuleV2) (f : FunctionV2) (fp : WasmV2FuncPlan)
    (body : List Instr) (numBlocks : Nat) : Nat → Nat → Nat → Option Nat
  | 0, pos, _ => some pos
  | fuel + 1, pos, bk =>
      if bk ≥ numBlocks then some pos
      else
        match expectInstr body pos with
        | some (.end, p1) =>
            match f.blocks[bk]? with
            | none => none
            | some blk =>
                match checkBlock opt f fp body p1 bk blk numBlocks with
                | none => none
                | some p2 => checkBlocksAtGo opt f fp body numBlocks fuel p2 (bk + 1)
        | _ => none

def checkBlocksAt (opt : ModuleV2) (f : FunctionV2) (fp : WasmV2FuncPlan)
    (body : List Instr) (pos : Nat) (bk : Nat) (numBlocks : Nat) : Option Nat :=
  checkBlocksAtGo opt f fp body numBlocks (numBlocks - bk) pos bk

theorem checkBlocksAt_unfold (opt : ModuleV2) (f : FunctionV2) (fp : WasmV2FuncPlan)
    (body : List Instr) (pos : Nat) (bk : Nat) (numBlocks : Nat) :
    checkBlocksAt opt f fp body pos bk numBlocks =
      if bk ≥ numBlocks then some pos
      else
        match expectInstr body pos with
        | some (.end, p1) =>
            match f.blocks[bk]? with
            | none => none
            | some blk =>
                match checkBlock opt f fp body p1 bk blk numBlocks with
                | none => none
                | some p2 => checkBlocksAt opt f fp body p2 (bk + 1) numBlocks
        | _ => none := by
  unfold checkBlocksAt
  by_cases hge : bk ≥ numBlocks
  · have hz : numBlocks - bk = 0 := by omega
    rw [hz]; simp only [checkBlocksAtGo, hge, ↓reduceIte]
  · have hf : numBlocks - bk = (numBlocks - (bk + 1)) + 1 := by omega
    rw [hf]; simp only [checkBlocksAtGo, hge, ↓reduceIte]

def funcLocalType (f : FunctionV2) (extraLocals : List ValType) (loc : UInt32) :
    Option ValType :=
  let lu := loc.toNat
  let pc := f.paramCount
  if lu < pc then
    match f.blocks[0]? with
    | none => none
    | some b0 =>
        match b0.params[lu]? with
        | none => none
        | some pid => (f.valueTypes[pid]?).map wasmValType
  else
    extraLocals[lu - pc]?

def localHasType (f : FunctionV2) (extraLocals : List ValType) (loc : UInt32)
    (expected : ValType) : Bool :=
  match funcLocalType f extraLocals loc with
  | some vt => vt == expected
  | none => false

def checkFuncTypeParamsAtGo (f : FunctionV2) (ft : FuncType) (pc : Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
      if i ≥ pc then true
      else
        match f.blocks[0]? with
        | none => false
        | some b0 =>
            match b0.params[i]?, ft.params[i]? with
            | some pid, some fpt =>
                match f.valueTypes[pid]? with
                | some ty => fpt == wasmValType ty && checkFuncTypeParamsAtGo f ft pc fuel (i + 1)
                | none => false
            | _, _ => false

def checkFuncTypeParamsAt (f : FunctionV2) (ft : FuncType) (i pc : Nat) : Bool :=
  checkFuncTypeParamsAtGo f ft pc (pc - i) i

theorem checkFuncTypeParamsAt_unfold (f : FunctionV2) (ft : FuncType) (i pc : Nat) :
    checkFuncTypeParamsAt f ft i pc =
      if i ≥ pc then true
      else
        match f.blocks[0]? with
        | none => false
        | some b0 =>
            match b0.params[i]?, ft.params[i]? with
            | some pid, some fpt =>
                match f.valueTypes[pid]? with
                | some ty => fpt == wasmValType ty && checkFuncTypeParamsAt f ft (i + 1) pc
                | none => false
            | _, _ => false := by
  unfold checkFuncTypeParamsAt
  by_cases hge : i ≥ pc
  · have hz : pc - i = 0 := by omega
    rw [hz]; simp only [checkFuncTypeParamsAtGo, hge, ↓reduceIte]
  · have hf : pc - i = (pc - (i + 1)) + 1 := by omega
    rw [hf]; simp only [checkFuncTypeParamsAtGo, hge, ↓reduceIte]

def checkFuncType (f : FunctionV2) (ft : FuncType) : Bool :=
  match f.blocks[0]? with
  | none => false
  | some b0 =>
      if b0.params.length != f.paramCount || ft.params.length != f.paramCount then false
      else
        checkFuncTypeParamsAt f ft 0 f.paramCount &&
        ft.results == [wasmValType f.retTy]

def checkValLocalsAtGo (f : FunctionV2) (fp : WasmV2FuncPlan) (extraLocals : List ValType) :
    Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, v =>
      if v ≥ f.valueTypes.length then true
      else
        match fp.valLocals[v]?, f.valueTypes[v]? with
        | some loc, some ty =>
            if loc ≥ fp.pcLocal then false
            else if !localHasType f extraLocals loc (wasmValType ty) then false
            else checkValLocalsAtGo f fp extraLocals fuel (v + 1)
        | _, _ => false

def checkValLocalsAt (f : FunctionV2) (fp : WasmV2FuncPlan) (extraLocals : List ValType) (v : Nat) :
    Bool :=
  checkValLocalsAtGo f fp extraLocals (f.valueTypes.length - v) v

theorem checkValLocalsAt_unfold (f : FunctionV2) (fp : WasmV2FuncPlan) (extraLocals : List ValType) (v : Nat) :
    checkValLocalsAt f fp extraLocals v =
      if v ≥ f.valueTypes.length then true
      else
        match fp.valLocals[v]?, f.valueTypes[v]? with
        | some loc, some ty =>
            if loc ≥ fp.pcLocal then false
            else if !localHasType f extraLocals loc (wasmValType ty) then false
            else checkValLocalsAt f fp extraLocals (v + 1)
        | _, _ => false := by
  unfold checkValLocalsAt
  by_cases hge : v ≥ f.valueTypes.length
  · have hz : f.valueTypes.length - v = 0 := by omega
    rw [hz]; simp only [checkValLocalsAtGo, hge, ↓reduceIte]
  · have hf : f.valueTypes.length - v = (f.valueTypes.length - (v + 1)) + 1 := by omega
    rw [hf]; simp only [checkValLocalsAtGo, hge, ↓reduceIte]

def checkEntryParamLocsAtGo (f : FunctionV2) (fp : WasmV2FuncPlan) (pc : Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, pi =>
      if pi ≥ pc then true
      else
        match f.blocks[0]? with
        | none => false
        | some b0 =>
            match b0.params[pi]? with
            | none => false
            | some pid =>
                match fp.valLocals[pid]? with
                | some loc => if loc.toNat != pi then false else checkEntryParamLocsAtGo f fp pc fuel (pi + 1)
                | none => false

def checkEntryParamLocsAt (f : FunctionV2) (fp : WasmV2FuncPlan) (pi pc : Nat) : Bool :=
  checkEntryParamLocsAtGo f fp pc (pc - pi) pi

theorem checkEntryParamLocsAt_unfold (f : FunctionV2) (fp : WasmV2FuncPlan) (pi pc : Nat) :
    checkEntryParamLocsAt f fp pi pc =
      if pi ≥ pc then true
      else
        match f.blocks[0]? with
        | none => false
        | some b0 =>
            match b0.params[pi]? with
            | none => false
            | some pid =>
                match fp.valLocals[pid]? with
                | some loc => if loc.toNat != pi then false else checkEntryParamLocsAt f fp (pi + 1) pc
                | none => false := by
  unfold checkEntryParamLocsAt
  by_cases hge : pi ≥ pc
  · have hz : pc - pi = 0 := by omega
    rw [hz]; simp only [checkEntryParamLocsAtGo, hge, ↓reduceIte]
  · have hf : pc - pi = (pc - (pi + 1)) + 1 := by omega
    rw [hf]; simp only [checkEntryParamLocsAtGo, hge, ↓reduceIte]

def checkEntryParamMasksAtGo (f : FunctionV2) (body : List Instr) (pc : Nat) :
    Nat → Nat → Nat → Option Nat
  | 0, pos, _ => some pos
  | fuel + 1, pos, k =>
      if k ≥ pc then some pos
      else
        match f.blocks[0]? with
        | none => none
        | some b0 =>
            match b0.params[k]? with
            | none => none
            | some pid =>
                match f.valueTypes[pid]? with
                | none => none
                | some pTy =>
                    let nextPosOpt :=
                      if !pTy.is64 && pTy.bitWidth < 32 then
                        let loc := UInt32.ofNat k
                        match expectLocalGet body pos loc with
                        | none => none
                        | some p1 =>
                            match expectI32Mask body p1 pTy.mask.toUInt32 with
                            | none => none
                            | some p2 => expectLocalSet body p2 loc
                      else some pos
                    match nextPosOpt with
                    | none => none
                    | some np => checkEntryParamMasksAtGo f body pc fuel np (k + 1)

def checkEntryParamMasksAt (f : FunctionV2) (body : List Instr) (pos k pc : Nat) : Option Nat :=
  checkEntryParamMasksAtGo f body pc (pc - k) pos k

theorem checkEntryParamMasksAt_unfold (f : FunctionV2) (body : List Instr) (pos k pc : Nat) :
    checkEntryParamMasksAt f body pos k pc =
      if k ≥ pc then some pos
      else
        match f.blocks[0]? with
        | none => none
        | some b0 =>
            match b0.params[k]? with
            | none => none
            | some pid =>
                match f.valueTypes[pid]? with
                | none => none
                | some pTy =>
                    let nextPosOpt :=
                      if !pTy.is64 && pTy.bitWidth < 32 then
                        let loc := UInt32.ofNat k
                        match expectLocalGet body pos loc with
                        | none => none
                        | some p1 =>
                            match expectI32Mask body p1 pTy.mask.toUInt32 with
                            | none => none
                            | some p2 => expectLocalSet body p2 loc
                      else some pos
                    match nextPosOpt with
                    | none => none
                    | some np => checkEntryParamMasksAt f body np (k + 1) pc := by
  unfold checkEntryParamMasksAt
  by_cases hge : k ≥ pc
  · have hz : pc - k = 0 := by omega
    rw [hz]; simp only [checkEntryParamMasksAtGo, hge, ↓reduceIte]
  · have hf : pc - k = (pc - (k + 1)) + 1 := by omega
    rw [hf]; simp only [checkEntryParamMasksAtGo, hge, ↓reduceIte]

def checkOpenBlocksAt (body : List Instr) (pos rem : Nat) : Option Nat :=
  match rem with
  | 0 => some pos
  | rem' + 1 =>
      match expectInstr body pos with
      | some (.block .empty, p1) => checkOpenBlocksAt body p1 rem'
      | _ => none

def checkBrTableLabelsAtGo (labels : List UInt32) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, li =>
      match labels[li]? with
      | none => true
      | some lbl => if lbl.toNat != li then false else checkBrTableLabelsAtGo labels fuel (li + 1)

def checkBrTableLabelsAt (labels : List UInt32) (li : Nat) : Bool :=
  checkBrTableLabelsAtGo labels (labels.length - li) li

theorem checkBrTableLabelsAt_unfold (labels : List UInt32) (li : Nat) :
    checkBrTableLabelsAt labels li =
      match labels[li]? with
      | none => true
      | some lbl => if lbl.toNat != li then false else checkBrTableLabelsAt labels (li + 1) := by
  unfold checkBrTableLabelsAt
  cases h : labels[li]? with
  | none =>
      have hz : labels.length - li = 0 := by
        have := List.getElem?_eq_none_iff.mp h; omega
      rw [hz]; rfl
  | some lbl =>
      have hlt := (List.getElem?_eq_some_iff.mp h).1
      have hf : labels.length - li = (labels.length - (li + 1)) + 1 := by omega
      rw [hf]
      simp only [checkBrTableLabelsAtGo, h]

def checkFunctionBool (opt : ModuleV2) (f : FunctionV2) (fp : WasmV2FuncPlan) (cb : CodeBody) :
    Bool :=
  let numBlocks := f.blocks.length
  if numBlocks == 0 || numBlocks ≥ noVal.toNat || f.valueTypes.length ≥ noVal.toNat then false
  else
    match expandLocalGroups cb.localGroups with
    | none => false
    | some extraLocals =>
        let pc := f.paramCount
        if extraLocals.isEmpty then false
        else
          let totalLocals := pc + extraLocals.length
          if totalLocals > 0xFFFFFFFF || fp.pcLocal.toNat != totalLocals - 1 then false
          else if !localHasType f extraLocals fp.pcLocal .i32 then false
          else if fp.valLocals.length != f.valueTypes.length then false
          else if !checkValLocalsAt f fp extraLocals 0 then false
          else if !checkEntryParamLocsAt f fp 0 pc then false
          else
            let body := cb.body
            match checkEntryParamMasksAt f body 0 0 pc with
            | none => false
            | some p1 =>
                match expectInstr body p1 with
                | some (.loop .empty, p2) =>
                    match checkOpenBlocksAt body p2 numBlocks with
                    | none => false
                    | some p3 =>
                        match expectLocalGet body p3 fp.pcLocal with
                        | none => false
                        | some p4 =>
                            match expectInstr body p4 with
                            | some (.brTable labels defaultLabel, p5) =>
                                if labels.length != numBlocks ||
                                   defaultLabel.toNat != numBlocks - 1 ||
                                   !checkBrTableLabelsAt labels 0 then false
                                else
                                  match checkBlocksAt opt f fp body p5 0 numBlocks with
                                  | none => false
                                  | some p6 =>
                                      match expectInstr body p6 with
                                      | some (.unreachable, p7) =>
                                          match expectInstr body p7 with
                                          | some (.end, p8) =>
                                              match expectInstr body p8 with
                                              | some (.unreachable, p9) =>
                                                  match expectInstr body p9 with
                                                  | some (.end, p10) => p10 == body.length
                                                  | _ => false
                                              | _ => false
                                          | _ => false
                                      | _ => false
                            | _ => false
                | _ => false

def checkFuncSigsAtGo (opt : ModuleV2) (wm : Module) (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
      if i ≥ n then true
      else
        match wm.funcs[i]?, opt.functions[i]?, wm.types[i]? with
        | some fidx, some f, some ft =>
            if fidx.toNat != i || !checkFuncType f ft then false
            else checkFuncSigsAtGo opt wm n fuel (i + 1)
        | _, _, _ => false

def checkFuncSigsAt (opt : ModuleV2) (wm : Module) (i n : Nat) : Bool :=
  checkFuncSigsAtGo opt wm n (n - i) i

theorem checkFuncSigsAt_unfold (opt : ModuleV2) (wm : Module) (i n : Nat) :
    checkFuncSigsAt opt wm i n =
      if i ≥ n then true
      else
        match wm.funcs[i]?, opt.functions[i]?, wm.types[i]? with
        | some fidx, some f, some ft =>
            if fidx.toNat != i || !checkFuncType f ft then false
            else checkFuncSigsAt opt wm (i + 1) n
        | _, _, _ => false := by
  unfold checkFuncSigsAt
  by_cases hge : i ≥ n
  · have hz : n - i = 0 := by omega
    rw [hz]; simp only [checkFuncSigsAtGo, hge, ↓reduceIte]
  · have hf : n - i = (n - (i + 1)) + 1 := by omega
    rw [hf]; simp only [checkFuncSigsAtGo, hge, ↓reduceIte]

def mainExportName : List UInt8 := [0x6D, 0x61, 0x69, 0x6E]
def memoryExportName : List UInt8 := [0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79]

def memLimitsEq (a : MemLimits) (min max : Nat) : Bool :=
  a.min.toNat == min &&
  match a.max with
  | some m => m.toNat == max
  | none => false

def checkModuleStructure (opt : ModuleV2) (wm : Module) : Bool :=
  let n := opt.functions.length
  if n == 0 || opt.entryFunc ≥ n then false
  else if wm.types.length != n || wm.funcs.length != n || wm.codes.length != n then false
  else if !checkFuncSigsAt opt wm 0 n then false
  else if opt.memSize == 0 then
    match wm.memories, wm.exports with
    | [], [ex0] => ex0.name == mainExportName && ex0.desc == .func (UInt32.ofNat opt.entryFunc)
    | _, _ => false
  else
    let pages := wasmMemPages opt.memSize
    match wm.memories, wm.exports with
    | [mem0], [ex0, ex1] =>
        memLimitsEq mem0 pages pages &&
        ex0.name == mainExportName && ex0.desc == .func (UInt32.ofNat opt.entryFunc) &&
        ex1.name == memoryExportName && ex1.desc == .mem 0
    | _, _ => false

def checkFunctionsAtGo (opt : ModuleV2) (plan : WasmV2Plan) (wm : Module) (n : Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, fi =>
      if fi ≥ n then true
      else
        match opt.functions[fi]?, plan.funcs[fi]?, wm.codes[fi]? with
        | some f, some fp, some cb =>
            if checkFunctionBool opt f fp cb then checkFunctionsAtGo opt plan wm n fuel (fi + 1)
            else false
        | _, _, _ => false

def checkFunctionsAt (opt : ModuleV2) (plan : WasmV2Plan) (wm : Module) (fi n : Nat) : Bool :=
  checkFunctionsAtGo opt plan wm n (n - fi) fi

theorem checkFunctionsAt_unfold (opt : ModuleV2) (plan : WasmV2Plan) (wm : Module) (fi n : Nat) :
    checkFunctionsAt opt plan wm fi n =
      if fi ≥ n then true
      else
        match opt.functions[fi]?, plan.funcs[fi]?, wm.codes[fi]? with
        | some f, some fp, some cb =>
            if checkFunctionBool opt f fp cb then checkFunctionsAt opt plan wm (fi + 1) n
            else false
        | _, _, _ => false := by
  unfold checkFunctionsAt
  by_cases hge : fi ≥ n
  · have hz : n - fi = 0 := by omega
    rw [hz]; simp only [checkFunctionsAtGo, hge, ↓reduceIte]
  · have hf : n - fi = (n - (fi + 1)) + 1 := by omega
    rw [hf]; simp only [checkFunctionsAtGo, hge, ↓reduceIte]

/-- Gate 2 (WebAssembly Core 1.0 MVP): strictly decode `wasmBytes` and validate that they
    implement `opt` faithfully under `plan` using the canonical structured CFG dispatcher.
    Mirrors `magnetite_v2_validator::wasm_val::validate_wasm_v2` 1-to-1. -/
def validateWasmV2 (opt : ModuleV2) (plan : WasmV2Plan) (wasmBytes : List UInt8) : Bool :=
  if !validateModuleV2 opt then false
  else
    match decodeWasmV2Module wasmBytes with
    | none => false
    | some wm =>
        if !checkModuleStructure opt wm then false
        else
          let n := opt.functions.length
          if plan.funcs.length != n then false
          else checkFunctionsAt opt plan wm 0 n

end Magnetite.WasmV2.ValidatorSpec
