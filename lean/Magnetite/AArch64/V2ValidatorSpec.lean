import Magnetite.MiniIRv2.Spec
import Magnetite.AArch64.Syntax
import Magnetite.AArch64.Encode
import Magnetite.AArch64.Semantics

/-!
# Gate 2: AArch64 (`A64`) Direct-Binary Translation Validator Specification

Pure, structurally recursive Lean 4 specification mirroring
`crates/magnetite-v2-validator/src/aarch64_val.rs`.
Decodes raw `.text` machine-code bytes directly via `Magnetite.AArch64.Encode.decodeA64Bytes`
and checks AAPCS64 framing, 16-byte stack alignment, `x18` exclusion, callee-saved register
discipline (`x19..=x28`, `x29`, `x30`), `x28` linear-memory base pinning, spill-slot bounds,
inline `b .` (`0x14000000`) for `TermV2::Trap`, and exact 64-bit symbolic equivalence against
`MiniIR v2` across every basic block, branch, loop, and call.

No `termination_by` is used on any `def` so kernel `rfl` works directly on certificates.
-/

namespace Magnetite.AArch64.V2ValidatorSpec

open Magnetite.MiniIRv2
open Magnetite.AArch64
open Magnetite.AArch64.Encode
open Magnetite.AArch64.Semantics

/-- Sentinel indicating an uninitialized symbolic register or spill slot (matches Rust `NO_SYM`). -/
def noSym : Nat := 0xFFFFFFFF

/-- Storage location for a single `MiniIR v2` SSA value on AArch64. -/
inductive AArch64ValLoc where
  | reg64   (r : Reg)
  | spill64 (s : Nat)
  deriving Repr, DecidableEq

/-- Untrusted per-block layout and parameter-location certificate checked by Gate 2. -/
structure AArch64BlockPlan where
  startIdx    : Nat
  endIdx      : Nat
  brIdx       : Nat
  elseStubIdx : Nat
  paramLocs   : List AArch64ValLoc
  deriving Repr, DecidableEq

/-- Untrusted per-function ABI and frame plan checked by Gate 2. -/
structure AArch64FuncPlan where
  entryIdx   : Nat
  frameBytes : Nat
  spillSlots : Nat
  savedRegs  : List Reg
  blocks     : List AArch64BlockPlan
  deriving Repr, DecidableEq

/-- Complete untrusted AArch64 codegen plan checked by Gate 2 against final `.text` bytes. -/
structure AArch64Plan where
  funcs : List AArch64FuncPlan
  deriving Repr, DecidableEq

/-- AArch64 ALU / sign-extension / comparison operators in the symbolic algebra. -/
inductive A64AluOp where
  | add64 | sub64 | and64 | or64 | xor64 | shl64 | shrU64 | shrS64
  | add32 | sub32 | and32 | or32 | xor32 | shl32 | shrU32 | shrS32
  | addExtUxtw
  | sxtb32 | sxth32 | sxtb64 | sxth64 | sxtw64
  | eq32 | ne32 | ltU32 | leU32 | gtU32 | geU32 | ltS32 | leS32 | gtS32 | geS32
  | eq64 | ne64 | ltU64 | leU64 | gtU64 | geU64 | ltS64 | leS64 | gtS64 | geS64
  deriving Repr, DecidableEq

/-- Canonical 64-bit symbolic expression over block params, effect results, and `memBase`. -/
inductive Sym64 where
  | const   (v : UInt64)
  | param   (idx : Nat)
  | eff     (idx : Nat)
  | memBase
  | op      (op : A64AluOp) (lhs rhs : Nat)
  deriving Repr, DecidableEq

/-- Machine-level observable side effect inside a basic block on AArch64. -/
inductive A64MachEffect where
  | load64  (width : MemWidth) (signed dst64 : Bool) (addr : Nat)
  | store64 (width : MemWidth) (addr val : Nat)
  | call    (callee : Nat) (args : List Nat)
  deriving Repr, DecidableEq

def cmpBool (b : Bool) : UInt64 := if b then 1 else 0

/-- Evaluate an AArch64 symbolic ALU operator with exact hardware bit-width semantics. -/
def evalA64Alu (op : A64AluOp) (a b : UInt64) : UInt64 :=
  let a32 := a.toUInt32
  let b32 := b.toUInt32
  let sh32 := b32 &&& 31
  let sh64 := b &&& 63
  match op with
  | .add64      => a + b
  | .sub64      => a - b
  | .and64      => a &&& b
  | .or64       => a ||| b
  | .xor64      => a ^^^ b
  | .shl64      => a <<< sh64
  | .shrU64     => a >>> sh64
  | .shrS64     => sra64 a b
  | .add32      => (a32 + b32).toUInt64
  | .sub32      => (a32 - b32).toUInt64
  | .and32      => (a32 &&& b32).toUInt64
  | .or32       => (a32 ||| b32).toUInt64
  | .xor32      => (a32 ^^^ b32).toUInt64
  | .shl32      => (a32 <<< sh32).toUInt64
  | .shrU32     => (a32 >>> sh32).toUInt64
  | .shrS32     => sra32 a b
  | .addExtUxtw => a + b32.toUInt64
  | .sxtb32     => sext8To32 a
  | .sxth32     => sext16To32 a
  | .sxtb64     => sext8To64 a
  | .sxth64     => sext16To64 a
  | .sxtw64     => sext32To64 a
  | .eq32       => cmpBool (a32 == b32)
  | .ne32       => cmpBool (a32 != b32)
  | .ltU32      => cmpBool (a32 < b32)
  | .leU32      => cmpBool (a32 ≤ b32)
  | .gtU32      => cmpBool (a32 > b32)
  | .geU32      => cmpBool (a32 ≥ b32)
  | .ltS32      => cmpBool (slt32 a b)
  | .leS32      => cmpBool (!slt32 b a)
  | .gtS32      => cmpBool (slt32 b a)
  | .geS32      => cmpBool (!slt32 a b)
  | .eq64       => cmpBool (a == b)
  | .ne64       => cmpBool (a != b)
  | .ltU64      => cmpBool (a < b)
  | .leU64      => cmpBool (a ≤ b)
  | .gtU64      => cmpBool (a > b)
  | .geU64      => cmpBool (a ≥ b)
  | .ltS64      => cmpBool (slt64 a b)
  | .leS64      => cmpBool (!slt64 b a)
  | .gtS64      => cmpBool (slt64 b a)
  | .geS64      => cmpBool (!slt64 a b)

def findSym64Aux (target : Sym64) : List Sym64 → Nat → Option Nat
  | [], _ => none
  | x :: xs, i => if x == target then some i else findSym64Aux target xs (i + 1)

def findSym64 (nodes : List Sym64) (target : Sym64) : Option Nat :=
  findSym64Aux target nodes 0

def intern64 (nodes : List Sym64) (node : Sym64) : List Sym64 × Nat :=
  match findSym64 nodes node with
  | some idx => (nodes, idx)
  | none => (nodes ++ [node], nodes.length)

def isConstSym64 : Option Sym64 → Option UInt64
  | some (.const v) => some v
  | _ => none

def c64 (nodes : List Sym64) (v : UInt64) : List Sym64 × Nat :=
  intern64 nodes (.const v)

/-- Canonical 64-bit symbolic constructor mirroring `aarch64_val::mk_op64`.
    Only performs identities that hold unconditionally for all `UInt64` inputs. -/
def mkOp64 (nodes : List Sym64) (op : A64AluOp) (lhs rhs : Nat) : List Sym64 × Nat :=
  let ln := nodes[lhs]?
  let rn := nodes[rhs]?
  match isConstSym64 ln, isConstSym64 rn with
  | some a, some b => c64 nodes (evalA64Alu op a b)
  | lc, rc =>
      match op with
      | .or64 =>
          if lc == some 0 then (nodes, rhs)
          else if rc == some 0 then (nodes, lhs)
          else if lhs == rhs then (nodes, lhs)
          else intern64 nodes (.op op lhs rhs)
      | .and64 =>
          if lc == some 0xFFFFFFFFFFFFFFFF then (nodes, rhs)
          else if rc == some 0xFFFFFFFFFFFFFFFF then (nodes, lhs)
          else if lc == some 0 || rc == some 0 then c64 nodes 0
          else if lhs == rhs then (nodes, lhs)
          else intern64 nodes (.op op lhs rhs)
      | .xor64 =>
          if lc == some 0 then (nodes, rhs)
          else if rc == some 0 then (nodes, lhs)
          else if lhs == rhs then c64 nodes 0
          else intern64 nodes (.op op lhs rhs)
      | .add64 =>
          if lc == some 0 then (nodes, rhs)
          else if rc == some 0 then (nodes, lhs)
          else intern64 nodes (.op op lhs rhs)
      | .sub64 =>
          if rc == some 0 then (nodes, lhs)
          else if lhs == rhs then c64 nodes 0
          else intern64 nodes (.op op lhs rhs)
      | _ => intern64 nodes (.op op lhs rhs)

def maskSym64 (nodes : List Sym64) (ty : IntTy) (x : Nat) : List Sym64 × Nat :=
  match ty with
  | .u8 | .i8 =>
      let (n1, m) := c64 nodes 0xFF
      mkOp64 n1 .and32 x m
  | .u16 | .i16 =>
      let (n1, m) := c64 nodes 0xFFFF
      mkOp64 n1 .and32 x m
  | _ => (nodes, x)

def sextSym64 (nodes : List Sym64) (ty : IntTy) (x : Nat) : List Sym64 × Nat :=
  let (n0, z0) := c64 nodes 0
  match ty with
  | .u8 | .i8 => mkOp64 n0 .sxtb32 x z0
  | .u16 | .i16 => mkOp64 n0 .sxth32 x z0
  | _ => (n0, x)

def shiftMaskSym64 (nodes : List Sym64) (ty : IntTy) (b : Nat) : List Sym64 × Nat :=
  match ty with
  | .u8 | .i8 =>
      let (n1, m) := c64 nodes 7
      mkOp64 n1 .and32 b m
  | .u16 | .i16 =>
      let (n1, m) := c64 nodes 15
      mkOp64 n1 .and32 b m
  | _ => (nodes, b)

/-- Lower any `MiniIR v2` binary op (at any of the 8 integer types) into a single `Sym64` ID. -/
def lowerBinOpSymA64 (nodes : List Sym64) (op : BinOpV2) (opTy : IntTy) (a b : Nat) :
    List Sym64 × Nat :=
  if opTy.is64 then
    match op with
    | .add  => mkOp64 nodes .add64 a b
    | .sub  => mkOp64 nodes .sub64 a b
    | .and  => mkOp64 nodes .and64 a b
    | .or   => mkOp64 nodes .or64 a b
    | .xor  => mkOp64 nodes .xor64 a b
    | .shl  => mkOp64 nodes .shl64 a b
    | .shrU => mkOp64 nodes .shrU64 a b
    | .shrS => mkOp64 nodes .shrS64 a b
    | .eq   => mkOp64 nodes .eq64 a b
    | .ne   => mkOp64 nodes .ne64 a b
    | .ltU  => mkOp64 nodes .ltU64 a b
    | .leU  => mkOp64 nodes .leU64 a b
    | .gtU  => mkOp64 nodes .gtU64 a b
    | .geU  => mkOp64 nodes .geU64 a b
    | .ltS  => mkOp64 nodes .ltS64 a b
    | .leS  => mkOp64 nodes .leS64 a b
    | .gtS  => mkOp64 nodes .gtS64 a b
    | .geS  => mkOp64 nodes .geS64 a b
  else
    match op with
    | .add =>
        let (n1, s) := mkOp64 nodes .add32 a b
        maskSym64 n1 opTy s
    | .sub =>
        let (n1, s) := mkOp64 nodes .sub32 a b
        maskSym64 n1 opTy s
    | .and => mkOp64 nodes .and32 a b
    | .or  => mkOp64 nodes .or32 a b
    | .xor => mkOp64 nodes .xor32 a b
    | .shl =>
        let (n1, sh) := shiftMaskSym64 nodes opTy b
        let (n2, s) := mkOp64 n1 .shl32 a sh
        maskSym64 n2 opTy s
    | .shrU =>
        let (n1, sh) := shiftMaskSym64 nodes opTy b
        mkOp64 n1 .shrU32 a sh
    | .shrS =>
        let (n1, sa) := sextSym64 nodes opTy a
        let (n2, sh) := shiftMaskSym64 n1 opTy b
        let (n3, s) := mkOp64 n2 .shrS32 sa sh
        maskSym64 n3 opTy s
    | .eq  => mkOp64 nodes .eq32 a b
    | .ne  => mkOp64 nodes .ne32 a b
    | .ltU => mkOp64 nodes .ltU32 a b
    | .leU => mkOp64 nodes .leU32 a b
    | .gtU => mkOp64 nodes .gtU32 a b
    | .geU => mkOp64 nodes .geU32 a b
    | .ltS =>
        let (n1, sa) := sextSym64 nodes opTy a
        let (n2, sb) := sextSym64 n1 opTy b
        mkOp64 n2 .ltS32 sa sb
    | .leS =>
        let (n1, sa) := sextSym64 nodes opTy a
        let (n2, sb) := sextSym64 n1 opTy b
        mkOp64 n2 .leS32 sa sb
    | .gtS =>
        let (n1, sa) := sextSym64 nodes opTy a
        let (n2, sb) := sextSym64 n1 opTy b
        mkOp64 n2 .gtS32 sa sb
    | .geS =>
        let (n1, sa) := sextSym64 nodes opTy a
        let (n2, sb) := sextSym64 n1 opTy b
        mkOp64 n2 .geS32 sa sb

/-- Lower any `MiniIR v2` cast into a single `Sym64` ID. -/
def lowerCastSymA64 (nodes : List Sym64) (op : CastOp) (srcTy dstTy : IntTy) (s : Nat) :
    List Sym64 × Nat :=
  let (n0, z0) := c64 nodes 0
  match op with
  | .zext | .bitcast => (n0, s)
  | .sext =>
      if dstTy.is64 then
        match srcTy with
        | .u8 | .i8   => mkOp64 n0 .sxtb64 s z0
        | .u16 | .i16 => mkOp64 n0 .sxth64 s z0
        | .u32 | .i32 => mkOp64 n0 .sxtw64 s z0
        | _ => (n0, s)
      else
        let (n1, s32) := sextSym64 n0 srcTy s
        maskSym64 n1 dstTy s32
  | .trunc =>
      match dstTy with
      | .u8 | .i8 =>
          let (n1, m) := c64 n0 0xFF
          mkOp64 n1 .and32 s m
      | .u16 | .i16 =>
          let (n1, m) := c64 n0 0xFFFF
          mkOp64 n1 .and32 s m
      | .u32 | .i32 => mkOp64 n0 .or32 z0 s
      | _ => (n0, s)

structure IrBlockSym where
  effects   : List A64MachEffect
  retSym    : Nat
  edge1Syms : List Nat
  edge2Syms : List Nat
  condSym   : Nat
  deriving Repr, DecidableEq

def irLowerLoadA64 (nodes : List Sym64) (width : MemWidth) (signed : Bool) (dstTy : IntTy)
    (addrSym : Nat) (effects : List A64MachEffect) : List Sym64 × List A64MachEffect × Nat :=
  let k := effects.length
  match width with
  | .byte =>
      if signed && dstTy.bitWidth > 8 then
        let effs' := effects ++ [.load64 .byte true dstTy.is64 addrSym]
        let (n1, raw) := intern64 nodes (.eff k)
        if dstTy.bitWidth == 16 then
          let (n2, m) := maskSym64 n1 dstTy raw
          (n2, effs', m)
        else
          (n1, effs', raw)
      else
        let effs' := effects ++ [.load64 .byte false false addrSym]
        let (n1, raw) := intern64 nodes (.eff k)
        (n1, effs', raw)
  | .half =>
      if signed && dstTy.bitWidth > 16 then
        let effs' := effects ++ [.load64 .half true dstTy.is64 addrSym]
        let (n1, raw) := intern64 nodes (.eff k)
        (n1, effs', raw)
      else
        let effs' := effects ++ [.load64 .half false false addrSym]
        let (n1, raw) := intern64 nodes (.eff k)
        (n1, effs', raw)
  | .word =>
      let signExt64 := signed && dstTy.is64
      let effs' := effects ++ [.load64 .word signExt64 signExt64 addrSym]
      let (n1, raw) := intern64 nodes (.eff k)
      (n1, effs', raw)
  | .dword =>
      let effs' := effects ++ [.load64 .dword false true addrSym]
      let (n1, raw) := intern64 nodes (.eff k)
      (n1, effs', raw)

def gatherSyms (valSym : List Nat) (valDef : List Bool) : List Nat → Option (List Nat)
  | [] => some []
  | a :: rest =>
      match valSym[a]?, valDef[a]? with
      | some s, some true =>
          match gatherSyms valSym valDef rest with
          | some tail => some (s :: tail)
          | none => none
      | _, _ => none

structure IrLowerStateA64 where
  valSym  : List Nat
  valDef  : List Bool
  effects : List A64MachEffect
  deriving Repr, DecidableEq

def bindIrBlockParamsA64 (n : Nat) :
    List Sym64 → List Nat → Nat → IrLowerStateA64 → Option (List Sym64 × IrLowerStateA64)
  | nodes, [], _, st => some (nodes, st)
  | nodes, p :: ps, pi, st =>
      if p < n && p < st.valSym.length && p < st.valDef.length then
        let (n1, id) := intern64 nodes (.param pi)
        bindIrBlockParamsA64 n n1 ps (pi + 1)
          { st with valSym := st.valSym.set p id, valDef := st.valDef.set p true }
      else
        none

def irLowerOneInstrA64 (m : ModuleV2) (n : Nat) (nodes : List Sym64) (instr : InstrV2)
    (st : IrLowerStateA64) : Option (List Sym64 × IrLowerStateA64) :=
  match instr with
  | .const dst ty val =>
      if dst < n && dst < st.valSym.length && dst < st.valDef.length then
        let (n1, id) := c64 nodes (maskVal ty val)
        some (n1, { st with valSym := st.valSym.set dst id, valDef := st.valDef.set dst true })
      else none
  | .copy dst src =>
      if dst < n && src < n && dst < st.valSym.length && src < st.valSym.length &&
         dst < st.valDef.length && src < st.valDef.length then
        match st.valDef[src]?, st.valSym[src]? with
        | some true, some sv =>
            some (nodes, { st with valSym := st.valSym.set dst sv, valDef := st.valDef.set dst true })
        | _, _ => none
      else none
  | .binary dst op opTy lhs rhs =>
      if dst < n && lhs < n && rhs < n &&
         dst < st.valSym.length && lhs < st.valSym.length && rhs < st.valSym.length &&
         dst < st.valDef.length && lhs < st.valDef.length && rhs < st.valDef.length then
        match st.valDef[lhs]?, st.valDef[rhs]?, st.valSym[lhs]?, st.valSym[rhs]? with
        | some true, some true, some ls, some rs =>
            let (n1, id) := lowerBinOpSymA64 nodes op opTy ls rs
            some (n1, { st with valSym := st.valSym.set dst id, valDef := st.valDef.set dst true })
        | _, _, _, _ => none
      else none
  | .cast dst op srcTy dstTy src =>
      if dst < n && src < n && dst < st.valSym.length && src < st.valSym.length &&
         dst < st.valDef.length && src < st.valDef.length then
        match st.valDef[src]?, st.valSym[src]? with
        | some true, some sv =>
            let (n1, id) := lowerCastSymA64 nodes op srcTy dstTy sv
            some (n1, { st with valSym := st.valSym.set dst id, valDef := st.valDef.set dst true })
        | _, _ => none
      else none
  | .load dst width signed dstTy addr =>
      if dst < n && addr < n && dst < st.valSym.length && addr < st.valSym.length &&
         dst < st.valDef.length && addr < st.valDef.length then
        match st.valDef[addr]?, st.valSym[addr]? with
        | some true, some av =>
            let (n1, effs', id) := irLowerLoadA64 nodes width signed dstTy av st.effects
            some (n1, { valSym := st.valSym.set dst id
                        valDef := st.valDef.set dst true
                        effects := effs' })
        | _, _ => none
      else none
  | .store width addr val =>
      if addr < n && val < n && addr < st.valSym.length && val < st.valSym.length &&
         addr < st.valDef.length && val < st.valDef.length then
        match st.valDef[addr]?, st.valDef[val]?, st.valSym[addr]?, st.valSym[val]? with
        | some true, some true, some av, some vv =>
            some (nodes, { st with effects := st.effects ++ [.store64 width av vv] })
        | _, _, _, _ => none
      else none
  | .call dst callee args =>
      if dst < n && callee < m.functions.length &&
         dst < st.valSym.length && dst < st.valDef.length then
        match gatherSyms st.valSym st.valDef args with
        | some callArgs =>
            let k := st.effects.length
            let (n1, id) := intern64 nodes (.eff k)
            some (n1, { valSym := st.valSym.set dst id
                        valDef := st.valDef.set dst true
                        effects := st.effects ++ [.call callee callArgs] })
        | none => none
      else none

def irLowerInstrsA64 (m : ModuleV2) (n : Nat) :
    List Sym64 → List InstrV2 → IrLowerStateA64 → Option (List Sym64 × IrLowerStateA64)
  | nodes, [], st => some (nodes, st)
  | nodes, instr :: rest, st =>
      match irLowerOneInstrA64 m n nodes instr st with
      | some (n1, st1) => irLowerInstrsA64 m n n1 rest st1
      | none => none

def lowerIrBlockSymA64 (nodes : List Sym64) (m : ModuleV2) (f : FunctionV2) (block : BlockV2) :
    Option (List Sym64 × IrBlockSym) :=
  let n := f.valueTypes.length
  let st0 : IrLowerStateA64 :=
    { valSym := List.replicate n 0, valDef := List.replicate n false, effects := [] }
  match bindIrBlockParamsA64 n nodes block.params 0 st0 with
  | none => none
  | some (n1, st1) =>
      match irLowerInstrsA64 m n n1 block.instrs st1 with
      | none => none
      | some (n2, st2) =>
          let (n3, z0) := c64 n2 0
          match block.term with
          | .trap =>
              some (n3, { effects := st2.effects, retSym := z0,
                          edge1Syms := [], edge2Syms := [], condSym := z0 })
          | .ret val =>
              if val < n then
                match st2.valDef[val]?, st2.valSym[val]? with
                | some true, some rv =>
                    some (n3, { effects := st2.effects, retSym := rv,
                                edge1Syms := [], edge2Syms := [], condSym := z0 })
                | _, _ => none
              else none
          | .jump _ args =>
              match gatherSyms st2.valSym st2.valDef args with
              | some e1 =>
                  some (n3, { effects := st2.effects, retSym := z0,
                              edge1Syms := e1, edge2Syms := [], condSym := z0 })
              | none => none
          | .brIf cond _ thenArgs _ elseArgs =>
              if cond < n then
                match st2.valDef[cond]?, st2.valSym[cond]? with
                | some true, some cv =>
                    match gatherSyms st2.valSym st2.valDef thenArgs,
                          gatherSyms st2.valSym st2.valDef elseArgs with
                    | some e1, some e2 =>
                        some (n3, { effects := st2.effects, retSym := z0,
                                    edge1Syms := e1, edge2Syms := e2, condSym := cv })
                    | _, _ => none
                | _, _ => none
              else none

structure CmpState where
  sf  : Bool
  lhs : Nat
  rhs : Nat
  deriving Repr, DecidableEq

structure SymMachState where
  regs    : List Nat
  spills  : List Nat
  effects : List A64MachEffect
  flags   : Option CmpState
  deriving Repr, DecidableEq

def regInList (list : List Reg) (r : Reg) : Bool :=
  list.contains r

def checkSavedRegsValid : List Reg → Bool
  | [] => true
  | r :: rest => isCalleeSavedRegA64 r && !rest.contains r && checkSavedRegsValid rest

/-- Check whether writing GP register `rd` is permitted inside a function body (ZR writes allowed). -/
def regWritable (rd : Reg) (savedRegs : List Reg) (hasMem allowX28 : Bool) : Bool :=
  if rd == regZr then true
  else if rd >= 32 || rd == regX18 || rd == regFp || rd == regLr then false
  else if hasMem && rd == regX28 && !allowX28 then false
  else if isCalleeSavedRegA64 rd then regInList savedRegs rd
  else true

def readSymReg (nodes : List Sym64) (st : SymMachState) (r : Reg) :
    Option (List Sym64 × Nat) :=
  if r == regZr then
    some (c64 nodes 0)
  else if r == regX18 then
    none
  else
    match st.regs[r]? with
    | some v => if v == noSym then none else some (nodes, v)
    | none => none

def writeSymReg (st : SymMachState) (rd : Reg) (v : Nat) : SymMachState :=
  if rd != regZr && rd < st.regs.length then
    { st with regs := st.regs.set rd v }
  else
    st

def clobberCallerSavedAux : List Nat → Nat → List Nat
  | [], _ => []
  | v :: rest, r =>
      (if isCallerSavedRegA64 r then noSym else v) :: clobberCallerSavedAux rest (r + 1)

def clobberCallerSaved (regs : List Nat) : List Nat :=
  clobberCallerSavedAux regs 0

def extractA64MemOffset (nodes : List Sym64) (addrSym : Nat) : Option (List Sym64 × Nat) :=
  match nodes[addrSym]? with
  | some .memBase => some (c64 nodes 0)
  | some (.op .addExtUxtw lhs rhs) =>
      match nodes[lhs]? with
      | some .memBase => some (nodes, rhs)
      | _ => none
  | _ => none

def findCalleeByEntryAux (targetIdx : Nat) : List AArch64FuncPlan → Nat → Option Nat
  | [], _ => none
  | fp :: rest, i =>
      if fp.entryIdx == targetIdx then some i else findCalleeByEntryAux targetIdx rest (i + 1)

def findCalleeByEntry (funcs : List AArch64FuncPlan) (targetIdx : Nat) : Option Nat :=
  findCalleeByEntryAux targetIdx funcs 0

def readAbiCallArgs (nodes : List Sym64) (st : SymMachState) (startReg : Reg) :
    Nat → Option (List Sym64 × List Nat)
  | 0 => some (nodes, [])
  | count + 1 =>
      match readSymReg nodes st startReg with
      | none => none
      | some (n1, s) =>
          match readAbiCallArgs n1 st (startReg + 1) count with
          | none => none
          | some (n2, rest) => some (n2, s :: rest)

def condToCmpOp (sf : Bool) (cond : Nat) : Option A64AluOp :=
  if sf then
    if cond == condNe then some .eq64
    else if cond == condEq then some .ne64
    else if cond == condHs then some .ltU64
    else if cond == condHi then some .leU64
    else if cond == condLs then some .gtU64
    else if cond == condLo then some .geU64
    else if cond == condGe then some .ltS64
    else if cond == condGt then some .leS64
    else if cond == condLe then some .gtS64
    else if cond == condLt then some .geS64
    else none
  else
    if cond == condNe then some .eq32
    else if cond == condEq then some .ne32
    else if cond == condHs then some .ltU32
    else if cond == condHi then some .leU32
    else if cond == condLs then some .gtU32
    else if cond == condLo then some .geU32
    else if cond == condGe then some .ltS32
    else if cond == condGt then some .leS32
    else if cond == condLe then some .gtS32
    else if cond == condLt then some .geS32
    else none

def symStepRR (nodes : List Sym64) (fplan : AArch64FuncPlan) (hasMem allowX28 : Bool)
    (op : A64AluOp) (rd rn rm : Reg) (st : SymMachState) : Option (List Sym64 × SymMachState) :=
  if !regWritable rd fplan.savedRegs hasMem allowX28 then none
  else
    match readSymReg nodes st rn with
    | none => none
    | some (n1, a) =>
        match readSymReg n1 st rm with
        | none => none
        | some (n2, b) =>
            let (n3, v) := mkOp64 n2 op a b
            some (n3, writeSymReg st rd v)

def symStepMemLoad (nodes : List Sym64) (fplan : AArch64FuncPlan)
    (hasMem allowEffects allowX28 : Bool) (width : MemWidth) (signed dst64 : Bool)
    (rt rn : Reg) (st : SymMachState) : Option (List Sym64 × SymMachState) :=
  if !allowEffects || !hasMem || rn == regSp ||
     !regWritable rt fplan.savedRegs hasMem allowX28 then none
  else
    match readSymReg nodes st rn with
    | none => none
    | some (n1, base) =>
        match extractA64MemOffset n1 base with
        | none => none
        | some (n2, off) =>
            let k := st.effects.length
            let (n3, v) := intern64 n2 (.eff k)
            let st' := { st with effects := st.effects ++ [.load64 width signed dst64 off] }
            some (n3, writeSymReg st' rt v)

def symStepMemStore (nodes : List Sym64) (hasMem allowEffects : Bool)
    (width : MemWidth) (rt rn : Reg) (st : SymMachState) : Option (List Sym64 × SymMachState) :=
  if !allowEffects || !hasMem || rn == regSp then none
  else
    match readSymReg nodes st rn with
    | none => none
    | some (n1, base) =>
        match readSymReg n1 st rt with
        | none => none
        | some (n2, val) =>
            match extractA64MemOffset n2 base with
            | none => none
            | some (n3, off) =>
                some (n3, { st with effects := st.effects ++ [.store64 width off val] })

def symStepCall (nodes : List Sym64) (m : ModuleV2) (plan : AArch64Plan)
    (progLen pcIdx : Nat) (imm26 : UInt32) (allowEffects : Bool)
    (st : SymMachState) : Option (List Sym64 × SymMachState) :=
  let hasMem := m.memSize > 0
  if !allowEffects then none
  else
    let targetIdx64 := UInt64.ofNat pcIdx + sext26 imm26
    if targetIdx64.toNat ≥ progLen then none
    else
      match findCalleeByEntry plan.funcs targetIdx64.toNat with
      | none => none
      | some callee =>
          match m.functions[callee]? with
          | none => none
          | some cf =>
              match cf.blocks[0]? with
              | none => none
              | some eb =>
                  let argCount := eb.params.length
                  let startInfo : Option (List Sym64 × Reg) :=
                    if hasMem then
                      match readSymReg nodes st regX0 with
                      | some (n1, id) =>
                          match n1[id]? with
                          | some .memBase =>
                              if argCount ≤ 7 then some (n1, regX1) else none
                          | _ => none
                      | none => none
                    else
                      if argCount ≤ 8 then some (nodes, regX0) else none
                  match startInfo with
                  | none => none
                  | some (n1, startReg) =>
                      match readAbiCallArgs n1 st startReg argCount with
                      | none => none
                      | some (n2, callArgs) =>
                          let k := st.effects.length
                          let (n3, effId) := intern64 n2 (.eff k)
                          let regs1 := clobberCallerSaved st.regs
                          let regs2 := regs1.set regX0 effId
                          some (n3, { st with
                            regs := regs2
                            effects := st.effects ++ [.call callee callArgs]
                            flags := none })

def symStepInstr (nodes : List Sym64) (m : ModuleV2) (plan : AArch64Plan)
    (fplan : AArch64FuncPlan) (progLen pcIdx : Nat) (instr : A64Instr)
    (allowEffects allowX28 : Bool) (st : SymMachState) : Option (List Sym64 × SymMachState) :=
  let hasMem := m.memSize > 0
  match instr with
  | .movz sf rd imm16 hw =>
      if !regWritable rd fplan.savedRegs hasMem allowX28 then none
      else if !sf && hw >= 2 then none
      else
        let raw := imm16.toUInt64 <<< UInt64.ofNat (hw * 16)
        let val := maskSf sf raw
        let (n1, id) := c64 nodes val
        some (n1, writeSymReg st rd id)
  | .movk sf rd imm16 hw =>
      if !regWritable rd fplan.savedRegs hasMem allowX28 then none
      else if !sf && hw >= 2 then none
      else
        match readSymReg nodes st rd with
        | none => none
        | some (n1, prevId) =>
            match isConstSym64 n1[prevId]? with
            | none => none
            | some prev =>
                let shift := UInt64.ofNat (hw * 16)
                let clear := ~~~((0xFFFF : UInt64) <<< shift)
                let next := (prev &&& clear) ||| (imm16.toUInt64 <<< shift)
                let val := maskSf sf next
                let (n2, id) := c64 n1 val
                some (n2, writeSymReg st rd id)
  | .orrReg sf rd rn rm =>
      symStepRR nodes fplan hasMem allowX28 (if sf then .or64 else .or32) rd rn rm st
  | .andReg sf rd rn rm =>
      symStepRR nodes fplan hasMem allowX28 (if sf then .and64 else .and32) rd rn rm st
  | .eorReg sf rd rn rm =>
      symStepRR nodes fplan hasMem allowX28 (if sf then .xor64 else .xor32) rd rn rm st
  | .addReg sf rd rn rm =>
      symStepRR nodes fplan hasMem allowX28 (if sf then .add64 else .add32) rd rn rm st
  | .subReg sf rd rn rm =>
      symStepRR nodes fplan hasMem allowX28 (if sf then .sub64 else .sub32) rd rn rm st
  | .subsReg sf rd rn rm =>
      if rd != regZr then none
      else
        match readSymReg nodes st rn with
        | none => none
        | some (n1, a) =>
            match readSymReg n1 st rm with
            | none => none
            | some (n2, b) =>
                some (n2, { st with flags := some { sf := sf, lhs := a, rhs := b } })
  | .addExtUxtw rd rn rm =>
      if rd == regSp || rn == regSp then none
      else symStepRR nodes fplan hasMem allowX28 .addExtUxtw rd rn rm st
  | .lslv sf rd rn rm =>
      symStepRR nodes fplan hasMem allowX28 (if sf then .shl64 else .shl32) rd rn rm st
  | .lsrv sf rd rn rm =>
      symStepRR nodes fplan hasMem allowX28 (if sf then .shrU64 else .shrU32) rd rn rm st
  | .asrv sf rd rn rm =>
      symStepRR nodes fplan hasMem allowX28 (if sf then .shrS64 else .shrS32) rd rn rm st
  | .csinc _ rd rn rm cond =>
      if rn != regZr || rm != regZr then none
      else if !regWritable rd fplan.savedRegs hasMem allowX28 then none
      else
        match st.flags with
        | none => none
        | some cmp =>
            match condToCmpOp cmp.sf cond with
            | none => none
            | some op =>
                let (n1, v) := mkOp64 nodes op cmp.lhs cmp.rhs
                some (n1, writeSymReg st rd v)
  | .sbfm sf rd rn immr imms =>
      if immr != 0 || !regWritable rd fplan.savedRegs hasMem allowX28 then none
      else
        let opOpt : Option A64AluOp :=
          match sf, imms with
          | false, 7  => some .sxtb32
          | false, 15 => some .sxth32
          | true, 7   => some .sxtb64
          | true, 15  => some .sxth64
          | true, 31  => some .sxtw64
          | _, _      => none
        match opOpt with
        | none => none
        | some op =>
            match readSymReg nodes st rn with
            | none => none
            | some (n1, a) =>
                let (n2, z0) := c64 n1 0
                let (n3, v) := mkOp64 n2 op a z0
                some (n3, writeSymReg st rd v)
  | .ldrb rt rn =>
      symStepMemLoad nodes fplan hasMem allowEffects allowX28 .byte false false rt rn st
  | .ldrh rt rn =>
      symStepMemLoad nodes fplan hasMem allowEffects allowX28 .half false false rt rn st
  | .ldrW rt rn =>
      symStepMemLoad nodes fplan hasMem allowEffects allowX28 .word false false rt rn st
  | .ldrsbW rt rn =>
      symStepMemLoad nodes fplan hasMem allowEffects allowX28 .byte true false rt rn st
  | .ldrshW rt rn =>
      symStepMemLoad nodes fplan hasMem allowEffects allowX28 .half true false rt rn st
  | .ldrsbX rt rn =>
      symStepMemLoad nodes fplan hasMem allowEffects allowX28 .byte true true rt rn st
  | .ldrshX rt rn =>
      symStepMemLoad nodes fplan hasMem allowEffects allowX28 .half true true rt rn st
  | .ldrswX rt rn =>
      symStepMemLoad nodes fplan hasMem allowEffects allowX28 .word true true rt rn st
  | .strb rt rn =>
      symStepMemStore nodes hasMem allowEffects .byte rt rn st
  | .strh rt rn =>
      symStepMemStore nodes hasMem allowEffects .half rt rn st
  | .strW rt rn =>
      symStepMemStore nodes hasMem allowEffects .word rt rn st
  | .ldrXImm rt rn imm12 =>
      if rn == regSp then
        if !regWritable rt fplan.savedRegs hasMem allowX28 then none
        else
          match st.spills[imm12.toNat]? with
          | some v => if v == noSym then none else some (nodes, writeSymReg st rt v)
          | none => none
      else if imm12 == 0 then
        symStepMemLoad nodes fplan hasMem allowEffects allowX28 .dword false true rt rn st
      else none
  | .strXImm rt rn imm12 =>
      if rn == regSp then
        match readSymReg nodes st rt with
        | none => none
        | some (n1, val) =>
            if imm12.toNat < st.spills.length then
              some (n1, { st with spills := st.spills.set imm12.toNat val })
            else none
      else if imm12 == 0 then
        symStepMemStore nodes hasMem allowEffects .dword rt rn st
      else none
  | .bl imm26 =>
      symStepCall nodes m plan progLen pcIdx imm26 allowEffects st
  | _ => none

def symExecRangeAux (m : ModuleV2) (plan : AArch64Plan) (fplan : AArch64FuncPlan)
    (prog : List A64Instr) (allowEffects allowX28 : Bool) :
    Nat → Nat → List Sym64 → SymMachState → Option (List Sym64 × SymMachState)
  | 0, _, nodes, st => some (nodes, st)
  | fuel + 1, cur, nodes, st =>
      match prog[cur]? with
      | none => none
      | some instr =>
          match symStepInstr nodes m plan fplan prog.length cur instr allowEffects allowX28 st with
          | none => none
          | some (n1, st1) =>
              symExecRangeAux m plan fplan prog allowEffects allowX28 fuel (cur + 1) n1 st1

def symExecRange (nodes : List Sym64) (m : ModuleV2) (plan : AArch64Plan) (fplan : AArch64FuncPlan)
    (prog : List A64Instr) (start endIdx : Nat) (allowEffects allowX28 : Bool)
    (st : SymMachState) : Option (List Sym64 × SymMachState) :=
  symExecRangeAux m plan fplan prog allowEffects allowX28 (endIdx - start) start nodes st

def checkLocValid (loc : AArch64ValLoc) (fplan : AArch64FuncPlan) (hasMem : Bool) : Bool :=
  match loc with
  | .reg64 r   => r != regZr && regWritable r fplan.savedRegs hasMem false
  | .spill64 s => s < fplan.spillSlots

def initParamLocsAux (fplan : AArch64FuncPlan) (hasMem : Bool) :
    List Sym64 → List AArch64ValLoc → Nat → SymMachState → Option (List Sym64 × SymMachState)
  | nodes, [], _, st => some (nodes, st)
  | nodes, loc :: rest, i, st =>
      if !checkLocValid loc fplan hasMem then none
      else
        let (n1, id) := intern64 nodes (.param i)
        match loc with
        | .reg64 r =>
            match st.regs[r]? with
            | some v =>
                if v != noSym then none
                else initParamLocsAux fplan hasMem n1 rest (i + 1) { st with regs := st.regs.set r id }
            | none => none
        | .spill64 s =>
            match st.spills[s]? with
            | some v =>
                if v != noSym then none
                else initParamLocsAux fplan hasMem n1 rest (i + 1) { st with spills := st.spills.set s id }
            | none => none

def initParamLocs (nodes : List Sym64) (fplan : AArch64FuncPlan) (params : List Nat)
    (locs : List AArch64ValLoc) (hasMem : Bool) (st : SymMachState) :
    Option (List Sym64 × SymMachState) :=
  if params.length != locs.length then none
  else initParamLocsAux fplan hasMem nodes locs 0 st

def checkLocMatchesSym (st : SymMachState) (loc : AArch64ValLoc) (expected : Nat) : Bool :=
  match loc with
  | .reg64 r =>
      match st.regs[r]? with
      | some v => v != noSym && v == expected
      | none => false
  | .spill64 s =>
      match st.spills[s]? with
      | some v => v != noSym && v == expected
      | none => false

def checkLocsMatchSyms (st : SymMachState) : List AArch64ValLoc → List Nat → Bool
  | [], [] => true
  | l :: ls, s :: ss => checkLocMatchesSym st l s && checkLocsMatchSyms st ls ss
  | _, _ => false

def checkEdgeJump (prog : List A64Instr) (start endIdx targetStart : Nat) : Nat × Bool :=
  if endIdx > start then
    let last := endIdx - 1
    match prog[last]? with
    | some ins =>
        match asBImm26 ins with
        | some imm26 =>
            let dst := UInt64.ofNat last + sext26 imm26
            (last, dst.toNat == targetStart)
        | none => (endIdx, endIdx == targetStart)
    | none => (endIdx, false)
  else
    (endIdx, endIdx == targetStart)

def validateEdgeSlice (nodes : List Sym64) (m : ModuleV2) (plan : AArch64Plan)
    (fplan : AArch64FuncPlan) (prog : List A64Instr) (sliceStart sliceEnd target : Nat)
    (expectedSyms : List Nat) (st : SymMachState) : Option (List Sym64) :=
  match fplan.blocks[target]? with
  | none => none
  | some tbp =>
      if sliceStart > sliceEnd || sliceEnd > prog.length then none
      else
        let (moveEnd, jumpOk) := checkEdgeJump prog sliceStart sliceEnd tbp.startIdx
        if !jumpOk then none
        else
          match symExecRange nodes m plan fplan prog sliceStart moveEnd false false st with
          | none => none
          | some (n1, st1) =>
              if n1.length < noSym && checkLocsMatchSyms st1 tbp.paramLocs expectedSyms then
                some n1
              else none

def checkPrologueSavesAux (prog : List A64Instr) (frameBytes : Nat) :
    List Reg → Nat → Nat → Bool
  | [], _, _ => true
  | r :: rest, k, baseIdx =>
      match prog[baseIdx + k]? with
      | none => false
      | some ins =>
          let offBytes := frameBytes - 24 - k * 8
          let expected := encodeA64Instr (.strXImm r regSp (UInt16.ofNat (offBytes / 8)))
          encodeA64Instr ins == expected && checkPrologueSavesAux prog frameBytes rest (k + 1) baseIdx

def checkPrologueSaves (prog : List A64Instr) (savedRegs : List Reg) (frameBytes baseIdx : Nat) : Bool :=
  checkPrologueSavesAux prog frameBytes savedRegs 0 baseIdx

def checkEpilogueRestoresAux (prog : List A64Instr) (frameBytes : Nat) :
    List Reg → Nat → Nat → Bool
  | [], _, _ => true
  | r :: rest, k, baseIdx =>
      match prog[baseIdx + k]? with
      | none => false
      | some ins =>
          let offBytes := frameBytes - 24 - k * 8
          let expected := encodeA64Instr (.ldrXImm r regSp (UInt16.ofNat (offBytes / 8)))
          encodeA64Instr ins == expected && checkEpilogueRestoresAux prog frameBytes rest (k + 1) baseIdx

def checkEpilogueRestores (prog : List A64Instr) (savedRegs : List Reg) (frameBytes baseIdx : Nat) : Bool :=
  checkEpilogueRestoresAux prog frameBytes savedRegs 0 baseIdx

def initEntryParamsAux (startReg : Reg) :
    List Sym64 → Nat → Nat → List Nat → List Nat → List Sym64 × List Nat × List Nat
  | nodes, _, 0, regs, exp => (nodes, regs, exp)
  | nodes, pi, k + 1, regs, exp =>
      let (n1, pId) := intern64 nodes (.param pi)
      initEntryParamsAux startReg n1 (pi + 1) k (regs.set (startReg + pi) pId) (exp ++ [pId])

def validateFuncPrologue (m : ModuleV2) (plan : AArch64Plan) (f : FunctionV2)
    (fplan : AArch64FuncPlan) (prog : List A64Instr) : Bool :=
  let hasMem := m.memSize > 0
  if fplan.frameBytes < 16 || fplan.frameBytes > 2048 || fplan.frameBytes % 16 != 0 then false
  else if !checkSavedRegsValid fplan.savedRegs then false
  else if hasMem && !regInList fplan.savedRegs regX28 then false
  else if (fplan.spillSlots + fplan.savedRegs.length + 2) * 8 > fplan.frameBytes then false
  else if fplan.blocks.length != f.blocks.length then false
  else
    match f.blocks[0]?, fplan.blocks[0]? with
    | some b0, some bp0 =>
        let maxArgs := if hasMem then 7 else 8
        if b0.params.length >= noSym || b0.params.length > maxArgs then false
        else
          let entry := fplan.entryIdx
          let b0Start := bp0.startIdx
          let fixedProLen := 3 + fplan.savedRegs.length
          if entry + fixedProLen > b0Start || b0Start > prog.length then false
          else
            match prog[entry]?, prog[entry + 1]?, prog[entry + 2]? with
            | some i0, some i1, some i2 =>
                let e0 := encodeA64Instr (.subImm true regSp regSp (UInt16.ofNat fplan.frameBytes))
                let e1 := encodeA64Instr (.strXImm regFp regSp (UInt16.ofNat ((fplan.frameBytes - 16) / 8)))
                let e2 := encodeA64Instr (.strXImm regLr regSp (UInt16.ofNat ((fplan.frameBytes - 8) / 8)))
                if encodeA64Instr i0 != e0 || encodeA64Instr i1 != e1 || encodeA64Instr i2 != e2 then false
                else if !checkPrologueSaves prog fplan.savedRegs fplan.frameBytes (entry + 3) then false
                else
                  let (n0, mbId) := intern64 [] .memBase
                  let regs0 := (List.replicate 32 noSym).set regX0 (if hasMem then mbId else noSym)
                  let startReg := if hasMem then regX1 else regX0
                  let (n1, regs1, expectedSyms) :=
                    initEntryParamsAux startReg n0 0 b0.params.length regs0 []
                  let st0 : SymMachState :=
                    { regs := regs1
                      spills := List.replicate fplan.spillSlots noSym
                      effects := []
                      flags := none }
                  match symExecRange n1 m plan fplan prog (entry + fixedProLen) b0Start false true st0 with
                  | none => false
                  | some (n2, st1) =>
                      if hasMem && st1.regs[regX28]? != some mbId then false
                      else n2.length < noSym && checkLocsMatchSyms st1 bp0.paramLocs expectedSyms
            | _, _, _ => false
    | _, _ => false

def validateSingleAArch64Block (m : ModuleV2) (plan : AArch64Plan) (f : FunctionV2)
    (fplan : AArch64FuncPlan) (prog : List A64Instr) (bi : Nat) : Bool :=
  let hasMem := m.memSize > 0
  match f.blocks[bi]?, fplan.blocks[bi]? with
  | some block, some bplan =>
      let start := bplan.startIdx
      let endIdx := bplan.endIdx
      if start > endIdx || endIdx > prog.length ||
         bplan.paramLocs.length != block.params.length ||
         block.params.length >= noSym then false
      else
        match lowerIrBlockSymA64 [] m f block with
        | none => false
        | some (n0, irSym) =>
            if irSym.effects.length >= noSym then false
            else
              let (n1, mbId) := intern64 n0 .memBase
              let regs0 := (List.replicate 32 noSym).set regX28 (if hasMem then mbId else noSym)
              let st0 : SymMachState :=
                { regs := regs0
                  spills := List.replicate fplan.spillSlots noSym
                  effects := []
                  flags := none }
              match initParamLocs n1 fplan block.params bplan.paramLocs hasMem st0 with
              | none => false
              | some (n2, st1) =>
                  match block.term with
                  | .trap =>
                      if endIdx ≤ start then false
                      else
                        let trapIdx := endIdx - 1
                        match symExecRange n2 m plan fplan prog start trapIdx true false st1 with
                        | none => false
                        | some (n3, st2) =>
                            if st2.effects != irSym.effects then false
                            else
                              match prog[trapIdx]? with
                              | some ins =>
                                  n3.length < noSym &&
                                  encodeA64Instr ins == encodeA64Instr (.b 0)
                              | none => false
                  | .ret _ =>
                      let epLen := fplan.savedRegs.length + 4
                      if endIdx < start + epLen then false
                      else
                        let epStart := endIdx - epLen
                        match symExecRange n2 m plan fplan prog start epStart true false st1 with
                        | none => false
                        | some (n3, st2) =>
                            if st2.effects != irSym.effects then false
                            else
                              match readSymReg n3 st2 regX0 with
                              | none => false
                              | some (n4, rv) =>
                                  if rv != irSym.retSym then false
                                  else if !checkEpilogueRestores prog fplan.savedRegs fplan.frameBytes epStart then false
                                  else
                                    let fpIdx := epStart + fplan.savedRegs.length
                                    match prog[fpIdx]?, prog[fpIdx + 1]?, prog[fpIdx + 2]?, prog[fpIdx + 3]? with
                                    | some i0, some i1, some i2, some i3 =>
                                        let e0 := encodeA64Instr (.ldrXImm regFp regSp (UInt16.ofNat ((fplan.frameBytes - 16) / 8)))
                                        let e1 := encodeA64Instr (.ldrXImm regLr regSp (UInt16.ofNat ((fplan.frameBytes - 8) / 8)))
                                        let e2 := encodeA64Instr (.addImm true regSp regSp (UInt16.ofNat fplan.frameBytes))
                                        let e3 := encodeA64Instr .ret
                                        n4.length < noSym &&
                                        encodeA64Instr i0 == e0 &&
                                        encodeA64Instr i1 == e1 &&
                                        encodeA64Instr i2 == e2 &&
                                        encodeA64Instr i3 == e3
                                    | _, _, _, _ => false
                  | .jump target _ =>
                      match fplan.blocks[target]? with
                      | none => false
                      | some tbp =>
                          let (bodyEnd, jumpOk) := checkEdgeJump prog start endIdx tbp.startIdx
                          if !jumpOk then false
                          else
                            match symExecRange n2 m plan fplan prog start bodyEnd true false st1 with
                            | none => false
                            | some (n3, st2) =>
                                st2.effects == irSym.effects &&
                                n3.length < noSym &&
                                checkLocsMatchSyms st2 tbp.paramLocs irSym.edge1Syms
                  | .brIf cond thenTarget _ elseTarget _ =>
                      let brIdx := bplan.brIdx
                      let stub2 := bplan.elseStubIdx
                      if brIdx < start || brIdx + 1 > stub2 || stub2 > endIdx then false
                      else
                        match f.valueTypes[cond]? with
                        | none => false
                        | some condTy =>
                            let expectedSf := condTy.is64
                            match symExecRange n2 m plan fplan prog start brIdx true false st1 with
                            | none => false
                            | some (n3, st2) =>
                                if st2.effects != irSym.effects then false
                                else
                                  match prog[brIdx]? with
                                  | none => false
                                  | some brIns =>
                                      match asCbzOrCbnz brIns with
                                      | none => false
                                      | some (isCbnz, sf, rt, imm19) =>
                                          if sf != expectedSf then false
                                          else
                                            match readSymReg n3 st2 rt with
                                            | none => false
                                            | some (n4, cv) =>
                                                if cv != irSym.condSym then false
                                                else
                                                  let dstIdx64 := UInt64.ofNat brIdx + sext19 imm19
                                                  if dstIdx64.toNat != stub2 then false
                                                  else
                                                    let stSecond : SymMachState := { st2 with effects := [] }
                                                    if !isCbnz then
                                                      match validateEdgeSlice n4 m plan fplan prog (brIdx + 1) stub2
                                                              thenTarget irSym.edge1Syms st2 with
                                                      | none => false
                                                      | some n5 =>
                                                          (validateEdgeSlice n5 m plan fplan prog stub2 endIdx
                                                            elseTarget irSym.edge2Syms stSecond).isSome
                                                    else
                                                      match validateEdgeSlice n4 m plan fplan prog (brIdx + 1) stub2
                                                              elseTarget irSym.edge2Syms st2 with
                                                      | none => false
                                                      | some n5 =>
                                                          (validateEdgeSlice n5 m plan fplan prog stub2 endIdx
                                                            thenTarget irSym.edge1Syms stSecond).isSome
  | _, _ => false

def validateFuncBlocksA64Aux (m : ModuleV2) (plan : AArch64Plan) (f : FunctionV2)
    (fplan : AArch64FuncPlan) (prog : List A64Instr) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, bi =>
      validateSingleAArch64Block m plan f fplan prog bi &&
      validateFuncBlocksA64Aux m plan f fplan prog k (bi + 1)

def validatePlanFuncsA64Aux (m : ModuleV2) (plan : AArch64Plan) (prog : List A64Instr) :
    Nat → Nat → Bool
  | 0, _ => true
  | k + 1, fi =>
      match m.functions[fi]?, plan.funcs[fi]? with
      | some f, some fplan =>
          validateFuncPrologue m plan f fplan prog &&
          validateFuncBlocksA64Aux m plan f fplan prog f.blocks.length 0 &&
          validatePlanFuncsA64Aux m plan prog k (fi + 1)
      | _, _ => false

/-- Gate 2 — Verified AArch64 (`A64`) Register-Allocation Binary Translation Validator.
    Mirrors `magnetite_v2_validator::aarch64_val::validate_aarch64_v2`. -/
def validateAArch64V2 (m : ModuleV2) (plan : AArch64Plan) (codeBytes : List UInt8) : Bool :=
  if !validateModuleV2 m then false
  else if plan.funcs.length != m.functions.length || m.functions.length >= noSym then false
  else if codeBytes.length > 65536 then false
  else
    match decodeA64Bytes codeBytes with
    | none => false
    | some prog => validatePlanFuncsA64Aux m plan prog m.functions.length 0

end Magnetite.AArch64.V2ValidatorSpec
