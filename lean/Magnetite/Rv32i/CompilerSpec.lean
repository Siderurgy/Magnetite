import Magnetite.MiniIR.Spec
import Magnetite.Rv32i.Encode

/-!
# Reference RV32I Compiler Specification

Pure functional Lean 4 specification of the Milestone 2 RV32I backend core,
matching `crates/magnetite-rv32i-core` instruction-for-instruction and byte-for-byte,
including the DAL-A branch-traceability table mapping every `Expr.ifElse` node to
its exact emitted `beq` PC offset.
-/

namespace Magnetite.Rv32i.Compiler

open Magnetite.MiniIR
open Magnetite.Rv32i
open Magnetite.Rv32i.Encode

def profileIdRv32iPure : Nat := 2
def rv32iMaxExprNodes  : Nat := 256

structure Rv32iConfig where
  profileId        : Nat
  maxParams        : Nat
  maxExtraLocals   : Nat
  maxStackDepth    : Nat
  maxControlDepth  : Nat
  maxExprNodes     : Nat
  maxExportNameLen : Nat
  deriving Repr, DecidableEq

def Rv32iConfig.milestone2 : Rv32iConfig :=
  { profileId        := profileIdRv32iPure
    maxParams        := MiniIR.maxParams
    maxExtraLocals   := MiniIR.maxExtraLocals
    maxStackDepth    := MiniIR.maxStackDepth
    maxControlDepth  := MiniIR.maxControlDepth
    maxExprNodes     := rv32iMaxExprNodes
    maxExportNameLen := MiniIR.maxExportNameLen }

def ValidRv32iConfig (cfg : Rv32iConfig) : Prop :=
  cfg = Rv32iConfig.milestone2

def SupportedRv32iFunction (f : MiniIR.Function) : Prop :=
  ValidExportName f.name ∧
  f.paramCount ≤ maxParams ∧
  f.localCount ≤ maxExtraLocals ∧
  f.resultCount = 1 ∧
  ExprWellFormed (f.paramCount + f.localCount) f.body ∧
  nodeCount f.body ≤ rv32iMaxExprNodes ∧
  stackDepth f.body ≤ maxStackDepth ∧
  controlDepth f.body ≤ maxControlDepth

def SupportedRv32iModule (m : MiniIR.Module) : Prop :=
  m.version = miniIRVersion ∧
  m.featureFlags = 0 ∧
  ∃ f, m.functions = [f] ∧ SupportedRv32iFunction f

/-- True iff `v` fits in a signed 12-bit RV32I immediate (`[-2048, +2047]`). -/
def fitsSignedImm12 (v : UInt32) : Bool :=
  decide (v < 0x800) || decide (v ≥ 0xFFFFF800)

/-- Number of RV32I instructions emitted for constant `v`. -/
def constInstrCount (v : UInt32) : Nat :=
  if fitsSignedImm12 v then 1
  else if (v &&& 0xFFF) == 0 then 1
  else 2

/-- Number of RV32I instructions emitted for binary operator `op`. -/
def binopInstrCount : MiniIR.BinOp → Nat
  | .add | .sub | .and | .or | .xor | .shl | .shrU | .ltU | .gtU => 1
  | .eq | .ne | .leU | .geU => 2
  | .divS => 0

/-- Exact number of RV32I instructions emitted for expression `e`. -/
def exprInstrCount : MiniIR.Expr → Nat
  | .const v => constInstrCount v
  | .localGet _ => 1
  | .localLet _ val body => 1 + exprInstrCount val + exprInstrCount body
  | .binary op l r => 2 + binopInstrCount op + exprInstrCount l + exprInstrCount r
  | .ifElse c t e => 2 + exprInstrCount c + exprInstrCount t + exprInstrCount e
  | .unsupported _ => 0

/-- Number of `ifElse` nodes in `e`. -/
def ifCount : MiniIR.Expr → Nat
  | .const _ => 0
  | .localGet _ => 0
  | .localLet _ val body => ifCount val + ifCount body
  | .binary _ l r => ifCount l + ifCount r
  | .ifElse c t e => ifCount c + 1 + ifCount t + ifCount e
  | .unsupported _ => 0

/-- Compile constant `v` into `a0` (1 or 2 instructions). -/
def compileConstA0 (v : UInt32) : List Instr :=
  if fitsSignedImm12 v then
    [.addi regA0 regZero (v &&& 0xFFF)]
  else if (v &&& 0xFFF) == 0 then
    [.lui regA0 v]
  else
    let hi := (v + 0x800) &&& 0xFFFFF000
    let lo := v &&& 0xFFF
    [.lui regA0 hi, .addi regA0 regA0 lo]

/-- Compile binary operator `op` on `(lhs = t0, rhs = a0)` into `a0`. -/
def compileBinOpT0A0 : MiniIR.BinOp → Option (List Instr)
  | .add  => some [.add regA0 regT0 regA0]
  | .sub  => some [.sub regA0 regT0 regA0]
  | .and  => some [.and regA0 regT0 regA0]
  | .or   => some [.or regA0 regT0 regA0]
  | .xor  => some [.xor regA0 regT0 regA0]
  | .shl  => some [.sll regA0 regT0 regA0]
  | .shrU => some [.srl regA0 regT0 regA0]
  | .ltU  => some [.sltu regA0 regT0 regA0]
  | .gtU  => some [.sltu regA0 regA0 regT0]
  | .eq   => some [.xor regA0 regT0 regA0, .sltiu regA0 regA0 1]
  | .ne   => some [.xor regA0 regT0 regA0, .sltu regA0 regZero regA0]
  | .leU  => some [.sltu regA0 regA0 regT0, .xori regA0 regA0 1]
  | .geU  => some [.sltu regA0 regT0 regA0, .xori regA0 regA0 1]
  | .divS => none

/-- Compile an expression at temporary operand-stack depth `tempDepth`, leaving result in `a0`. -/
def compileExpr (totalLocals : Nat) : Nat → MiniIR.Expr → Option (List Instr)
  | _, .const v => some (compileConstA0 v)
  | _, .localGet idx => some [.lw regA0 regSp (UInt32.ofNat (idx * 4))]
  | d, .localLet idx val body => do
      let vi ← compileExpr totalLocals d val
      let bi ← compileExpr totalLocals d body
      some (vi ++ [.sw regSp regA0 (UInt32.ofNat (idx * 4))] ++ bi)
  | d, .binary op l r => do
      let li ← compileExpr totalLocals d l
      let ri ← compileExpr totalLocals (d + 1) r
      let oi ← compileBinOpT0A0 op
      let tempOff := UInt32.ofNat ((totalLocals + d) * 4)
      some (li ++ [.sw regSp regA0 tempOff] ++ ri ++ [.lw regT0 regSp tempOff] ++ oi)
  | d, .ifElse c t e => do
      let ci ← compileExpr totalLocals d c
      let ti ← compileExpr totalLocals d t
      let ei ← compileExpr totalLocals d e
      let elseRel := UInt32.ofNat ((exprInstrCount t + 2) * 4)
      let joinRel := UInt32.ofNat ((exprInstrCount e + 1) * 4)
      some (ci ++ [.beq regA0 regZero elseRel] ++ ti ++ [.jal regZero joinRel] ++ ei)
  | _, .unsupported _ => none

/-- Collect exact DAL-A branch-traceability entries for `e` emitted starting at byte offset `basePcOff`
    and sequential branch index `baseIfIdx`. -/
def collectBranchTrace : MiniIR.Expr → Nat → Nat → List BranchTraceEntry
  | .const _, _, _ => []
  | .localGet _, _, _ => []
  | .localLet _ val body, basePcOff, baseIfIdx =>
      let vt := collectBranchTrace val basePcOff baseIfIdx
      let bodyPc := basePcOff + (exprInstrCount val + 1) * 4
      let bt := collectBranchTrace body bodyPc (baseIfIdx + ifCount val)
      vt ++ bt
  | .binary _ l r, basePcOff, baseIfIdx =>
      let lt := collectBranchTrace l basePcOff baseIfIdx
      let rPc := basePcOff + (exprInstrCount l + 1) * 4
      let rt := collectBranchTrace r rPc (baseIfIdx + ifCount l)
      lt ++ rt
  | .ifElse c t e, basePcOff, baseIfIdx =>
      let ct := collectBranchTrace c basePcOff baseIfIdx
      let beqPc := basePcOff + exprInstrCount c * 4
      let elseRel := (exprInstrCount t + 2) * 4
      let elsePc := beqPc + elseRel
      let joinPc := elsePc + exprInstrCount e * 4
      let myIdx := baseIfIdx + ifCount c
      let entry : BranchTraceEntry :=
        { ifIndex := myIdx, beqPcOffset := beqPc, elsePcOffset := elsePc, joinPcOffset := joinPc }
      let tt := collectBranchTrace t (beqPc + 4) (myIdx + 1)
      let et := collectBranchTrace e elsePc (myIdx + 1 + ifCount t)
      ct ++ [entry] ++ tt ++ et
  | .unsupported _, _, _ => []

/-- 16-byte-aligned bounded stack frame size for `totalLocals + maxStack` 32-bit slots. -/
def computeFrameBytes (totalLocals maxStack : Nat) : Nat :=
  let raw := (totalLocals + maxStack) * 4
  ((raw + 15) / 16) * 16

def compileParamStores (paramCount : Nat) : List Instr :=
  (if paramCount ≥ 1 then [.sw regSp regA0 0] else []) ++
  (if paramCount ≥ 2 then [.sw regSp regA1 4] else []) ++
  (if paramCount ≥ 3 then [.sw regSp regA2 8] else []) ++
  (if paramCount ≥ 4 then [.sw regSp regA3 12] else [])

def compileExtraLocalZerosAux (paramCount : Nat) : Nat → Nat → List Instr
  | _, 0 => []
  | j, k + 1 => .sw regSp regZero (UInt32.ofNat ((paramCount + j) * 4)) ::
      compileExtraLocalZerosAux paramCount (j + 1) k

def compileExtraLocalZeros (paramCount localCount : Nat) : List Instr :=
  compileExtraLocalZerosAux paramCount 0 localCount

def compilePrologue (paramCount localCount frameBytes : Nat) : List Instr :=
  let negFrame12 := (0 - UInt32.ofNat frameBytes) &&& 0xFFF
  [.addi regSp regSp negFrame12] ++
  compileParamStores paramCount ++
  compileExtraLocalZeros paramCount localCount

def compileEpilogue (frameBytes : Nat) : List Instr :=
  [.addi regSp regSp (UInt32.ofNat frameBytes), .jalr regZero regRa 0]

structure CompiledRv32iSpec where
  instrs      : List Instr
  codeBytes   : List UInt8
  frameBytes  : Nat
  branchTable : List BranchTraceEntry
  deriving Repr, DecidableEq

/-- Complete pure functional RV32I compiler specification. -/
def compileToRv32i (m : MiniIR.Module) : Option CompiledRv32iSpec :=
  if m.version != miniIRVersion || m.featureFlags != 0 then
    none
  else
    match m.functions with
    | [f] =>
        if !isValidExportName f.name then none
        else if f.paramCount > maxParams then none
        else if f.localCount > maxExtraLocals then none
        else if f.resultCount != 1 then none
        else if !exprWellFormedB (f.paramCount + f.localCount) f.body then none
        else if nodeCount f.body > rv32iMaxExprNodes then none
        else if stackDepth f.body > maxStackDepth then none
        else if controlDepth f.body > maxControlDepth then none
        else
          let totalLocals := f.paramCount + f.localCount
          let frameBytes := computeFrameBytes totalLocals (stackDepth f.body)
          let pro := compilePrologue f.paramCount f.localCount frameBytes
          let epi := compileEpilogue frameBytes
          match compileExpr totalLocals 0 f.body with
          | none => none
          | some bodyInstrs =>
              let instrs := pro ++ bodyInstrs ++ epi
              let branches := collectBranchTrace f.body (pro.length * 4) 0
              some {
                instrs := instrs
                codeBytes := encodeProgram instrs
                frameBytes := frameBytes
                branchTable := branches
              }
    | _ => none

end Magnetite.Rv32i.Compiler
