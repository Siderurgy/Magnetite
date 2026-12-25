import Magnetite.MiniIRv2.Spec
import Magnetite.Rv32i.Syntax
import Magnetite.Rv32i.Encode
import Magnetite.Rv32i.Semantics

/-!
# Gate 2: RV32I Direct-Binary Translation Validator Specification

Pure Lean 4 specification mirroring `crates/magnetite-v2-validator/src/rv32i_val.rs`.
Decodes raw `.text` machine-code bytes directly via `Magnetite.Rv32i.Encode.decodeProgram`
and checks ILP32 ABI framing, callee-saved register discipline, spill-slot bounds,
linear-memory base addressing (`s11`), and exact 32-bit/64-bit symbolic equivalence
against `MiniIR v2` across every basic block, branch, loop, and call.
-/

namespace Magnetite.Rv32i.V2ValidatorSpec

open Magnetite.MiniIRv2
open Magnetite.Rv32i
open Magnetite.Rv32i.Encode
open Magnetite.Rv32i.Semantics

def regZero : Nat := 0
def regRa   : Nat := 1
def regSp   : Nat := 2
def regGp   : Nat := 3
def regTp   : Nat := 4
def regT0   : Nat := 5
def regT2   : Nat := 7
def regS0   : Nat := 8
def regS1   : Nat := 9
def regA0   : Nat := 10
def regA1   : Nat := 11
def regA7   : Nat := 17
def regS2   : Nat := 18
def regS11  : Nat := 27
def regT3   : Nat := 28
def regT6   : Nat := 31

def isCalleeSavedReg (r : Nat) : Bool :=
  r == regS0 || r == regS1 || (r >= regS2 && r <= regS11)

def isCallerSavedReg (r : Nat) : Bool :=
  r == regRa || (r >= regT0 && r <= regT2) || (r >= regA0 && r <= regA7) || (r >= regT3 && r <= regT6)

inductive ValLoc where
  | reg32   (r : Nat)
  | spill32 (s : Nat)
  | reg64   (rlo rhi : Nat)
  | spill64 (s : Nat)
  deriving Repr, DecidableEq

structure Rv32iBlockPlan where
  startIdx    : Nat
  endIdx      : Nat
  brIdx       : Nat
  elseStubIdx : Nat
  paramLocs   : List ValLoc
  deriving Repr, DecidableEq

structure Rv32iFuncPlan where
  entryIdx   : Nat
  frameBytes : Nat
  spillSlots : Nat
  savedRegs  : List Nat
  blocks     : List Rv32iBlockPlan
  deriving Repr, DecidableEq

structure Rv32iPlan where
  funcs : List Rv32iFuncPlan
  deriving Repr, DecidableEq

/-- Exact maximum stack frame size (in bytes) across all functions in `plan`. -/
def planMaxFrameBytes (plan : Rv32iPlan) : Nat :=
  plan.funcs.foldl (fun acc fp => max acc fp.frameBytes) 0

inductive RvAluOp where
  | add | sub | and | or | xor | sll | srl | sra | slt | sltu
  deriving Repr, DecidableEq

inductive Sym32 where
  | const   (v : UInt32)
  | paramLo (idx : Nat)
  | paramHi (idx : Nat)
  | effLo   (idx : Nat)
  | effHi   (idx : Nat)
  | memBase
  | op      (op : RvAluOp) (lhs rhs : Nat)
  deriving Repr, DecidableEq

inductive MachEffect where
  | load32  (width : MemWidth) (signed : Bool) (addr : Nat)
  | store32 (width : MemWidth) (addr val : Nat)
  | call    (callee : Nat) (args : List Nat)
  deriving Repr, DecidableEq

def evalRvAlu (op : RvAluOp) (a b : UInt32) : UInt32 :=
  let sh := b &&& 31
  match op with
  | .add  => a + b
  | .sub  => a - b
  | .and  => a &&& b
  | .or   => a ||| b
  | .xor  => a ^^^ b
  | .sll  => a <<< sh
  | .srl  => a >>> sh
  | .sra  => sra32 a b
  | .slt  => if slt32 a b then 1 else 0
  | .sltu => if a < b then 1 else 0

def findSym32Aux (target : Sym32) : List Sym32 → Nat → Option Nat
  | [], _ => none
  | x :: xs, i => if x == target then some i else findSym32Aux target xs (i + 1)

def findSym32At (nodes : List Sym32) (target : Sym32) (i : Nat) : Option Nat :=
  findSym32Aux target (nodes.drop i) i

theorem findSym32At_eq (nodes : List Sym32) (target : Sym32) (i : Nat) :
    findSym32At nodes target i =
      if h : i < nodes.length then
        if nodes[i] == target then some i
        else findSym32At nodes target (i + 1)
      else none := by
  unfold findSym32At
  by_cases h : i < nodes.length
  · rw [dite_eq_left h, List.drop_eq_getElem_cons h, findSym32Aux]
  · rw [dite_eq_right h, List.drop_of_length_le (Nat.le_of_not_lt h), findSym32Aux]

def arenaIntern32 (nodes : List Sym32) (node : Sym32) : List Sym32 × Nat :=
  match findSym32At nodes node 0 with
  | some idx => (nodes, idx)
  | none => (nodes ++ [node], nodes.length)

def isCommRvAlu : RvAluOp → Bool
  | .add | .and | .or | .xor => true
  | _ => false

inductive Op32Plan where
  | existing     (id : Nat)
  | const        (v : UInt32)
  | reassocMem   (mb off add : Nat)
  | reassocConst (x : Nat) (sum : UInt32)
  | node         (op : RvAluOp) (lhs rhs : Nat)
  deriving Repr, DecidableEq

def isConstSym32 : Option Sym32 → Option UInt32
  | some (.const v) => some v
  | _ => none

def isMemBaseOpt : Option Sym32 → Bool
  | some .memBase => true
  | _ => false

def trySelfOp32 (op : RvAluOp) (lhs : Nat) : Option Op32Plan :=
  match op with
  | .sub | .xor | .slt | .sltu => some (.const 0)
  | .and | .or => some (.existing lhs)
  | _ => none

def tryRightConstOp32 (op : RvAluOp) (nl : Nat) (c : UInt32) : Option Op32Plan :=
  match op with
  | .add | .xor => if c == 0 then some (.existing nl) else none
  | .sub =>
      if c == 0 then some (.existing nl)
      else some (.reassocConst nl (0 - c))
  | .or =>
      if c == 0 then some (.existing nl)
      else if c == 0xFFFFFFFF then some (.const 0xFFFFFFFF)
      else none
  | .and =>
      if c == 0 then some (.const 0)
      else if c == 0xFFFFFFFF then some (.existing nl)
      else none
  | .sll | .srl | .sra => if (c &&& 31) == 0 then some (.existing nl) else none
  | _ => none

def tryLeftZeroOp32 : RvAluOp → Option Op32Plan
  | .sll | .srl | .sra => some (.const 0)
  | _ => none

def tryReassocAddOp32 (nodes : List Sym32) (nln : Option Sym32) (nr : Nat) (nrn : Option Sym32) :
    Option Op32Plan :=
  match nln with
  | some (.op .add innerL innerR) =>
      if isMemBaseOpt nodes[innerL]? && !isMemBaseOpt nrn then
        some (.reassocMem innerL innerR nr)
      else
        match isConstSym32 nodes[innerR]?, isConstSym32 nrn with
        | some c1, some c2 => some (.reassocConst innerL (c1 + c2))
        | _, _ => none
  | _ => none

def planOp32 (nodes : List Sym32) (op : RvAluOp) (lhs rhs : Nat) : Op32Plan :=
  let ln := nodes[lhs]?
  let rn := nodes[rhs]?
  match isConstSym32 ln, isConstSym32 rn with
  | some a, some b => .const (evalRvAlu op a b)
  | _, _ =>
      match if lhs == rhs then trySelfOp32 op lhs else none with
      | some p => p
      | none =>
          let swapMem := (op == .add) && isMemBaseOpt rn && !isMemBaseOpt ln
          let swapComm := isCommRvAlu op && (isConstSym32 ln).isSome && (isConstSym32 rn).isNone
          let doSwap := swapMem || swapComm
          let nl := if doSwap then rhs else lhs
          let nr := if doSwap then lhs else rhs
          let nln := nodes[nl]?
          let nrn := nodes[nr]?
          match (match isConstSym32 nrn with | some c => tryRightConstOp32 op nl c | none => none) with
          | some p => p
          | none =>
              match (if isConstSym32 nln == some 0 then tryLeftZeroOp32 op else none) with
              | some p => p
              | none =>
                  match (if op == .add then tryReassocAddOp32 nodes nln nr nrn else none) with
                  | some p => p
                  | none => .node op nl nr

def mkOp32Fuel : Nat → List Sym32 → RvAluOp → Nat → Nat → List Sym32 × Nat
  | 0, nodes, op, lhs, rhs => arenaIntern32 nodes (.op op lhs rhs)
  | fuel + 1, nodes, op, lhs, rhs =>
      match planOp32 nodes op lhs rhs with
      | .existing id => (nodes, id)
      | .const c => arenaIntern32 nodes (.const c)
      | .reassocMem mb off add =>
          let (nodes1, combinedOff) := mkOp32Fuel fuel nodes .add off add
          mkOp32Fuel fuel nodes1 .add mb combinedOff
      | .reassocConst x sum =>
          let (nodes1, sc) := arenaIntern32 nodes (.const sum)
          mkOp32Fuel fuel nodes1 .add x sc
      | .node op' nl nr => arenaIntern32 nodes (.op op' nl nr)

def mkOp32 (nodes : List Sym32) (op : RvAluOp) (lhs rhs : Nat) : List Sym32 × Nat :=
  mkOp32Fuel (2 * (lhs + rhs) + 6) nodes op lhs rhs

def c32 (nodes : List Sym32) (v : UInt32) : List Sym32 × Nat :=
  arenaIntern32 nodes (.const v)

def maskSym32 (nodes : List Sym32) (ty : IntTy) (x : Nat) : List Sym32 × Nat :=
  match ty with
  | .u8 | .i8 =>
      let (nodes1, m) := c32 nodes 0xFF
      mkOp32 nodes1 .and x m
  | .u16 | .i16 =>
      let (nodes1, m) := c32 nodes 0xFFFF
      mkOp32 nodes1 .and x m
  | _ => (nodes, x)

def sextSym32 (nodes : List Sym32) (ty : IntTy) (x : Nat) : List Sym32 × Nat :=
  match ty with
  | .u8 | .i8 =>
      let (nodes1, s24) := c32 nodes 24
      let (nodes2, up) := mkOp32 nodes1 .sll x s24
      mkOp32 nodes2 .sra up s24
  | .u16 | .i16 =>
      let (nodes1, s16) := c32 nodes 16
      let (nodes2, up) := mkOp32 nodes1 .sll x s16
      mkOp32 nodes2 .sra up s16
  | _ => (nodes, x)

def shiftMaskSym32 (nodes : List Sym32) (ty : IntTy) (b : Nat) : List Sym32 × Nat :=
  match ty with
  | .u8 | .i8 =>
      let (nodes1, m) := c32 nodes 7
      mkOp32 nodes1 .and b m
  | .u16 | .i16 =>
      let (nodes1, m) := c32 nodes 15
      mkOp32 nodes1 .and b m
  | _ => (nodes, b)

def lowerLt64Aux (nodes : List Sym32) (hiOp : RvAluOp) (one aLo aHi bLo bHi : Nat) :
    List Sym32 × Nat :=
  let (n1, hiLt)  := mkOp32 nodes hiOp aHi bHi
  let (n2, hiXor) := mkOp32 n1 .xor aHi bHi
  let (n3, hiEq)  := mkOp32 n2 .sltu hiXor one
  let (n4, loLt)  := mkOp32 n3 .sltu aLo bLo
  let (n5, tie)   := mkOp32 n4 .and hiEq loLt
  mkOp32 n5 .or hiLt tie

def lowerBinOpSym64 (nodes : List Sym32) (op : BinOpV2) (aLo aHi bLo bHi : Nat) :
    List Sym32 × Nat × Nat :=
  let (n0, z0) := c32 nodes 0
  let (n1, one)  := c32 n0 1
  match op with
  | .add =>
      let (n2, lo)    := mkOp32 n1 .add aLo bLo
      let (n3, carry) := mkOp32 n2 .sltu lo aLo
      let (n4, hi0)   := mkOp32 n3 .add aHi bHi
      let (n5, hi)    := mkOp32 n4 .add hi0 carry
      (n5, lo, hi)
  | .sub =>
      let (n2, borrow) := mkOp32 n1 .sltu aLo bLo
      let (n3, lo)     := mkOp32 n2 .sub aLo bLo
      let (n4, hi0)    := mkOp32 n3 .sub aHi bHi
      let (n5, hi)     := mkOp32 n4 .sub hi0 borrow
      (n5, lo, hi)
  | .and =>
      let (n2, lo) := mkOp32 n1 .and aLo bLo
      let (n3, hi) := mkOp32 n2 .and aHi bHi
      (n3, lo, hi)
  | .or =>
      let (n2, lo) := mkOp32 n1 .or aLo bLo
      let (n3, hi) := mkOp32 n2 .or aHi bHi
      (n3, lo, hi)
  | .xor =>
      let (n2, lo) := mkOp32 n1 .xor aLo bLo
      let (n3, hi) := mkOp32 n2 .xor aHi bHi
      (n3, lo, hi)
  | .shl =>
      let (n2, c26)      := c32 n1 26
      let (n3, c31)      := c32 n2 31
      let (n4, all1)     := c32 n3 0xFFFFFFFF
      let (n5, big0)     := mkOp32 n4 .sll bLo c26
      let (n6, big)      := mkOp32 n5 .sra big0 c31
      let (n7, notBig)   := mkOp32 n6 .xor big all1
      let (n8, s5)       := mkOp32 n7 .and bLo c31
      let (n9, invS5)    := mkOp32 n8 .xor s5 c31
      let (n10, loSmall) := mkOp32 n9 .sll aLo s5
      let (n11, hiL)     := mkOp32 n10 .sll aHi s5
      let (n12, loR1)    := mkOp32 n11 .srl aLo one
      let (n13, hiR)     := mkOp32 n12 .srl loR1 invS5
      let (n14, hiSmall) := mkOp32 n13 .or hiL hiR
      let (n15, resLo)   := mkOp32 n14 .and loSmall notBig
      let (n16, h1)      := mkOp32 n15 .and loSmall big
      let (n17, h2)      := mkOp32 n16 .and hiSmall notBig
      let (n18, resHi)   := mkOp32 n17 .or h1 h2
      (n18, resLo, resHi)
  | .shrU =>
      let (n2, c26)      := c32 n1 26
      let (n3, c31)      := c32 n2 31
      let (n4, all1)     := c32 n3 0xFFFFFFFF
      let (n5, big0)     := mkOp32 n4 .sll bLo c26
      let (n6, big)      := mkOp32 n5 .sra big0 c31
      let (n7, notBig)   := mkOp32 n6 .xor big all1
      let (n8, s5)       := mkOp32 n7 .and bLo c31
      let (n9, invS5)    := mkOp32 n8 .xor s5 c31
      let (n10, hiSmall) := mkOp32 n9 .srl aHi s5
      let (n11, loR)     := mkOp32 n10 .srl aLo s5
      let (n12, hiL1)    := mkOp32 n11 .sll aHi one
      let (n13, loL)     := mkOp32 n12 .sll hiL1 invS5
      let (n14, loSmall) := mkOp32 n13 .or loR loL
      let (n15, resHi)   := mkOp32 n14 .and hiSmall notBig
      let (n16, l1)      := mkOp32 n15 .and hiSmall big
      let (n17, l2)      := mkOp32 n16 .and loSmall notBig
      let (n18, resLo)   := mkOp32 n17 .or l1 l2
      (n18, resLo, resHi)
  | .shrS =>
      let (n2, c26)      := c32 n1 26
      let (n3, c31)      := c32 n2 31
      let (n4, all1)     := c32 n3 0xFFFFFFFF
      let (n5, big0)     := mkOp32 n4 .sll bLo c26
      let (n6, big)      := mkOp32 n5 .sra big0 c31
      let (n7, notBig)   := mkOp32 n6 .xor big all1
      let (n8, s5)       := mkOp32 n7 .and bLo c31
      let (n9, invS5)    := mkOp32 n8 .xor s5 c31
      let (n10, sign)    := mkOp32 n9 .sra aHi c31
      let (n11, hiSmall) := mkOp32 n10 .sra aHi s5
      let (n12, loR)     := mkOp32 n11 .srl aLo s5
      let (n13, hiL1)    := mkOp32 n12 .sll aHi one
      let (n14, loL)     := mkOp32 n13 .sll hiL1 invS5
      let (n15, loSmall) := mkOp32 n14 .or loR loL
      let (n16, h1)      := mkOp32 n15 .and sign big
      let (n17, h2)      := mkOp32 n16 .and hiSmall notBig
      let (n18, resHi)   := mkOp32 n17 .or h1 h2
      let (n19, l1)      := mkOp32 n18 .and hiSmall big
      let (n20, l2)      := mkOp32 n19 .and loSmall notBig
      let (n21, resLo)   := mkOp32 n20 .or l1 l2
      (n21, resLo, resHi)
  | .eq =>
      let (n2, xlo)  := mkOp32 n1 .xor aLo bLo
      let (n3, xhi)  := mkOp32 n2 .xor aHi bHi
      let (n4, diff) := mkOp32 n3 .or xlo xhi
      let (n5, res)  := mkOp32 n4 .sltu diff one
      (n5, res, z0)
  | .ne =>
      let (n2, xlo)  := mkOp32 n1 .xor aLo bLo
      let (n3, xhi)  := mkOp32 n2 .xor aHi bHi
      let (n4, diff) := mkOp32 n3 .or xlo xhi
      let (n5, res)  := mkOp32 n4 .sltu z0 diff
      (n5, res, z0)
  | .ltU =>
      let (n2, res) := lowerLt64Aux n1 .sltu one aLo aHi bLo bHi
      (n2, res, z0)
  | .gtU =>
      let (n2, res) := lowerLt64Aux n1 .sltu one bLo bHi aLo aHi
      (n2, res, z0)
  | .leU =>
      let (n2, zero2) := c32 n1 0
      let (n3, one2)  := c32 n2 1
      let (n4, gt)    := lowerLt64Aux n3 .sltu one2 bLo bHi aLo aHi
      let _ := zero2
      let (n5, res)   := mkOp32 n4 .xor gt one
      (n5, res, z0)
  | .geU =>
      let (n2, zero2) := c32 n1 0
      let (n3, one2)  := c32 n2 1
      let (n4, lt)    := lowerLt64Aux n3 .sltu one2 aLo aHi bLo bHi
      let _ := zero2
      let (n5, res)   := mkOp32 n4 .xor lt one
      (n5, res, z0)
  | .ltS =>
      let (n2, res) := lowerLt64Aux n1 .slt one aLo aHi bLo bHi
      (n2, res, z0)
  | .gtS =>
      let (n2, res) := lowerLt64Aux n1 .slt one bLo bHi aLo aHi
      (n2, res, z0)
  | .leS =>
      let (n2, zero2) := c32 n1 0
      let (n3, one2)  := c32 n2 1
      let (n4, gt)    := lowerLt64Aux n3 .slt one2 bLo bHi aLo aHi
      let _ := zero2
      let (n5, res)   := mkOp32 n4 .xor gt one
      (n5, res, z0)
  | .geS =>
      let (n2, zero2) := c32 n1 0
      let (n3, one2)  := c32 n2 1
      let (n4, lt)    := lowerLt64Aux n3 .slt one2 aLo aHi bLo bHi
      let _ := zero2
      let (n5, res)   := mkOp32 n4 .xor lt one
      (n5, res, z0)

def lowerBinOpSym (nodes : List Sym32) (op : BinOpV2) (opTy : IntTy) (aLo aHi bLo bHi : Nat) :
    List Sym32 × Nat × Nat :=
  if opTy.is64 then
    lowerBinOpSym64 nodes op aLo aHi bLo bHi
  else
    let (n0, z0) := c32 nodes 0
    let (n1, one)  := c32 n0 1
    let (n2, res) := match op with
      | .add =>
          let (na, s) := mkOp32 n1 .add aLo bLo
          maskSym32 na opTy s
      | .sub =>
          let (na, s) := mkOp32 n1 .sub aLo bLo
          maskSym32 na opTy s
      | .and => mkOp32 n1 .and aLo bLo
      | .or  => mkOp32 n1 .or aLo bLo
      | .xor => mkOp32 n1 .xor aLo bLo
      | .shl =>
          let (na, sh) := shiftMaskSym32 n1 opTy bLo
          let (nb, s)  := mkOp32 na .sll aLo sh
          maskSym32 nb opTy s
      | .shrU =>
          let (na, sh) := shiftMaskSym32 n1 opTy bLo
          mkOp32 na .srl aLo sh
      | .shrS =>
          let (na, sa) := sextSym32 n1 opTy aLo
          let (nb, sh) := shiftMaskSym32 na opTy bLo
          let (nc, s)  := mkOp32 nb .sra sa sh
          maskSym32 nc opTy s
      | .eq =>
          let (na, x) := mkOp32 n1 .xor aLo bLo
          mkOp32 na .sltu x one
      | .ne =>
          let (na, x) := mkOp32 n1 .xor aLo bLo
          mkOp32 na .sltu z0 x
      | .ltU => mkOp32 n1 .sltu aLo bLo
      | .gtU => mkOp32 n1 .sltu bLo aLo
      | .leU =>
          let (na, gt) := mkOp32 n1 .sltu bLo aLo
          mkOp32 na .xor gt one
      | .geU =>
          let (na, lt) := mkOp32 n1 .sltu aLo bLo
          mkOp32 na .xor lt one
      | .ltS =>
          let (na, sa) := sextSym32 n1 opTy aLo
          let (nb, sb) := sextSym32 na opTy bLo
          mkOp32 nb .slt sa sb
      | .gtS =>
          let (na, sa) := sextSym32 n1 opTy aLo
          let (nb, sb) := sextSym32 na opTy bLo
          mkOp32 nb .slt sb sa
      | .leS =>
          let (na, sa) := sextSym32 n1 opTy aLo
          let (nb, sb) := sextSym32 na opTy bLo
          let (nc, gt) := mkOp32 nb .slt sb sa
          mkOp32 nc .xor gt one
      | .geS =>
          let (na, sa) := sextSym32 n1 opTy aLo
          let (nb, sb) := sextSym32 na opTy bLo
          let (nc, lt) := mkOp32 nb .slt sa sb
          mkOp32 nc .xor lt one
    (n2, res, z0)

def lowerCastSym (nodes : List Sym32) (op : CastOp) (srcTy dstTy : IntTy) (sLo sHi : Nat) :
    List Sym32 × Nat × Nat :=
  let (n0, z0) := c32 nodes 0
  match op with
  | .zext => (n0, sLo, z0)
  | .sext =>
      let (n1, s32) := sextSym32 n0 srcTy sLo
      if dstTy.is64 then
        let (n2, c31) := c32 n1 31
        let (n3, hi)  := mkOp32 n2 .sra s32 c31
        (n3, s32, hi)
      else
        let (n2, lo) := maskSym32 n1 dstTy s32
        (n2, lo, z0)
  | .trunc =>
      let (n1, lo) := maskSym32 n0 dstTy sLo
      (n1, lo, z0)
  | .bitcast =>
      if dstTy.is64 then (n0, sLo, sHi) else (n0, sLo, z0)

structure IrBlockSym where
  effects    : List MachEffect
  retPair    : Nat × Nat
  edge1Pairs : List (Nat × Nat)
  edge2Pairs : List (Nat × Nat)
  condSym    : Nat
  deriving Repr, DecidableEq

def bindIrBlockParams (f : FunctionV2) :
    List Sym32 → List Nat → Nat → List Nat → List Nat → List Bool →
    Option (List Sym32 × List Nat × List Nat × List Bool)
  | nodes, [], _, vlo, vhi, vdef => some (nodes, vlo, vhi, vdef)
  | nodes, p :: ps, idx, vlo, vhi, vdef =>
      if p < vlo.length && p < vhi.length && p < vdef.length then
        match f.valueTypes[p]? with
        | some ty =>
            let (n1, lo) := arenaIntern32 nodes (.paramLo idx)
            let (n2, hi) := if ty.is64 then arenaIntern32 n1 (.paramHi idx) else c32 n1 0
            bindIrBlockParams f n2 ps (idx + 1) (vlo.set p lo) (vhi.set p hi) (vdef.set p true)
        | none => none
      else none

def flattenCallArgs (f : FunctionV2) (vlo vhi : List Nat) (vdef : List Bool) :
    List Nat → Option (List Nat)
  | [] => some []
  | a :: rest =>
      match f.valueTypes[a]?, vlo[a]?, vhi[a]?, vdef[a]? with
      | some ty, some lo, some hi, some true =>
          match flattenCallArgs f vlo vhi vdef rest with
          | some tail => some (if ty.is64 then lo :: hi :: tail else lo :: tail)
          | none => none
      | _, _, _, _ => none

def gatherEdgePairs (vlo vhi : List Nat) (vdef : List Bool) :
    List Nat → Option (List (Nat × Nat))
  | [] => some []
  | a :: rest =>
      match vlo[a]?, vhi[a]?, vdef[a]? with
      | some lo, some hi, some true =>
          match gatherEdgePairs vlo vhi vdef rest with
          | some tail => some ((lo, hi) :: tail)
          | none => none
      | _, _, _ => none

def irLowerLoad (nodes : List Sym32) (width : MemWidth) (signed : Bool) (dstTy : IntTy)
    (addrSym : Nat) (effects : List MachEffect) :
    List Sym32 × List MachEffect × Nat × Nat :=
  let (n0, z0) := c32 nodes 0
  match width with
  | .byte =>
      if signed && dstTy.bitWidth > 8 then
        let k := effects.length
        let effs' := effects ++ [.load32 .byte true addrSym]
        let (n1, raw) := arenaIntern32 n0 (.effLo k)
        if dstTy.is64 then
          let (n2, c31) := c32 n1 31
          let (n3, hi)  := mkOp32 n2 .sra raw c31
          (n3, effs', raw, hi)
        else
          let (n2, lo) := maskSym32 n1 dstTy raw
          (n2, effs', lo, z0)
      else
        let k := effects.length
        let effs' := effects ++ [.load32 .byte false addrSym]
        let (n1, raw) := arenaIntern32 n0 (.effLo k)
        (n1, effs', raw, z0)
  | .half =>
      if signed && dstTy.bitWidth > 16 then
        let k := effects.length
        let effs' := effects ++ [.load32 .half true addrSym]
        let (n1, raw) := arenaIntern32 n0 (.effLo k)
        if dstTy.is64 then
          let (n2, c31) := c32 n1 31
          let (n3, hi)  := mkOp32 n2 .sra raw c31
          (n3, effs', raw, hi)
        else
          (n1, effs', raw, z0)
      else
        let k := effects.length
        let effs' := effects ++ [.load32 .half false addrSym]
        let (n1, raw) := arenaIntern32 n0 (.effLo k)
        (n1, effs', raw, z0)
  | .word =>
      let k := effects.length
      let effs' := effects ++ [.load32 .word false addrSym]
      let (n1, raw) := arenaIntern32 n0 (.effLo k)
      if signed && dstTy.is64 then
        let (n2, c31) := c32 n1 31
        let (n3, hi)  := mkOp32 n2 .sra raw c31
        (n3, effs', raw, hi)
      else
        (n1, effs', raw, z0)
  | .dword =>
      let k0 := effects.length
      let effs1 := effects ++ [.load32 .word false addrSym]
      let (n1, c4) := c32 n0 4
      let (n2, addrHi) := mkOp32 n1 .add addrSym c4
      let k1 := effs1.length
      let effs2 := effs1 ++ [.load32 .word false addrHi]
      let (n3, lo) := arenaIntern32 n2 (.effLo k0)
      let (n4, hi) := arenaIntern32 n3 (.effLo k1)
      (n4, effs2, lo, hi)

def irLowerOneInstr (m : ModuleV2) (f : FunctionV2) (nodes : List Sym32)
    (vlo vhi : List Nat) (vdef : List Bool) (effects : List MachEffect) (instr : InstrV2) :
    Option (List Sym32 × List Nat × List Nat × List Bool × List MachEffect) :=
  let (n0, z0) := c32 nodes 0
  match instr with
  | .const dst ty val =>
      if dst < vlo.length && dst < vhi.length && dst < vdef.length then
        let masked := maskVal ty val
        let (n1, lo)    := c32 n0 masked.toUInt32
        let (n2, hiVal) := c32 n1 (masked >>> 32).toUInt32
        let hi := if ty.is64 then hiVal else z0
        some (n2, vlo.set dst lo, vhi.set dst hi, vdef.set dst true, effects)
      else none
  | .copy dst src =>
      if dst < vlo.length && dst < vhi.length && dst < vdef.length then
        match vlo[src]?, vhi[src]?, vdef[src]? with
        | some lo, some hi, some true =>
            some (n0, vlo.set dst lo, vhi.set dst hi, vdef.set dst true, effects)
        | _, _, _ => none
      else none
  | .binary dst op opTy lhs rhs =>
      if dst < vlo.length && dst < vhi.length && dst < vdef.length then
        match vlo[lhs]?, vhi[lhs]?, vdef[lhs]?, vlo[rhs]?, vhi[rhs]?, vdef[rhs]? with
        | some alo, some ahi, some true, some blo, some bhi, some true =>
            let (n1, lo, hi) := lowerBinOpSym n0 op opTy alo ahi blo bhi
            some (n1, vlo.set dst lo, vhi.set dst hi, vdef.set dst true, effects)
        | _, _, _, _, _, _ => none
      else none
  | .cast dst op srcTy dstTy src =>
      if dst < vlo.length && dst < vhi.length && dst < vdef.length then
        match vlo[src]?, vhi[src]?, vdef[src]? with
        | some slo, some shi, some true =>
            let (n1, lo, hi) := lowerCastSym n0 op srcTy dstTy slo shi
            some (n1, vlo.set dst lo, vhi.set dst hi, vdef.set dst true, effects)
        | _, _, _ => none
      else none
  | .load dst width signed dstTy addr =>
      if dst < vlo.length && dst < vhi.length && dst < vdef.length then
        match vlo[addr]?, vdef[addr]? with
        | some aSym, some true =>
            let (n1, effs', lo, hi) := irLowerLoad n0 width signed dstTy aSym effects
            some (n1, vlo.set dst lo, vhi.set dst hi, vdef.set dst true, effs')
        | _, _ => none
      else none
  | .store width addr val =>
      match vlo[addr]?, vdef[addr]?, vlo[val]?, vhi[val]?, vdef[val]? with
      | some aSym, some true, some vloSym, some vhiSym, some true =>
          match width with
          | .byte | .half | .word =>
              some (n0, vlo, vhi, vdef, effects ++ [.store32 width aSym vloSym])
          | .dword =>
              let effs1 := effects ++ [.store32 .word aSym vloSym]
              let (n1, c4) := c32 n0 4
              let (n2, addrHi) := mkOp32 n1 .add aSym c4
              some (n2, vlo, vhi, vdef, effs1 ++ [.store32 .word addrHi vhiSym])
      | _, _, _, _, _ => none
  | .call dst callee args =>
      if dst < vlo.length && dst < vhi.length && dst < vdef.length then
        match m.functions[callee]?, flattenCallArgs f vlo vhi vdef args with
        | some cf, some flatArgs =>
            let k := effects.length
            let effs' := effects ++ [.call callee flatArgs]
            let (n1, effLo) := arenaIntern32 n0 (.effLo k)
            let (n2, effHi) := arenaIntern32 n1 (.effHi k)
            let hi := if cf.retTy.is64 then effHi else z0
            some (n2, vlo.set dst effLo, vhi.set dst hi, vdef.set dst true, effs')
        | _, _ => none
      else none

def irLowerInstrs (m : ModuleV2) (f : FunctionV2) :
    List Sym32 → List InstrV2 → List Nat → List Nat → List Bool → List MachEffect →
    Option (List Sym32 × List Nat × List Nat × List Bool × List MachEffect)
  | nodes, [], vlo, vhi, vdef, effs => some (nodes, vlo, vhi, vdef, effs)
  | nodes, i :: rest, vlo, vhi, vdef, effs =>
      match irLowerOneInstr m f nodes vlo vhi vdef effs i with
      | some (n1, vlo1, vhi1, vdef1, effs1) =>
          irLowerInstrs m f n1 rest vlo1 vhi1 vdef1 effs1
      | none => none

def lowerIrBlockSym (nodes : List Sym32) (m : ModuleV2) (f : FunctionV2) (block : BlockV2) :
    Option (List Sym32 × IrBlockSym) :=
  let n := f.valueTypes.length
  match bindIrBlockParams f nodes block.params 0
      (List.replicate n 0) (List.replicate n 0) (List.replicate n false) with
  | none => none
  | some (n1, vlo1, vhi1, vdef1) =>
      match irLowerInstrs m f n1 block.instrs vlo1 vhi1 vdef1 [] with
      | none => none
      | some (n2, vlo2, vhi2, vdef2, effs) =>
          let (n3, z0) := c32 n2 0
          match block.term with
          | .ret val =>
              match vlo2[val]?, vhi2[val]?, vdef2[val]? with
              | some lo, some hi, some true =>
                  some (n3, { effects := effs, retPair := (lo, hi), edge1Pairs := [], edge2Pairs := [], condSym := z0 })
              | _, _, _ => none
          | .jump _ args =>
              match gatherEdgePairs vlo2 vhi2 vdef2 args with
              | some e1 =>
                  some (n3, { effects := effs, retPair := (z0, z0), edge1Pairs := e1, edge2Pairs := [], condSym := z0 })
              | none => none
          | .brIf cond _ thenArgs _ elseArgs =>
              match f.valueTypes[cond]?, vlo2[cond]?, vhi2[cond]?, vdef2[cond]? with
              | some cty, some clo, some chi, some true =>
                  let (n4, or64) := mkOp32 n3 .or clo chi
                  let condSym := if cty.is64 then or64 else clo
                  match gatherEdgePairs vlo2 vhi2 vdef2 thenArgs, gatherEdgePairs vlo2 vhi2 vdef2 elseArgs with
                  | some e1, some e2 =>
                      some (n4, { effects := effs, retPair := (z0, z0), edge1Pairs := e1, edge2Pairs := e2, condSym := condSym })
                  | _, _ => none
              | _, _, _, _ => none
          | .trap =>
              some (n3, { effects := effs, retPair := (z0, z0), edge1Pairs := [], edge2Pairs := [], condSym := z0 })

structure SymMachState where
  regs    : List (Option Nat)
  spills  : List (Option Nat)
  effects : List MachEffect
  deriving Repr, DecidableEq

def checkSavedRegsValid : List Nat → Bool
  | [] => true
  | r :: rest => isCalleeSavedReg r && !rest.contains r && checkSavedRegsValid rest

def regWritable (rd : Nat) (savedRegs : List Nat) (hasMem allowS11 : Bool) : Bool :=
  if rd == regZero then true
  else if rd >= 32 || rd == regSp || rd == regRa || rd == regGp || rd == regTp then false
  else if hasMem && rd == regS11 && !allowS11 then false
  else if isCalleeSavedReg rd then savedRegs.contains rd
  else true

def readSymReg (nodes : List Sym32) (st : SymMachState) (r : Nat) : Option (List Sym32 × Nat) :=
  if r == regZero then
    some (c32 nodes 0)
  else
    match st.regs[r]? with
    | some (some v) => some (nodes, v)
    | _ => none

def writeSymReg (st : SymMachState) (rd : Nat) (v : Nat) : SymMachState :=
  if rd != regZero && rd < st.regs.length then
    { st with regs := st.regs.set rd (some v) }
  else st

def clobberCallerSaved (regs : List (Option Nat)) : List (Option Nat) :=
  (List.range regs.length).map fun r =>
    if isCallerSavedReg r then none else regs.getD r none

def extractMemOffset (nodes : List Sym32) (addrSym : Nat) : Option (List Sym32 × Nat) :=
  match nodes[addrSym]? with
  | some .memBase => some (c32 nodes 0)
  | some (.op .add lhs rhs) =>
      match nodes[lhs]? with
      | some .memBase => some (nodes, rhs)
      | _ => none
  | _ => none

def findCalleeByEntryAux (funcs : List Rv32iFuncPlan) (targetIdx i : Nat) : Option Nat :=
  match funcs with
  | [] => none
  | fp :: rest => if fp.entryIdx == targetIdx then some i else findCalleeByEntryAux rest targetIdx (i + 1)

def findCalleeByEntry (funcs : List Rv32iFuncPlan) (targetIdx : Nat) : Option Nat :=
  findCalleeByEntryAux funcs targetIdx 0

def funcArgWordCount (f : FunctionV2) : List Nat → Option Nat
  | [] => some 0
  | p :: ps =>
      match f.valueTypes[p]?, funcArgWordCount f ps with
      | some ty, some rest => some ((if ty.is64 then 2 else 1) + rest)
      | _, _ => none

def readAbiCallArgsAux (nodes : List Sym32) (st : SymMachState) (startReg : Nat) :
    Nat → Nat → List Nat → Option (List Sym32 × List Nat)
  | 0, _, acc => some (nodes, acc)
  | rem + 1, k, acc =>
      match readSymReg nodes st (startReg + k) with
      | some (n1, s) => readAbiCallArgsAux n1 st startReg rem (k + 1) (acc ++ [s])
      | none => none

def asJalZeroImm : Instr → Option UInt32
  | .jal rd imm21 => if rd == regZero then some imm21 else none
  | _ => none

def asBranchZero : Instr → Option (Bool × Nat × UInt32)
  | .beq rs1 rs2 imm13 =>
      if rs2 == regZero then some (false, rs1, imm13)
      else if rs1 == regZero then some (false, rs2, imm13)
      else none
  | .bne rs1 rs2 imm13 =>
      if rs2 == regZero then some (true, rs1, imm13)
      else if rs1 == regZero then some (true, rs2, imm13)
      else none
  | _ => none

def checkEdgeJump (prog : List Instr) (startIdx endIdx targetStart : Nat) : Nat × Bool :=
  if endIdx > startIdx then
    let last := endIdx - 1
    match prog[last]? with
    | some ins =>
        match asJalZeroImm ins with
        | some imm21 =>
            let pcB  := UInt32.ofNat last * 4
            let dstB := pcB + sext21 imm21
            (last, dstB == UInt32.ofNat targetStart * 4)
        | none => (endIdx, endIdx == targetStart)
    | none => (endIdx, false)
  else
    (endIdx, endIdx == targetStart)

def symStepRR (nodes : List Sym32) (fplan : Rv32iFuncPlan) (hasMem allowS11 : Bool)
    (op : RvAluOp) (rd rs1 rs2 : Nat) (st : SymMachState) : Option (List Sym32 × SymMachState) :=
  if !regWritable rd fplan.savedRegs hasMem allowS11 then none
  else
    match readSymReg nodes st rs1 with
    | none => none
    | some (n1, a) =>
        match readSymReg n1 st rs2 with
        | none => none
        | some (n2, b) =>
            let (n3, v) := mkOp32 n2 op a b
            some (n3, writeSymReg st rd v)

def symStepRI (nodes : List Sym32) (fplan : Rv32iFuncPlan) (hasMem allowS11 : Bool)
    (op : RvAluOp) (rd rs1 : Nat) (immVal : UInt32) (st : SymMachState) : Option (List Sym32 × SymMachState) :=
  if !regWritable rd fplan.savedRegs hasMem allowS11 then none
  else
    match readSymReg nodes st rs1 with
    | none => none
    | some (n1, a) =>
        let (n2, imm) := c32 n1 immVal
        let (n3, v) := mkOp32 n2 op a imm
        some (n3, writeSymReg st rd v)

def symStepMemLoad (nodes : List Sym32) (fplan : Rv32iFuncPlan) (hasMem allowEffects allowS11 : Bool)
    (width : MemWidth) (signed : Bool) (rd rs1 : Nat) (imm12 : UInt32) (st : SymMachState) :
    Option (List Sym32 × SymMachState) :=
  if !allowEffects || !hasMem || !regWritable rd fplan.savedRegs hasMem allowS11 then none
  else
    match readSymReg nodes st rs1 with
    | none => none
    | some (n1, base) =>
        let (n2, imm) := c32 n1 (sext12 imm12)
        let (n3, ea)  := mkOp32 n2 .add base imm
        match extractMemOffset n3 ea with
        | none => none
        | some (n4, off) =>
            let k := st.effects.length
            let effs' := st.effects ++ [.load32 width signed off]
            let (n5, v) := arenaIntern32 n4 (.effLo k)
            let st' := writeSymReg { st with effects := effs' } rd v
            some (n5, st')

def symStepLw (nodes : List Sym32) (fplan : Rv32iFuncPlan) (hasMem allowEffects allowS11 : Bool)
    (rd rs1 : Nat) (imm12 : UInt32) (st : SymMachState) : Option (List Sym32 × SymMachState) :=
  if !regWritable rd fplan.savedRegs hasMem allowS11 then none
  else if rs1 == regSp then
    if imm12.toNat >= 2048 || imm12.toNat % 4 != 0 then none
    else
      let slot := imm12.toNat / 4
      match st.spills[slot]? with
      | some (some v) => some (nodes, writeSymReg st rd v)
      | _ => none
  else
    symStepMemLoad nodes fplan hasMem allowEffects allowS11 .word false rd rs1 imm12 st

def symStepMemStore (nodes : List Sym32) (hasMem allowEffects : Bool)
    (width : MemWidth) (rs1 rs2 : Nat) (imm12 : UInt32) (st : SymMachState) :
    Option (List Sym32 × SymMachState) :=
  if !allowEffects || !hasMem then none
  else
    match readSymReg nodes st rs1 with
    | none => none
    | some (n1, base) =>
        match readSymReg n1 st rs2 with
        | none => none
        | some (n2, val) =>
            let (n3, imm) := c32 n2 (sext12 imm12)
            let (n4, ea)  := mkOp32 n3 .add base imm
            match extractMemOffset n4 ea with
            | none => none
            | some (n5, off) =>
                some (n5, { st with effects := st.effects ++ [.store32 width off val] })

def symStepSw (nodes : List Sym32) (hasMem allowEffects : Bool)
    (rs1 rs2 : Nat) (imm12 : UInt32) (st : SymMachState) : Option (List Sym32 × SymMachState) :=
  if rs1 == regSp then
    match readSymReg nodes st rs2 with
    | none => none
    | some (n1, val) =>
        if imm12.toNat >= 2048 || imm12.toNat % 4 != 0 then none
        else
          let slot := imm12.toNat / 4
          if slot >= st.spills.length then none
          else some (n1, { st with spills := st.spills.set slot (some val) })
  else
    symStepMemStore nodes hasMem allowEffects .word rs1 rs2 imm12 st

def symStepCall (nodes : List Sym32) (m : ModuleV2) (plan : Rv32iPlan) (progLen pcIdx rd : Nat)
    (imm21 : UInt32) (allowEffects : Bool) (st : SymMachState) : Option (List Sym32 × SymMachState) :=
  let hasMem := m.memSize > 0
  if !allowEffects || rd != regRa then none
  else
    let pcBytes     := UInt32.ofNat pcIdx * 4
    let targetBytes := pcBytes + sext21 imm21
    if targetBytes.toNat % 4 != 0 then none
    else
      let targetIdx := targetBytes.toNat / 4
      if targetIdx >= progLen then none
      else
        match findCalleeByEntry plan.funcs targetIdx with
        | none => none
        | some callee =>
            match m.functions[callee]? with
            | none => none
            | some cf =>
                match cf.blocks[0]? with
                | none => none
                | some entryBlock =>
                    match funcArgWordCount cf entryBlock.params with
                    | none => none
                    | some argWords =>
                        let (n1, a0IsMemBase) := match readSymReg nodes st regA0 with
                          | some (na, id) => (na, na[id]? == some Sym32.memBase)
                          | none => (nodes, false)
                        let startRegOk :=
                          if hasMem then a0IsMemBase && argWords <= 7
                          else argWords <= 8
                        let startReg := if hasMem then regA1 else regA0
                        if !startRegOk then none
                        else
                          match readAbiCallArgsAux n1 st startReg argWords 0 [] with
                          | none => none
                          | some (n2, callArgs) =>
                              let k := st.effects.length
                              let effs' := st.effects ++ [MachEffect.call callee callArgs]
                              let regs1 := clobberCallerSaved st.regs
                              let (n3, effLo) := arenaIntern32 n2 (.effLo k)
                              let (n4, effHi) := arenaIntern32 n3 (.effHi k)
                              let regs2 := regs1.set regA0 (some effLo)
                              let regs3 := regs2.set regA1 (if cf.retTy.is64 then some effHi else none)
                              some (n4, { st with regs := regs3, effects := effs' })

def symStepInstr (nodes : List Sym32) (m : ModuleV2) (plan : Rv32iPlan) (fplan : Rv32iFuncPlan)
    (progLen pcIdx : Nat) (instr : Instr) (allowEffects allowS11 : Bool) (st : SymMachState) :
    Option (List Sym32 × SymMachState) :=
  let hasMem := m.memSize > 0
  match instr with
  | .add rd rs1 rs2  => symStepRR nodes fplan hasMem allowS11 .add rd rs1 rs2 st
  | .sub rd rs1 rs2  => symStepRR nodes fplan hasMem allowS11 .sub rd rs1 rs2 st
  | .sll rd rs1 rs2  => symStepRR nodes fplan hasMem allowS11 .sll rd rs1 rs2 st
  | .slt rd rs1 rs2  => symStepRR nodes fplan hasMem allowS11 .slt rd rs1 rs2 st
  | .sltu rd rs1 rs2 => symStepRR nodes fplan hasMem allowS11 .sltu rd rs1 rs2 st
  | .xor rd rs1 rs2  => symStepRR nodes fplan hasMem allowS11 .xor rd rs1 rs2 st
  | .srl rd rs1 rs2  => symStepRR nodes fplan hasMem allowS11 .srl rd rs1 rs2 st
  | .sra rd rs1 rs2  => symStepRR nodes fplan hasMem allowS11 .sra rd rs1 rs2 st
  | .or rd rs1 rs2   => symStepRR nodes fplan hasMem allowS11 .or rd rs1 rs2 st
  | .and rd rs1 rs2  => symStepRR nodes fplan hasMem allowS11 .and rd rs1 rs2 st
  | .addi rd rs1 imm  => symStepRI nodes fplan hasMem allowS11 .add rd rs1 (sext12 imm) st
  | .slti rd rs1 imm  => symStepRI nodes fplan hasMem allowS11 .slt rd rs1 (sext12 imm) st
  | .sltiu rd rs1 imm => symStepRI nodes fplan hasMem allowS11 .sltu rd rs1 (sext12 imm) st
  | .xori rd rs1 imm  => symStepRI nodes fplan hasMem allowS11 .xor rd rs1 (sext12 imm) st
  | .ori rd rs1 imm   => symStepRI nodes fplan hasMem allowS11 .or rd rs1 (sext12 imm) st
  | .andi rd rs1 imm  => symStepRI nodes fplan hasMem allowS11 .and rd rs1 (sext12 imm) st
  | .slli rd rs1 shamt => symStepRI nodes fplan hasMem allowS11 .sll rd rs1 (UInt32.ofNat shamt &&& 31) st
  | .srli rd rs1 shamt => symStepRI nodes fplan hasMem allowS11 .srl rd rs1 (UInt32.ofNat shamt &&& 31) st
  | .srai rd rs1 shamt => symStepRI nodes fplan hasMem allowS11 .sra rd rs1 (UInt32.ofNat shamt &&& 31) st
  | .lui rd imm =>
      if !regWritable rd fplan.savedRegs hasMem allowS11 then none
      else
        let (n1, v) := c32 nodes (imm &&& 0xFFFFF000)
        some (n1, writeSymReg st rd v)
  | .lw rd rs1 imm  => symStepLw nodes fplan hasMem allowEffects allowS11 rd rs1 imm st
  | .lb rd rs1 imm  => symStepMemLoad nodes fplan hasMem allowEffects allowS11 .byte true rd rs1 imm st
  | .lbu rd rs1 imm => symStepMemLoad nodes fplan hasMem allowEffects allowS11 .byte false rd rs1 imm st
  | .lh rd rs1 imm  => symStepMemLoad nodes fplan hasMem allowEffects allowS11 .half true rd rs1 imm st
  | .lhu rd rs1 imm => symStepMemLoad nodes fplan hasMem allowEffects allowS11 .half false rd rs1 imm st
  | .sw rs1 rs2 imm => symStepSw nodes hasMem allowEffects rs1 rs2 imm st
  | .sb rs1 rs2 imm => symStepMemStore nodes hasMem allowEffects .byte rs1 rs2 imm st
  | .sh rs1 rs2 imm => symStepMemStore nodes hasMem allowEffects .half rs1 rs2 imm st
  | .jal rd imm21   => symStepCall nodes m plan progLen pcIdx rd imm21 allowEffects st
  | _ => none

def symExecRangeAux (m : ModuleV2) (plan : Rv32iPlan) (fplan : Rv32iFuncPlan)
    (prog : List Instr) (allowEffects allowS11 : Bool) :
    List Sym32 → Nat → Nat → SymMachState → Option (List Sym32 × SymMachState)
  | nodes, _, 0, st => some (nodes, st)
  | nodes, cur, rem + 1, st =>
      match prog[cur]? with
      | none => none
      | some ins =>
          match symStepInstr nodes m plan fplan prog.length cur ins allowEffects allowS11 st with
          | none => none
          | some (n1, st1) => symExecRangeAux m plan fplan prog allowEffects allowS11 n1 (cur + 1) rem st1

def symExecRange (nodes : List Sym32) (m : ModuleV2) (plan : Rv32iPlan) (fplan : Rv32iFuncPlan)
    (prog : List Instr) (cur endIdx : Nat) (allowEffects allowS11 : Bool) (st : SymMachState) :
    Option (List Sym32 × SymMachState) :=
  symExecRangeAux m plan fplan prog allowEffects allowS11 nodes cur (endIdx - cur) st

def checkLocValid (loc : ValLoc) (ty : IntTy) (fplan : Rv32iFuncPlan) (hasMem : Bool) : Bool :=
  match loc, ty.is64 with
  | .reg32 r, false => r != regZero && regWritable r fplan.savedRegs hasMem false
  | .spill32 s, false => s < fplan.spillSlots
  | .reg64 rlo rhi, true =>
      rlo != regZero && rhi != regZero && rlo != rhi &&
      regWritable rlo fplan.savedRegs hasMem false &&
      regWritable rhi fplan.savedRegs hasMem false
  | .spill64 s, true => s + 1 < fplan.spillSlots
  | _, _ => false

def initParamLocs (f : FunctionV2) (fplan : Rv32iFuncPlan) (hasMem : Bool) :
    List Sym32 → List Nat → List ValLoc → Nat → SymMachState → Option (List Sym32 × SymMachState)
  | nodes, [], [], _, st => some (nodes, st)
  | nodes, p :: ps, loc :: locs, idx, st =>
      match f.valueTypes[p]? with
      | none => none
      | some ty =>
          if !checkLocValid loc ty fplan hasMem then none
          else
            let (n1, lo) := arenaIntern32 nodes (.paramLo idx)
            match loc with
            | .reg32 r =>
                match st.regs[r]? with
                | some none => initParamLocs f fplan hasMem n1 ps locs (idx + 1) { st with regs := st.regs.set r (some lo) }
                | _ => none
            | .spill32 s =>
                match st.spills[s]? with
                | some none => initParamLocs f fplan hasMem n1 ps locs (idx + 1) { st with spills := st.spills.set s (some lo) }
                | _ => none
            | .reg64 rlo rhi =>
                match st.regs[rlo]?, st.regs[rhi]? with
                | some none, some none =>
                    let (n2, hi) := arenaIntern32 n1 (.paramHi idx)
                    let regs' := (st.regs.set rlo (some lo)).set rhi (some hi)
                    initParamLocs f fplan hasMem n2 ps locs (idx + 1) { st with regs := regs' }
                | _, _ => none
            | .spill64 s =>
                match st.spills[s]?, st.spills[s + 1]? with
                | some none, some none =>
                    let (n2, hi) := arenaIntern32 n1 (.paramHi idx)
                    let spills' := (st.spills.set s (some lo)).set (s + 1) (some hi)
                    initParamLocs f fplan hasMem n2 ps locs (idx + 1) { st with spills := spills' }
                | _, _ => none
  | _, _, _, _, _ => none

def checkLocsMatchPairs (st : SymMachState) : List ValLoc → List (Nat × Nat) → Bool
  | [], [] => true
  | loc :: locs, (elo, ehi) :: pairs =>
      let ok := match loc with
        | .reg32 r => st.regs[r]? == some (some elo)
        | .spill32 s => st.spills[s]? == some (some elo)
        | .reg64 rlo rhi => st.regs[rlo]? == some (some elo) && st.regs[rhi]? == some (some ehi)
        | .spill64 s => st.spills[s]? == some (some elo) && st.spills[s + 1]? == some (some ehi)
      ok && checkLocsMatchPairs st locs pairs
  | _, _ => false

def validateEdgeSlice (nodes : List Sym32) (m : ModuleV2) (plan : Rv32iPlan) (fplan : Rv32iFuncPlan)
    (prog : List Instr) (sliceStart sliceEnd target : Nat) (expectedPairs : List (Nat × Nat))
    (st : SymMachState) : Option (List Sym32) :=
  match fplan.blocks[target]? with
  | none => none
  | some tb =>
      if sliceStart > sliceEnd || sliceEnd > prog.length then none
      else
        let (moveEnd, jumpOk) := checkEdgeJump prog sliceStart sliceEnd tb.startIdx
        if !jumpOk then none
        else
          match symExecRange nodes m plan fplan prog sliceStart moveEnd false false st with
          | none => none
          | some (n1, st1) =>
              if checkLocsMatchPairs st1 tb.paramLocs expectedPairs then some n1 else none

def checkPrologueSaves (prog : List Instr) (frameBytes baseIdx : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | r :: rest, k =>
      match prog[baseIdx + k]? with
      | none => false
      | some ins =>
          let off := UInt32.ofNat (frameBytes - 8 - k * 4)
          (encodeInstr ins == encodeInstr (.sw regSp r off)) &&
          checkPrologueSaves prog frameBytes baseIdx rest (k + 1)

def checkEpilogueRestores (prog : List Instr) (frameBytes baseIdx : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | r :: rest, k =>
      match prog[baseIdx + k]? with
      | none => false
      | some ins =>
          let off := UInt32.ofNat (frameBytes - 8 - k * 4)
          (encodeInstr ins == encodeInstr (.lw r regSp off)) &&
          checkEpilogueRestores prog frameBytes baseIdx rest (k + 1)

def initAbiEntryParams (f : FunctionV2) :
    List Sym32 → List Nat → Nat → Nat → SymMachState → Option (List Sym32 × SymMachState)
  | nodes, [], _, _, st => some (nodes, st)
  | nodes, p :: ps, idx, curReg, st =>
      match f.valueTypes[p]? with
      | none => none
      | some ty =>
          let (n1, lo) := arenaIntern32 nodes (.paramLo idx)
          if ty.is64 then
            if curReg > 16 then none
            else
              let (n2, hi) := arenaIntern32 n1 (.paramHi idx)
              let regs' := (st.regs.set curReg (some lo)).set (curReg + 1) (some hi)
              initAbiEntryParams f n2 ps (idx + 1) (curReg + 2) { st with regs := regs' }
          else
            if curReg > 17 then none
            else
              let regs' := st.regs.set curReg (some lo)
              initAbiEntryParams f n1 ps (idx + 1) (curReg + 1) { st with regs := regs' }

def gatherEntryParamPairs (f : FunctionV2) :
    List Sym32 → List Nat → Nat → Option (List Sym32 × List (Nat × Nat))
  | nodes, [], _ => some (nodes, [])
  | nodes, p :: ps, idx =>
      match f.valueTypes[p]? with
      | none => none
      | some ty =>
          let (n1, lo) := arenaIntern32 nodes (.paramLo idx)
          let (n2, hi) := if ty.is64 then arenaIntern32 n1 (.paramHi idx) else c32 n1 0
          match gatherEntryParamPairs f n2 ps (idx + 1) with
          | some (n3, tail) => some (n3, (lo, hi) :: tail)
          | none => none

def validateFuncPrologue (m : ModuleV2) (plan : Rv32iPlan) (f : FunctionV2)
    (fplan : Rv32iFuncPlan) (prog : List Instr) : Bool :=
  let hasMem := m.memSize > 0
  if fplan.frameBytes < 16 || fplan.frameBytes > 1024 || fplan.frameBytes % 16 != 0 then false
  else if !checkSavedRegsValid fplan.savedRegs then false
  else if hasMem && !fplan.savedRegs.contains regS11 then false
  else if (fplan.spillSlots + fplan.savedRegs.length + 1) * 4 > fplan.frameBytes then false
  else if fplan.blocks.length != f.blocks.length then false
  else
    match fplan.blocks[0]?, f.blocks[0]? with
    | some bp0, some b0 =>
        let entry := fplan.entryIdx
        let b0Start := bp0.startIdx
        let fixedProLen := 2 + fplan.savedRegs.length
        if entry + fixedProLen > b0Start || b0Start > prog.length then false
        else
          let negFrameImm12 := (0 - UInt32.ofNat fplan.frameBytes) &&& 0xFFF
          match prog[entry]?, prog[entry + 1]? with
          | some ins0, some ins1 =>
              if encodeInstr ins0 != encodeInstr (.addi regSp regSp negFrameImm12) then false
              else if encodeInstr ins1 != encodeInstr (.sw regSp regRa (UInt32.ofNat (fplan.frameBytes - 4))) then false
              else if !checkPrologueSaves prog fplan.frameBytes (entry + 2) fplan.savedRegs 0 then false
              else
                let (n0, mbId) := arenaIntern32 [] .memBase
                let initRegs := (List.replicate 32 none).set regA0 (if hasMem then some mbId else none)
                let st0 : SymMachState := {
                  regs := initRegs
                  spills := List.replicate fplan.spillSlots none
                  effects := []
                }
                let startReg := if hasMem then regA1 else regA0
                match initAbiEntryParams f n0 b0.params 0 startReg st0 with
                | none => false
                | some (n1, st1) =>
                    match symExecRange n1 m plan fplan prog (entry + fixedProLen) b0Start false true st1 with
                    | none => false
                    | some (n2, st2) =>
                        if hasMem && st2.regs[regS11]? != some (some mbId) then false
                        else
                          match gatherEntryParamPairs f n2 b0.params 0 with
                          | none => false
                          | some (_, expectedPairs) =>
                              checkLocsMatchPairs st2 bp0.paramLocs expectedPairs
          | _, _ => false
    | _, _ => false

def validateSingleRv32iBlock (m : ModuleV2) (plan : Rv32iPlan) (f : FunctionV2)
    (fplan : Rv32iFuncPlan) (prog : List Instr) (bi : Nat) : Bool :=
  let hasMem := m.memSize > 0
  match f.blocks[bi]?, fplan.blocks[bi]? with
  | some block, some bplan =>
      let startIdx := bplan.startIdx
      let endIdx := bplan.endIdx
      if startIdx > endIdx || endIdx > prog.length || bplan.paramLocs.length != block.params.length then
        false
      else
        match lowerIrBlockSym [] m f block with
        | none => false
        | some (n1, irSym) =>
            let (n2, mbId) := arenaIntern32 n1 .memBase
            let initRegs := (List.replicate 32 none).set regS11 (if hasMem then some mbId else none)
            let st0 : SymMachState := {
              regs := initRegs
              spills := List.replicate fplan.spillSlots none
              effects := []
            }
            match initParamLocs f fplan hasMem n2 block.params bplan.paramLocs 0 st0 with
            | none => false
            | some (n3, st1) =>
                match block.term with
                | .trap =>
                    if endIdx <= startIdx then false
                    else
                      let trapIdx := endIdx - 1
                      match symExecRange n3 m plan fplan prog startIdx trapIdx true false st1 with
                      | none => false
                      | some (_, st2) =>
                          if st2.effects != irSym.effects then false
                          else
                            match prog[trapIdx]? with
                            | some iTrap =>
                                encodeInstr iTrap == encodeInstr (.jal regZero 0)
                            | none => false
                | .ret _ =>
                    let epLen := fplan.savedRegs.length + 3
                    if endIdx < startIdx + epLen then false
                    else
                      let epStart := endIdx - epLen
                      match symExecRange n3 m plan fplan prog startIdx epStart true false st1 with
                      | none => false
                      | some (n4, st2) =>
                          if st2.effects != irSym.effects then false
                          else
                            let (rlo, rhi) := irSym.retPair
                            match readSymReg n4 st2 regA0 with
                            | none => false
                            | some (n5, a0Sym) =>
                                if a0Sym != rlo then false
                                else
                                  let a1Ok :=
                                    if f.retTy.is64 then
                                      match readSymReg n5 st2 regA1 with
                                      | some (_, a1Sym) => a1Sym == rhi
                                      | none => false
                                    else true
                                  if !a1Ok then false
                                  else if !checkEpilogueRestores prog fplan.frameBytes epStart fplan.savedRegs 0 then false
                                  else
                                    let raIdx := epStart + fplan.savedRegs.length
                                    match prog[raIdx]?, prog[raIdx + 1]?, prog[raIdx + 2]? with
                                    | some iRa, some iSp, some iRet =>
                                        (encodeInstr iRa == encodeInstr (.lw regRa regSp (UInt32.ofNat (fplan.frameBytes - 4)))) &&
                                        (encodeInstr iSp == encodeInstr (.addi regSp regSp (UInt32.ofNat fplan.frameBytes))) &&
                                        (encodeInstr iRet == encodeInstr (.jalr regZero regRa 0))
                                    | _, _, _ => false
                | .jump target _ =>
                    match fplan.blocks[target]? with
                    | none => false
                    | some tb =>
                        let (bodyEnd, jumpOk) := checkEdgeJump prog startIdx endIdx tb.startIdx
                        if !jumpOk then false
                        else
                          match symExecRange n3 m plan fplan prog startIdx bodyEnd true false st1 with
                          | none => false
                          | some (_, st2) =>
                              (st2.effects == irSym.effects) &&
                              checkLocsMatchPairs st2 tb.paramLocs irSym.edge1Pairs
                | .brIf _ thenTarget _ elseTarget _ =>
                    let brIdx := bplan.brIdx
                    let stub2 := bplan.elseStubIdx
                    if brIdx < startIdx || brIdx + 1 > stub2 || stub2 > endIdx then false
                    else
                      match symExecRange n3 m plan fplan prog startIdx brIdx true false st1 with
                      | none => false
                      | some (n4, st2) =>
                          if st2.effects != irSym.effects then false
                          else
                            match prog[brIdx]? with
                            | none => false
                            | some brIns =>
                                match asBranchZero brIns with
                                | none => false
                                | some (isBne, condReg, imm13) =>
                                    match readSymReg n4 st2 condReg with
                                    | none => false
                                    | some (n5, cSym) =>
                                        let brPcB  := UInt32.ofNat brIdx * 4
                                        let stub2B := UInt32.ofNat stub2 * 4
                                        if cSym != irSym.condSym || brPcB + sext13 imm13 != stub2B then false
                                        else
                                          let stSecond : SymMachState := { regs := st2.regs, spills := st2.spills, effects := [] }
                                          if !isBne then
                                            match validateEdgeSlice n5 m plan fplan prog (brIdx + 1) stub2 thenTarget irSym.edge1Pairs st2 with
                                            | some n6 => (validateEdgeSlice n6 m plan fplan prog stub2 endIdx elseTarget irSym.edge2Pairs stSecond).isSome
                                            | none => false
                                          else
                                            match validateEdgeSlice n5 m plan fplan prog (brIdx + 1) stub2 elseTarget irSym.edge2Pairs st2 with
                                            | some n6 => (validateEdgeSlice n6 m plan fplan prog stub2 endIdx thenTarget irSym.edge1Pairs stSecond).isSome
                                            | none => false
  | _, _ => false

def validateFuncBlocks (m : ModuleV2) (plan : Rv32iPlan) (f : FunctionV2)
    (fplan : Rv32iFuncPlan) (prog : List Instr) : Bool :=
  (List.range f.blocks.length).all fun bi =>
    validateSingleRv32iBlock m plan f fplan prog bi

def validatePlanFuncs (m : ModuleV2) (plan : Rv32iPlan) (prog : List Instr) : Bool :=
  (List.range m.functions.length).all fun fi =>
    match m.functions[fi]?, plan.funcs[fi]? with
    | some f, some fp =>
        validateFuncPrologue m plan f fp prog &&
        validateFuncBlocks m plan f fp prog
    | _, _ => false

def decodeCodeBytes (codeBytes : List UInt8) : Option (List Instr) :=
  if codeBytes.isEmpty then none else decodeProgram codeBytes

/-- Gate 2 top-level specification on raw `.text` machine-code bytes. -/
def validateRv32iV2 (m : ModuleV2) (plan : Rv32iPlan) (codeBytes : List UInt8) : Bool :=
  if !validateModuleV2 m then false
  else if plan.funcs.length != m.functions.length then false
  else if codeBytes.length > 65536 then false
  else
    match decodeCodeBytes codeBytes with
    | none => false
    | some prog => validatePlanFuncs m plan prog

end Magnetite.Rv32i.V2ValidatorSpec
