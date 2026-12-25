import Magnetite.AArch64.Encode

/-!
# AArch64 (`A64`) Unified Von Neumann Operational Semantics (`Magnetite.AArch64.Semantics`)

Models an Armv8-A A64 architectural machine state:
- 31 general-purpose 64-bit registers (`x0..x30`) plus separate architectural `sp` (register 31
  in SP-using instructions) and hardwired zero `xzr`/`wzr` (register 31 in ZR-using instructions),
- `PState` NZCV condition flags (written by `subsReg`, read by `csinc`),
- 64-bit `pc`,
- unified byte-addressed 64-bit little-endian memory `UInt64 → UInt8`,
- executed instruction counter `steps`.

Fetch-decode-execute (`stepUnified`, `runUntilPcUnified`) reads instructions directly from the
same mutable byte-addressed memory `st.mem` that loads and stores access.
All definitions use structural recursion only (no `termination_by`).
-/

namespace Magnetite.AArch64.Semantics

open Magnetite.AArch64
open Magnetite.AArch64.Encode

abbrev Memory := UInt64 → UInt8

/-- Mask a 64-bit value to its lower 32 bits (matching A64 `W` register write zero-extension). -/
def zext32 (v : UInt64) : UInt64 := v &&& 0xFFFFFFFF

/-- Sign-extend an 8-bit value to 32 bits (zero-extended into bits 32..63 as `UInt64`). -/
def sext8To32 (v : UInt64) : UInt64 :=
  let m := v &&& 0xFF
  if (m &&& 0x80) != 0 then (m ||| 0xFFFFFF00) &&& 0xFFFFFFFF else m

/-- Sign-extend a 16-bit value to 32 bits (zero-extended into bits 32..63 as `UInt64`). -/
def sext16To32 (v : UInt64) : UInt64 :=
  let m := v &&& 0xFFFF
  if (m &&& 0x8000) != 0 then (m ||| 0xFFFF0000) &&& 0xFFFFFFFF else m

/-- Sign-extend an 8-bit value to 64 bits. -/
def sext8To64 (v : UInt64) : UInt64 :=
  let m := v &&& 0xFF
  if (m &&& 0x80) != 0 then m ||| 0xFFFFFFFFFFFFFF00 else m

/-- Sign-extend a 16-bit value to 64 bits. -/
def sext16To64 (v : UInt64) : UInt64 :=
  let m := v &&& 0xFFFF
  if (m &&& 0x8000) != 0 then m ||| 0xFFFFFFFFFFFF0000 else m

/-- Sign-extend a 32-bit value to 64 bits. -/
def sext32To64 (v : UInt64) : UInt64 :=
  let m := v &&& 0xFFFFFFFF
  if (m &&& 0x80000000) != 0 then m ||| 0xFFFFFFFF00000000 else m

/-- Signed 32-bit less-than on lower 32 bits of `UInt64`. -/
def slt32 (a b : UInt64) : Bool :=
  ((a &&& 0xFFFFFFFF) ^^^ 0x80000000) < ((b &&& 0xFFFFFFFF) ^^^ 0x80000000)

/-- Signed 64-bit less-than on two's-complement `UInt64`. -/
def slt64 (a b : UInt64) : Bool :=
  (a ^^^ 0x8000000000000000) < (b ^^^ 0x8000000000000000)

/-- Arithmetic right shift of a 32-bit value by `b &&& 31`, zero-extended to 64 bits. -/
def sra32 (a b : UInt64) : UInt64 :=
  let a32 := a.toUInt32
  let sh := b.toUInt32 &&& 31
  let res : UInt32 :=
    if sh == 0 then a32
    else if (a32 &&& 0x80000000) != 0 then
      (a32 >>> sh) ||| (0xFFFFFFFF <<< (32 - sh))
    else
      a32 >>> sh
  res.toUInt64

/-- Arithmetic right shift of a 64-bit value by `b &&& 63`. -/
def sra64 (a b : UInt64) : UInt64 :=
  let sh := b &&& 63
  if sh == 0 then a
  else if (a &&& 0x8000000000000000) != 0 then
    (a >>> sh) ||| (0xFFFFFFFFFFFFFFFF <<< (64 - sh))
  else
    a >>> sh

/-- Read a 2-byte little-endian halfword; returns `none` if unaligned. -/
def readHalfLE (mem : Memory) (addr : UInt64) : Option UInt64 :=
  if addr.toNat % 2 == 0 then
    some ((mem addr).toUInt64 ||| ((mem (addr + 1)).toUInt64 <<< 8))
  else
    none

/-- Read a 4-byte little-endian word; returns `none` if unaligned. -/
def readWordLE (mem : Memory) (addr : UInt64) : Option UInt32 :=
  if addr.toNat % 4 == 0 then
    some (bytes4ToWordLE (mem addr) (mem (addr + 1)) (mem (addr + 2)) (mem (addr + 3)))
  else
    none

/-- Read an 8-byte little-endian doubleword; returns `none` if unaligned. -/
def readDWordLE (mem : Memory) (addr : UInt64) : Option UInt64 :=
  if addr.toNat % 8 == 0 then
    some (
      (mem addr).toUInt64 |||
      ((mem (addr + 1)).toUInt64 <<< 8) |||
      ((mem (addr + 2)).toUInt64 <<< 16) |||
      ((mem (addr + 3)).toUInt64 <<< 24) |||
      ((mem (addr + 4)).toUInt64 <<< 32) |||
      ((mem (addr + 5)).toUInt64 <<< 40) |||
      ((mem (addr + 6)).toUInt64 <<< 48) |||
      ((mem (addr + 7)).toUInt64 <<< 56))
  else
    none

/-- Write a single byte to byte-addressed memory. -/
def writeByte (mem : Memory) (addr : UInt64) (val : UInt64) : Memory :=
  fun a => if a == addr then (val &&& 0xFF).toUInt8 else mem a

/-- Write a 2-byte little-endian halfword; returns `none` if unaligned. -/
def writeHalfLE (mem : Memory) (addr : UInt64) (val : UInt64) : Option Memory :=
  if addr.toNat % 2 == 0 then
    some (fun a =>
      if a == addr then (val &&& 0xFF).toUInt8
      else if a == addr + 1 then ((val >>> 8) &&& 0xFF).toUInt8
      else mem a)
  else
    none

/-- Write a 4-byte little-endian word; returns `none` if unaligned. -/
def writeWordLE (mem : Memory) (addr : UInt64) (val : UInt64) : Option Memory :=
  if addr.toNat % 4 == 0 then
    some (fun a =>
      if a == addr then (val &&& 0xFF).toUInt8
      else if a == addr + 1 then ((val >>> 8) &&& 0xFF).toUInt8
      else if a == addr + 2 then ((val >>> 16) &&& 0xFF).toUInt8
      else if a == addr + 3 then ((val >>> 24) &&& 0xFF).toUInt8
      else mem a)
  else
    none

/-- Write an 8-byte little-endian doubleword; returns `none` if unaligned. -/
def writeDWordLE (mem : Memory) (addr : UInt64) (val : UInt64) : Option Memory :=
  if addr.toNat % 8 == 0 then
    some (fun a =>
      if a == addr then (val &&& 0xFF).toUInt8
      else if a == addr + 1 then ((val >>> 8) &&& 0xFF).toUInt8
      else if a == addr + 2 then ((val >>> 16) &&& 0xFF).toUInt8
      else if a == addr + 3 then ((val >>> 24) &&& 0xFF).toUInt8
      else if a == addr + 4 then ((val >>> 32) &&& 0xFF).toUInt8
      else if a == addr + 5 then ((val >>> 40) &&& 0xFF).toUInt8
      else if a == addr + 6 then ((val >>> 48) &&& 0xFF).toUInt8
      else if a == addr + 7 then ((val >>> 56) &&& 0xFF).toUInt8
      else mem a)
  else
    none

/-- AArch64 NZCV condition flags. -/
structure PState where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving Repr, DecidableEq

/-- Compute NZCV flags for 32-bit `subs` (`a - b`). -/
def subsFlags32 (a b : UInt64) : PState :=
  let a32 := a.toUInt32
  let b32 := b.toUInt32
  let res := a32 - b32
  let msbA := (a32 &&& 0x80000000) != 0
  let msbB := (b32 &&& 0x80000000) != 0
  let msbR := (res &&& 0x80000000) != 0
  { n := msbR
    z := res == 0
    c := b32 ≤ a32
    v := (msbA != msbB) && (msbR != msbA) }

/-- Compute NZCV flags for 64-bit `subs` (`a - b`). -/
def subsFlags64 (a b : UInt64) : PState :=
  let res := a - b
  let msbA := (a &&& 0x8000000000000000) != 0
  let msbB := (b &&& 0x8000000000000000) != 0
  let msbR := (res &&& 0x8000000000000000) != 0
  { n := msbR
    z := res == 0
    c := b ≤ a
    v := (msbA != msbB) && (msbR != msbA) }

/-- Evaluate an Armv8-A 4-bit condition code (`cond[3:0]`) against `PState`. -/
def evalCond (fl : PState) (cond : Nat) : Bool :=
  let base :=
    match cond / 2 with
    | 0 => fl.z
    | 1 => fl.c
    | 2 => fl.n
    | 3 => fl.v
    | 4 => fl.c && !fl.z
    | 5 => fl.n == fl.v
    | 6 => !fl.z && (fl.n == fl.v)
    | _ => true
  if cond % 2 == 1 && cond != 15 then !base else base

structure MachineState where
  regs  : Reg → UInt64
  sp    : UInt64
  flags : PState
  pc    : UInt64
  mem   : Memory
  steps : Nat

/-- Read register in ZR context (`31` reads `xzr = 0`). -/
def readRegZr (st : MachineState) (r : Reg) : UInt64 :=
  if r == 31 then 0 else st.regs r

/-- Write register in ZR context (`31` discards write; writes to `x0..x30`). -/
def writeRegZr (st : MachineState) (r : Reg) (v : UInt64) : Reg → UInt64 :=
  if r == 31 then st.regs else fun k => if k == r then v else st.regs k

/-- Read register in SP context (`31` reads `sp`). -/
def readRegSp (st : MachineState) (r : Reg) : UInt64 :=
  if r == 31 then st.sp else st.regs r

/-- Write register in SP context (`31` updates `sp`; otherwise updates `x0..x30`). -/
def writeRegSp (st : MachineState) (r : Reg) (v : UInt64) : MachineState :=
  if r == 31 then { st with sp := v }
  else { st with regs := fun k => if k == r then v else st.regs k }

def maskSf (sf : Bool) (v : UInt64) : UInt64 :=
  if sf then v else zext32 v

def readRegSf (st : MachineState) (sf : Bool) (r : Reg) : UInt64 :=
  maskSf sf (readRegZr st r)

inductive TrapReason where
  | unalignedFetch
  | illegalInstruction
  | unalignedMemoryAccess
  | unalignedBranchTarget
  | unsupportedInstruction
  deriving Repr, DecidableEq

inductive ExecOutcome where
  | ok (st : MachineState)
  | trap (reason : TrapReason)
  | outOfFuel

/-- Execute a single decoded A64 instruction on `st`. -/
def stepInstr (st : MachineState) (instr : A64Instr) : ExecOutcome :=
  let nextPc := st.pc + 4
  let nextSteps := st.steps + 1
  match instr with
  | .movz sf rd imm16 hw =>
      if !sf && hw >= 2 then .trap .illegalInstruction
      else
        let shift := UInt64.ofNat (hw * 16)
        let val := maskSf sf (imm16.toUInt64 <<< shift)
        .ok { st with regs := writeRegZr st rd val, pc := nextPc, steps := nextSteps }
  | .movk sf rd imm16 hw =>
      if !sf && hw >= 2 then .trap .illegalInstruction
      else
        let shift := UInt64.ofNat (hw * 16)
        let prev := readRegZr st rd
        let clear := ~~~((0xFFFF : UInt64) <<< shift)
        let val := maskSf sf ((prev &&& clear) ||| (imm16.toUInt64 <<< shift))
        .ok { st with regs := writeRegZr st rd val, pc := nextPc, steps := nextSteps }
  | .orrReg sf rd rn rm =>
      let val := maskSf sf (readRegZr st rn ||| readRegZr st rm)
      .ok { st with regs := writeRegZr st rd val, pc := nextPc, steps := nextSteps }
  | .andReg sf rd rn rm =>
      let val := maskSf sf (readRegZr st rn &&& readRegZr st rm)
      .ok { st with regs := writeRegZr st rd val, pc := nextPc, steps := nextSteps }
  | .eorReg sf rd rn rm =>
      let val := maskSf sf (readRegZr st rn ^^^ readRegZr st rm)
      .ok { st with regs := writeRegZr st rd val, pc := nextPc, steps := nextSteps }
  | .addReg sf rd rn rm =>
      let val := maskSf sf (readRegZr st rn + readRegZr st rm)
      .ok { st with regs := writeRegZr st rd val, pc := nextPc, steps := nextSteps }
  | .subReg sf rd rn rm =>
      let val := maskSf sf (readRegZr st rn - readRegZr st rm)
      .ok { st with regs := writeRegZr st rd val, pc := nextPc, steps := nextSteps }
  | .subsReg sf rd rn rm =>
      let a := readRegZr st rn
      let b := readRegZr st rm
      let fl := if sf then subsFlags64 a b else subsFlags32 a b
      let val := maskSf sf (a - b)
      .ok { st with regs := writeRegZr st rd val, flags := fl, pc := nextPc, steps := nextSteps }
  | .addExtUxtw rd rn rm =>
      let val := readRegSp st rn + zext32 (readRegZr st rm)
      let st' := writeRegSp st rd val
      .ok { st' with pc := nextPc, steps := nextSteps }
  | .addImm sf rd rn imm12 =>
      let val := maskSf sf (readRegSp st rn + imm12.toUInt64)
      let st' := writeRegSp st rd val
      .ok { st' with pc := nextPc, steps := nextSteps }
  | .subImm sf rd rn imm12 =>
      let val := maskSf sf (readRegSp st rn - imm12.toUInt64)
      let st' := writeRegSp st rd val
      .ok { st' with pc := nextPc, steps := nextSteps }
  | .lslv sf rd rn rm =>
      let val :=
        if sf then readRegZr st rn <<< (readRegZr st rm &&& 63)
        else zext32 (readRegZr st rn <<< (readRegZr st rm &&& 31))
      .ok { st with regs := writeRegZr st rd val, pc := nextPc, steps := nextSteps }
  | .lsrv sf rd rn rm =>
      let val :=
        if sf then readRegZr st rn >>> (readRegZr st rm &&& 63)
        else (readRegZr st rn &&& 0xFFFFFFFF) >>> (readRegZr st rm &&& 31)
      .ok { st with regs := writeRegZr st rd val, pc := nextPc, steps := nextSteps }
  | .asrv sf rd rn rm =>
      let val :=
        if sf then sra64 (readRegZr st rn) (readRegZr st rm)
        else sra32 (readRegZr st rn) (readRegZr st rm)
      .ok { st with regs := writeRegZr st rd val, pc := nextPc, steps := nextSteps }
  | .csinc sf rd rn rm cond =>
      let val :=
        if evalCond st.flags cond then maskSf sf (readRegZr st rn)
        else maskSf sf (readRegZr st rm + 1)
      .ok { st with regs := writeRegZr st rd val, pc := nextPc, steps := nextSteps }
  | .sbfm sf rd rn immr imms =>
      if immr != 0 then .trap .unsupportedInstruction
      else
        match sf, imms with
        | false, 7 =>
            .ok { st with regs := writeRegZr st rd (sext8To32 (readRegZr st rn)), pc := nextPc, steps := nextSteps }
        | false, 15 =>
            .ok { st with regs := writeRegZr st rd (sext16To32 (readRegZr st rn)), pc := nextPc, steps := nextSteps }
        | true, 7 =>
            .ok { st with regs := writeRegZr st rd (sext8To64 (readRegZr st rn)), pc := nextPc, steps := nextSteps }
        | true, 15 =>
            .ok { st with regs := writeRegZr st rd (sext16To64 (readRegZr st rn)), pc := nextPc, steps := nextSteps }
        | true, 31 =>
            .ok { st with regs := writeRegZr st rd (sext32To64 (readRegZr st rn)), pc := nextPc, steps := nextSteps }
        | _, _ => .trap .unsupportedInstruction
  | .ldrb rt rn =>
      let addr := readRegSp st rn
      .ok { st with regs := writeRegZr st rt (st.mem addr).toUInt64, pc := nextPc, steps := nextSteps }
  | .ldrsbW rt rn =>
      let addr := readRegSp st rn
      .ok { st with regs := writeRegZr st rt (sext8To32 (st.mem addr).toUInt64), pc := nextPc, steps := nextSteps }
  | .ldrsbX rt rn =>
      let addr := readRegSp st rn
      .ok { st with regs := writeRegZr st rt (sext8To64 (st.mem addr).toUInt64), pc := nextPc, steps := nextSteps }
  | .ldrh rt rn =>
      let addr := readRegSp st rn
      match readHalfLE st.mem addr with
      | some v => .ok { st with regs := writeRegZr st rt v, pc := nextPc, steps := nextSteps }
      | none => .trap .unalignedMemoryAccess
  | .ldrshW rt rn =>
      let addr := readRegSp st rn
      match readHalfLE st.mem addr with
      | some v => .ok { st with regs := writeRegZr st rt (sext16To32 v), pc := nextPc, steps := nextSteps }
      | none => .trap .unalignedMemoryAccess
  | .ldrshX rt rn =>
      let addr := readRegSp st rn
      match readHalfLE st.mem addr with
      | some v => .ok { st with regs := writeRegZr st rt (sext16To64 v), pc := nextPc, steps := nextSteps }
      | none => .trap .unalignedMemoryAccess
  | .ldrW rt rn =>
      let addr := readRegSp st rn
      match readWordLE st.mem addr with
      | some v => .ok { st with regs := writeRegZr st rt v.toUInt64, pc := nextPc, steps := nextSteps }
      | none => .trap .unalignedMemoryAccess
  | .ldrswX rt rn =>
      let addr := readRegSp st rn
      match readWordLE st.mem addr with
      | some v => .ok { st with regs := writeRegZr st rt (sext32To64 v.toUInt64), pc := nextPc, steps := nextSteps }
      | none => .trap .unalignedMemoryAccess
  | .strb rt rn =>
      let addr := readRegSp st rn
      .ok { st with mem := writeByte st.mem addr (readRegZr st rt), pc := nextPc, steps := nextSteps }
  | .strh rt rn =>
      let addr := readRegSp st rn
      match writeHalfLE st.mem addr (readRegZr st rt) with
      | some m' => .ok { st with mem := m', pc := nextPc, steps := nextSteps }
      | none => .trap .unalignedMemoryAccess
  | .strW rt rn =>
      let addr := readRegSp st rn
      match writeWordLE st.mem addr (readRegZr st rt) with
      | some m' => .ok { st with mem := m', pc := nextPc, steps := nextSteps }
      | none => .trap .unalignedMemoryAccess
  | .ldrXImm rt rn imm12 =>
      let addr := readRegSp st rn + UInt64.ofNat (imm12.toNat * 8)
      match readDWordLE st.mem addr with
      | some v => .ok { st with regs := writeRegZr st rt v, pc := nextPc, steps := nextSteps }
      | none => .trap .unalignedMemoryAccess
  | .strXImm rt rn imm12 =>
      let addr := readRegSp st rn + UInt64.ofNat (imm12.toNat * 8)
      match writeDWordLE st.mem addr (readRegZr st rt) with
      | some m' => .ok { st with mem := m', pc := nextPc, steps := nextSteps }
      | none => .trap .unalignedMemoryAccess
  | .b imm26 =>
      let target := st.pc + (sext26 imm26 <<< 2)
      if target.toNat % 4 == 0 then
        .ok { st with pc := target, steps := nextSteps }
      else
        .trap .unalignedBranchTarget
  | .bl imm26 =>
      let target := st.pc + (sext26 imm26 <<< 2)
      if target.toNat % 4 == 0 then
        .ok { st with regs := writeRegZr st regLr nextPc, pc := target, steps := nextSteps }
      else
        .trap .unalignedBranchTarget
  | .cbz sf rt imm19 =>
      let taken := readRegSf st sf rt == 0
      let target := if taken then st.pc + (sext19 imm19 <<< 2) else nextPc
      if target.toNat % 4 == 0 then
        .ok { st with pc := target, steps := nextSteps }
      else
        .trap .unalignedBranchTarget
  | .cbnz sf rt imm19 =>
      let taken := readRegSf st sf rt != 0
      let target := if taken then st.pc + (sext19 imm19 <<< 2) else nextPc
      if target.toNat % 4 == 0 then
        .ok { st with pc := target, steps := nextSteps }
      else
        .trap .unalignedBranchTarget
  | .ret =>
      let target := readRegZr st regLr
      if target.toNat % 4 == 0 then
        .ok { st with pc := target, steps := nextSteps }
      else
        .trap .unalignedBranchTarget

/-- `codeBytes` is stored byte-for-byte in unified RAM `mem` starting at `basePc`. -/
def CodeLoaded (mem : Memory) (basePc : UInt64) (codeBytes : List UInt8) : Prop :=
  ∀ i (hi : i < codeBytes.length), mem (basePc + UInt64.ofNat i) = codeBytes[i]

/-- `linMem` is stored byte-for-byte in unified RAM `mem` starting at `memBase`. -/
def LinearMemLoaded (mem : Memory) (memBase : UInt64) (linMem : List UInt8) : Prop :=
  ∀ i (hi : i < linMem.length), mem (memBase + UInt64.ofNat i) = linMem[i]

/-- Two memories agree everywhere outside the two half-open byte intervals `[lo1, hi1)` and `[lo2, hi2)`. -/
def MemEqOutside2 (m1 m2 : Memory) (lo1 hi1 lo2 hi2 : Nat) : Prop :=
  ∀ a : UInt64, (a.toNat < lo1 ∨ hi1 ≤ a.toNat) → (a.toNat < lo2 ∨ hi2 ≤ a.toNat) → m1 a = m2 a

/-- Unified von Neumann fetch-decode-execute step on mutable 64-bit byte-addressed memory. -/
def stepUnified (st : MachineState) : ExecOutcome :=
  match readWordLE st.mem st.pc with
  | none => .trap .unalignedFetch
  | some w =>
      match decodeA64Word w with
      | none => .trap .illegalInstruction
      | some instr => stepInstr st instr

/-- Execute directly on unified RAM `st.mem` for at most `fuel` steps, stopping when `st.pc == stopPc`. -/
def runUntilPcUnified (stopPc : UInt64) : Nat → MachineState → ExecOutcome
  | fuel, st =>
      if st.pc == stopPc then
        .ok st
      else
        match fuel with
        | 0 => .outOfFuel
        | fuel' + 1 =>
            match stepUnified st with
            | .ok st' => runUntilPcUnified stopPc fuel' st'
            | .trap r => .trap r
            | .outOfFuel => .outOfFuel

/-- Execute `n` consecutive steps directly on unified RAM `st.mem`. -/
def runStepsUnified : Nat → MachineState → ExecOutcome
  | 0, st => .ok st
  | n + 1, st =>
      match stepUnified st with
      | .ok st' => runStepsUnified n st'
      | .trap r => .trap r
      | .outOfFuel => .outOfFuel

end Magnetite.AArch64.Semantics
